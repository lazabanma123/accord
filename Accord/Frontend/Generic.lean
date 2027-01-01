import Accord.Frontend.Interfaces
import Accord.Frontend.TypeFlow

/-! 将接口方法变成私有普通函数。类型构造器保持自己的名字，直到选定实现。 -/
namespace Accord.Stage

abbrev Types := TypeFlow.Bindings
abbrev Methods := List (String × String)

def find? (m : Module) (n : String) := m.funcs.find? (·.name.text == n)

def concrete (m : Module) (name : String) :=
  m.records.any (·.name.text == name) || m.enums.any (·.name.text == name)

def constructor (m : Module) (n : String) : Option Ty := do
  let f ← find? m n
  guard (f.result == typeTy && f.params.toList.map Prod.snd == [typeTy])
  let [.ret _ (.var t)] := f.body.toList | none
  guard (concrete m t.text)
  return .named t.text

def arrayKind (f : Func) : Option IntKind := do
  guard (f.result == typeTy)
  let [(x,a)] := f.params.toList | none
  guard a.intKind?.isSome
  let [.ret _ (.call t #[.var k,.var n])] := f.body.toList | none
  guard (t.text == "Array" && x.text == n.text)
  IntKind.parse k.text

structure Job where
  f : Func
  types : Types := []
  methods : Methods := []
  values : List (String × Int) := []
  original : Option Func := none
  deriving Inhabited

structure Context where
  m : Module
  needs : Needs
  limits : Limits
  modes : Modes
  -- none 对应固有方法，some 记录声明扩展的接口实现。
  methods : Std.HashMap String (List (Option Implementation × Func)) := {}
  deriving Inhabited

structure State where
  steps : Nat
  jobs : Array Job := #[]
  queries : Array Stmt := #[]
  keys : List (String × Func) := []
  deriving Inhabited

abbrev Gen := StateT State (Except String)

-- 候选展开、条件判断和静态整数求值共用同一个剩余步数，不能在特化时重置。
def withStepBudget (run : Nat → Check (α × Nat)) : Gen α := do
  let (value,left) ← ofExcept (run (← get).steps)
  modify fun s => {s with steps := left}
  return value

partial def resolve (m : Module) (types : Types) (p : Token) (a : Ty) : Gen Ty := do
  match a with
  | .named n => return (types.lookup n).getD a
  | .arrow args r => return .arrow (← args.mapM (resolve m types p)) (← resolve m types p r)
  | .applied n args =>
    let .named k := (types.lookup n).getD (.named n) | throw (p.error "TYPE: 需要类型构造器")
    let args ← args.mapM (resolve m types p)
    if k == Stdlib.cellName then
      let [arg] := args | throw (p.error "ARITY: Owned 需要一个类型实参")
      return Ty.owned arg
    if concrete m k then return .applied k args
    if (types.lookup n).isNone && (TypeFlow.function? m k).isSome then
      let [c] ← withStepBudget (TypeFlow.candidates m p [] (.applied k args))
        | throw (p.error "TYPE: 类型函数没有唯一结果")
      return c.ty
    let some t := constructor m k | throw (p.error s!"TYPE: 未知一元类型构造器 {k}")
    unless args == [.i32] do throw (p.error "TYPE: 当前构造器只接受 i32")
    return t
  | _ => return a

def methodName (n : String) (ty : Ty) (k : String) := s!"#impl[{n},{ty}].{k}"

private def unique (xs : List Token) : Gen Unit := do
  let mut names := []
  for x in xs do
    if names.contains x.text then throw (x.error s!"DUPLICATE: {x.text} 重名")
    names := x.text :: names

-- 实现头确定 Self。带额外类型形参的方法（例如 fold 的累积类型）
-- 仍是普通函数模板，在实际调用处再确定其余类型。
private def methodTemplate (m : Module) (imp : Implementation) (f : Func) : Gen (Option Func) := do
  let vs := Interfaces.variables m imp.receiver
  let mut vars := vs
  for (_,a) in f.params do
    for n in a.inputNames do
      if vs.contains n || concrete m n || f.declaresType n || vars.contains n then continue
      if n.length == 1 && n.toList.all Char.isUpper then vars := vars ++ [n]
  for (d,x) in f.constraints do
    unless (d.text == "Copy" || m.interfaces.any (·.name.text == d.text)) &&
        (f.declaresType x.text || (vars.contains x.text && !vs.contains x.text)) do
      throw (x.error "INTERFACE: 方法约束需要方法自身的类型形参")
  if vars == vs && !f.params.any (fun (_,a) => a == typeTy || a == ctorTy) then return none
  let key := methodName imp.name.text imp.receiver f.name.text
  return some {f with name.text := key, constraints := imp.constraints ++ f.constraints,
                      inferred := vars.map fun n => {f.name with text := n}}

def methodVisible (m : Module) (f : Func) (key : String) : Bool :=
  let scope := f.library.map (fun lib => "std." ++ lib) |>.getD f.modulePath
  (m.methodScopes.lookup scope).all (·.contains key)

-- 约束来自直接接收者。f(x).show() 的接收者是返回值，不能给 f 或 x 添约束。
private partial def receiverSites (k : String) (e : Expr) : List (String × Token) := Id.run do
  let visit := receiverSites k
  match e with
  | .call t args =>
    let rest := args.toList.flatMap visit
    if t.text == k then
      if let some (Expr.var x) := args[0]? then return (x.text,t) :: rest
    if let [x,name] := t.text.splitOn "." then
      if name == k then return (x,t) :: rest
    return rest
  | .alloc _ e => return visit e
  | .binary _ l r => return visit l ++ visit r
  | _ => return []

def definitions (m : Module) : Gen Module := do
  unique (m.interfaces.toList.map (·.name))
  unique (m.funcs.toList.map (·.name))
  for d in m.interfaces do
    if d.name.text == "Copy" then throw (d.name.error "COPY: Copy 是内置接口，不能重定义")
    if d.name.text == "Release" then
      -- 标准库链接已排除同名声明。只接受经正式模块引入的 Release。
      unless m.libraries.contains "core.release" do
        throw (d.name.error "RELEASE: Release 由 std.core.release 定义，请导入该模块")
      unless d.methods.toList.map (fun (k,a) => (k.text,a)) ==
          [("release", Ty.arrow [.named "Self"] .unit)] && d.intents.lookup "release" == some [.byValue] do
        throw (d.name.error "RELEASE: 需要 fn release: Self -> ()")
    unique (d.methods.toList.map Prod.fst)
  let declared := fun (n : String) => n == "Copy" || m.interfaces.any (·.name.text == n)
  let mut fs := #[]
  for f in m.funcs do
    unique (f.params.toList.map Prod.fst)
    if let some result := f.projection then
      if f.result == typeTy || f.result == ctorTy || f.result == .named "Module" then
        throw (f.name.error "PROJECTION: 编译期结果不能成为运行期借用")
      if result.carrier != .direct then
        let .applied n _ := f.result | throw (f.name.error "PROJECTION: 需要标准枚举")
        if m.carrier? n != some result.carrier then
          throw (f.name.error "PROJECTION: 借用载体需要 std.core.option 或 std.core.result")
    if ["Array","array_len","type_of"].contains f.name.text || (f.result == typeTy && concrete m f.name.text) then
      throw (f.name.error "DUPLICATE: 布局构造器重名")
    if f.result == typeTy then
      if f.exported || !f.constraints.isEmpty || ((TypeFlow.function? m f.name.text).isNone && (arrayKind f).isNone) then
        throw (f.name.error "L2: 需要私有类型函数或 Array 长度函数")
    let mut cs := f.constraints
    let mut inferred := f.inferred
    -- 从直接作用在抽象形参上的唯一同名方法补出约束。
    for (x,a) in f.params do
      let .named v := a | continue
      if v == "Type" || v.startsWith "#capture" || concrete m v || cs.any (·.2.text == v) then continue
      for d in m.interfaces do
        unless methodVisible m f d.name.text do continue
        if d.methods.any (fun (k,t) => (find? m k.text).isNone &&
            (t matches .arrow [.named "Self"] _) &&
            !m.funcs.any (·.method == some k.text) &&
            !m.interfaces.any (fun other => other.name.text != d.name.text &&
              methodVisible m f other.name.text && other.methods.any (·.1.text == k.text)) &&
            (scan [] f.body (direct := some (receiverSites k.text))).names.contains x.text) then
          cs := cs ++ [(d.name,{x with text := v})]
          unless inferred.any (·.text == v) || f.declaresType v do
            inferred := inferred ++ [{x with text := v}]
    for (d,x) in cs do
      if !declared d.text then throw (d.error "INTERFACE: 未声明的接口")
      unless inferred.any (·.text == x.text) || f.declaresType x.text do
        throw (x.error "INTERFACE: 约束需要类型形参")
    let mut f := {f with constraints := cs, inferred}
    -- 非模板没有 enqueue 步骤，调用者观察到的签名也必须已归一化。
    if !f.needsTypes && f.result != typeTy && !f.params.any (fun (_,a) => a == typeTy || a == ctorTy) then
      let groups ← f.groups.mapM fun ps => ps.mapM fun (x,t) => do
        return (x,← resolve m [] x t)
      f := {f with groups, result := ← resolve m [] f.name f.result}
    fs := fs.push f
  ofExcept (Interfaces.checkHeads m)
  for imp in m.implementations do
    let vs := Interfaces.variables m imp.receiver
    for f in imp.methods do
      if f.projection.isSome then throw (f.name.error "PROJECTION: 普通接口方法不能改为借用出口")
    let mut required := []
    for (k,x) in imp.constraints do
      if required.contains (k.text,x.text) then throw (k.error "DUPLICATE: 实现约束重复")
      required := (k.text,x.text) :: required
      unless declared k.text do throw (k.error "INTERFACE: 未声明的接口")
      unless vs.contains x.text do throw (x.error "INTERFACE: 约束需要实现头中的类型形参")
    if imp.name.text == "Release" then
      let target := match imp.receiver with
        | .named n | .applied n _ => some n
        | _ => none
      unless vs.isEmpty && m.records.any (fun d => some d.name.text == target) do
        throw (imp.name.error "RELEASE: 需要具体结构体类型")
      if Interfaces.satisfies m "Copy" imp.receiver then
        throw (imp.name.error "RELEASE: Copy 类型不能持有清理义务")
    if imp.name.text == "Copy" then
      let target := match imp.receiver with
        | .named n | .applied n _ => some n
        | _ => none
      unless imp.methods.isEmpty && m.records.any (fun d =>
          some d.name.text == target && (d.parameters.isEmpty == (imp.receiver matches .named _))) do
        throw (imp.name.error "COPY: 只允许为结构体提供空的 Copy 实现")
      continue
    let some d := m.interfaces.find? (·.name.text == imp.name.text)
      | throw (imp.name.error "INTERFACE: 未声明的接口")
    if let .named n := imp.receiver then
      unless concrete m n || (constructor m n).isSome do throw (imp.name.error "TYPE: 未知实现目标")
    if d.methods.size != imp.methods.size then throw (imp.name.error "INTERFACE: 方法列表不符")
    for (k,a) in d.methods do
      let some f := imp.methods.find? (·.name.text == k.text)
        | throw (imp.name.error s!"INTERFACE: 缺少 {k.text}")
      let expect ← resolve m [("Self",imp.receiver)] k a
      let sig := f.params.foldr (fun (_,ty) r => Ty.arrow [ty] r) f.result
      unless sig == expect do
        throw (f.name.error s!"INTERFACE: {k.text} 需要 {expect}，得到 {f.signature}")
      if let some contractModes := d.intents.lookup k.text then
        unless f.intents.map Prod.snd == contractModes do
          throw (f.name.error s!"INTERFACE: {k.text} 的 ref / mut 修饰与接口不一致")
      unique (f.params.toList.map Prod.fst)
      if let some template ← methodTemplate m imp f then
        fs := fs.push template
      else if vs.isEmpty then
        fs := fs.push {f with name.text := methodName d.name.text imp.receiver k.text}
  return {m with funcs := fs}

private def register (ctx : Context) (p : Token) (job : Job) : Gen Unit := do
  let st ← get
  let key := job.f.name.text
  if st.keys.length ≥ ctx.limits.instances then throw (p.error s!"LIMIT: L2 特化实例数超限 {key}")
  set {st with keys := (key,job.f) :: st.keys, jobs := st.jobs.push job}

-- 条件实现与普通函数共用特化缓存。先选定实参所需的方法，再检查外层方法体。
partial def bindMethods (ctx : Context) (p : Token) (name : String) (a : Ty)
    (acc : Methods := []) : Gen Methods := do
  if name == "Copy" then
    unless Interfaces.satisfies ctx.m name a do
      throw (p.error s!"INTERFACE: COPY: 缺少实现 Copy {a}")
    return acc
  for imp in ctx.m.implementations do
    if imp.name.text != name then continue
    let some types := Interfaces.bindings? ctx.m imp.receiver a | continue
    let mut methods := acc
    let mut pending := #[]
    for f in imp.methods do
      let n := f.name.text
      let template := methodName name imp.receiver n
      let generic := (find? ctx.m template).any (fun g => g.needsTypes || g.params.any fun (_,t) => t == typeTy || t == ctorTy)
      let key := if generic then template else methodName name a n
      -- 两条约束可以同时成立。只有真正使用不唯一的短名时才报歧义。
      let short := if (methods.lookup n).any (· != key) then "#ambiguous" else key
      methods := (n,short) :: methods
      if !generic && !types.isEmpty && ((← get).keys.lookup key).isNone then pending := pending.push (key,f)
    if !pending.isEmpty then
      let mut inner := []
      for (d,x) in imp.constraints do
        let some t := types.lookup x.text | throw (x.error "INTERFACE: 缺少类型实参")
        inner ← bindMethods ctx p d.text t inner
      for (key,f) in pending do
        let groups ← f.groups.mapM fun ps => ps.mapM fun (x,t) => do
          return (x,← resolve ctx.m types x t)
        let result ← resolve ctx.m types f.name f.result
        let g := {f with name.text := key, groups, result, instantiatedAt := some p}
        register ctx p ⟨g,types,inner,[],some f⟩
    else if !Interfaces.satisfies ctx.m name a then break
    return methods
  throw (p.error s!"INTERFACE: 缺少实现 {name} {a}")

def enqueue (ctx : Context) (p : Token) (f : Func) (types : Types)
    (values : List (String × Int)) : Gen Func := do
  let mut methods := []
  let mut cs := []
  let mut parts := #[]
  for (n,t) in types.reverse do parts := parts.push s!"{n}={t}"
  for (n,v) in values.reverse do parts := parts.push s!"{n}={v}"
  let key := f.name.text ++ "[" ++ String.intercalate "," parts.toList ++ "]"
  let st ← get
  if let some g := st.keys.lookup key then return g
  for (d,x) in f.constraints do
    let some a := types.lookup x.text | throw (p.error s!"TYPE: 无法确定 {x.text}")
    methods ← bindMethods ctx p d.text a methods
    cs := (d,{x with text := toString a}) :: cs
  let mut groups := #[]
  for ps in f.groups do
    let mut group := #[]
    for (x,t) in ps do
      if t == typeTy || t == ctorTy || (values.lookup x.text).isSome then continue
      group := group.push (x,← resolve ctx.m types x t)
    if !group.isEmpty || (f.captures > 0 && ps.isEmpty) then groups := groups.push group.toList
  let r ← resolve ctx.m types f.name f.result
  let g := {f with
    name.text := key, result := r, constraints := cs.reverse, inferred := [], instantiatedAt := some p,
    groups := if groups.isEmpty then [[]] else groups.toList}
  -- 先登记再检查函数体，递归回边只留下普通调用。
  register ctx p ⟨g,types,methods,values,some f⟩
  return g

end Accord.Stage
