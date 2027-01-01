import Accord.Frontend.Interfaces
import Accord.IR.Plan
import Accord.IR.TypedTask

/-! 在 L2 选定函数后，把数据应用化为普通具名声明。每个具体实例只登记一次。
    构造时可用目标类型，缺少目标时各实参独立推导。资源交接仍交给 Expand。 -/
namespace Accord.Data

private abbrev Types := List (String × Ty)
private abbrev Env := List (String × Option Ty)

private structure State where
  tasks : Array Func := #[]
  records : Array RecordDef := #[]
  enums : Array EnumDef := #[]
  instances : List (String × (String × List Ty)) := []
  remaining : Nat
  temporaries : Array Stmt := #[]
  serial : Nat := 0

private abbrev Gen := StateT State (Except String)

private def record? (m : Module) (n : String) := m.records.find? (·.name.text == n)
private def enum? (m : Module) (n : String) := m.enums.find? (·.name.text == n)
open Interfaces (params?)

private partial def subst (env : Types) : Ty → Ty
  | .named n => (env.lookup n).getD (.named n)
  | .applied n args => .applied n (args.map (subst env))
  | .arrow ps r => .arrow (ps.map (subst env)) (subst env r)
  | t => t

-- 未选用的模板也检查名字、类型实参数量和字段重名。
partial def valid (m : Module) (ps : List Token) (k : Token) (a : Ty) : Except String Unit := do
  let (n,args) ← match a with
    | .named n =>
      if ps.any (·.text == n) then return
      pure (n,[])
    | .applied n args => pure (n,args)
    | .arrow .. => throw (k.error "COPY: 暂不支持函数字段")
    | _ => return
  if n == Stdlib.cellName then
    if let [.named child] := args then
      unless (ps.any (·.text == child)) || (params? m child).isSome do
        throw (k.error s!"TYPE: 未知 Owned 目标类型 {child}")
  else
    let some params := params? m n | throw (k.error s!"TYPE: 未解析的类型构造器 {n}")
    if !params.isEmpty && args.isEmpty then throw (k.error s!"TYPE: {n} 缺少类型实参")
    if args.length != params.length then throw (k.error s!"ARITY: {n} 需要 {params.length} 个类型实参")
  for t in args do valid m ps k t

-- 计算布局真正内联的形参。Option T 暴露 T，Owned T 和幻影参数不暴露 T。
-- 缓存声明的结果，未调用的模板也不能把无限布局留给下游。
private abbrev Layouts := List (String × List String)

private partial def inlineUses (m : Module) (p : Token) (vars path : List String) (ty : Ty) :
    StateT Layouts (Except String) (List String) := do
  let (n,args) ← match ty with
    | .named k =>
      if vars.contains k then return [k]
      pure (k,[])
    | .applied k args =>
      if k == Stdlib.cellName then return []
      pure (k,args)
    | _ => return []
  if path.contains n then throw (p.error "COPY: 按值递归")
  let ps := ((params? m n).getD []).map Token.text
  let used ← match (← get).lookup n with
    | some names => pure names
    | none => do
      let fields := match record? m n, enum? m n with
        | some d, _ => d.fields
        | _, some d => d.variants
        | _, _ => #[]
      let mut names := []
      for (k,t) in fields do
        names := (names ++ (← inlineUses m k ps (n :: path) t)).eraseDups
      modify ((n,names) :: ·)
      pure names
  let mut out := []
  for k in ps, a in args do
    if used.contains k then out := (out ++ (← inlineUses m p vars path a)).eraseDups
  return out

private def validate (m : Module) : Except String Unit := do
  let mut names := m.funcs.toList.map (·.name.text)
  let records := m.records.map fun d => (d.name,d.parameters,d.fields)
  let enums := m.enums.map fun d => (d.name,d.parameters,d.variants)
  for (n,ps,fields) in records ++ enums do
    if names.contains n.text then throw (n.error "DUPLICATE: 类型或函数重名")
    names := n.text :: names
    if !ps.isEmpty && (m.cLayout? n.text).isSome then
      throw (n.error "LAYOUT: 外部结构需要具体类型")
    let mut keys := []
    for (k,a) in fields do
      if keys.contains k.text then throw (k.error "DUPLICATE: 字段或变体重名")
      keys := k.text :: keys
      valid m ps k a
  for imp in m.implementations do
    if let .applied .. := imp.receiver then
      let ps := (Interfaces.variables m imp.receiver).map fun n => {imp.name with text := n}
      valid m ps imp.name imp.receiver
    if imp.name.text != "Copy" then continue
    let (n,args) ← match imp.receiver with
      | .named n => pure (n,[])
      | .applied n args => pure (n,args)
      | _ => throw (imp.name.error "COPY: 只能为结构体实现 Copy")
    let some d := record? m n | throw (imp.name.error "COPY: 只能为结构体实现 Copy")
    let env := (d.parameters.map Token.text).zip args
    -- 给抽象形参独立的身份，不能从模块内碰巧同名的具体类型借用实现。
    let fresh := (Interfaces.variables m imp.receiver).map fun v => (v, Ty.named ("#" ++ v))
    let assumptions := imp.constraints.map fun (k,x) => (k.text,"#" ++ x.text)
    for (field,t) in d.fields do
      let a := subst env t
      unless Interfaces.satisfies m "Copy" (subst fresh a) assumptions do
        throw (field.error s!"COPY: {n}.{field.text} 需要 Copy {a}")
  let mut cache := []
  for (n,ps,_) in records ++ enums do
    unless ps.isEmpty do
      cache := (← (inlineUses m n [] [] (.named n.text)).run cache).2

-- 嵌套构造推导可能传来已经登记的实例名。只在选择接口时还原类型树。
private partial def sourceType (s : State) (a : Ty) : Ty :=
  match a with
  | .named n =>
    match s.instances.lookup n with
    | some (k,args) => .applied k (args.map (sourceType s))
    | none => a
  | .cell t => Ty.owned (sourceType s t)
  | _ => a

-- 先归一化实参，再登记实例，最后展开字段。Owned 上的递归回边可复用已登记的名字。
private partial def ground (m : Module) (p : Token) (a : Ty) (stack : List String := []) : Gen Ty := do
  match a with
  | .named n =>
    if let some ps := params? m n then
      unless ps.isEmpty do throw (p.error s!"TYPE: {n} 缺少类型实参")
    else if ((← get).instances.lookup n).isNone then
      throw (p.error s!"TYPE: 未知类型 {n}")
    return a
  | .arrow ps r => return .arrow (← ps.mapM (ground m p · stack)) (← ground m p r stack)
  | .applied n args =>
    if n == Stdlib.cellName then
      let [t] := args | throw (p.error "ARITY: 需要一个类型实参")
      let arg ← ground m p t stack
      if arg matches .named .. then return .cell arg
      return Ty.owned arg
    let some ps := params? m n | throw (p.error s!"TYPE: 未解析的类型构造器 {n}")
    unless ps.length == args.length do throw (p.error s!"ARITY: {n} 需要 {ps.length} 个类型实参")
    let args ← args.mapM (ground m p · stack)
    let key := n ++ "[" ++ String.intercalate ", " (args.map toString) ++ "]"
    let st ← get
    if (st.instances.lookup key).isSome then return .named key
    if stack.contains n then throw (p.error s!"TYPE: {n} 递归改变类型实参")
    if st.remaining == 0 then throw (p.error "LIMIT: 数据类型实例超出预算")
    set {st with remaining := st.remaining - 1, instances := (key,n,args) :: st.instances}
    let env := (ps.map Token.text).zip args
    let field := fun (k,t) => do
      let ty ← ground m k (subst env t) (n :: stack)
      return (k,ty)
    if let some d := record? m n then
      let fields ← d.fields.mapM field
      let copyable := Interfaces.satisfies m "Copy" (.applied n (args.map (sourceType st)))
      let r := {d with name := {d.name with text := key}, parameters := [], fields, copyable}
      modify fun s => {s with records := s.records.push r}
    else if let some d := enum? m n then
      let variants ← d.variants.mapM field
      let r := {d with name := {d.name with text := key}, parameters := [], variants}
      modify fun s => {s with enums := s.enums.push r}
    return .named key
  | _ => return a


private def members (n : String) : Gen (Array (Token × Ty)) := do
  let s ← get
  if let some d := s.records.find? (·.name.text == n) then return d.fields
  if let some d := s.enums.find? (·.name.text == n) then return d.variants
  return #[]

private def lookup (env : Env) (path : String) : Gen (Option Ty) := do
  let root :: keys := path.splitOn "." | return none
  let mut ty := (env.lookup root).join
  for key in keys do
    let some (.named n) := ty | return none
    ty := ((← members n).find? (·.1.text == key)).map Prod.snd
  return ty

private def origin (n : String) : Gen (String × List Ty) := do
  return ((← get).instances.lookup n).getD (n,[])

-- 只收集类型参数的候选值，具体字段仍由普通类型检查核对。
private partial def collect (p : Token) (ps : List Token) (pat got : Ty) (acc : Types) :
    Gen Types := do
  match pat with
  | .named n =>
    unless ps.any (·.text == n) do return acc
    if let some a := acc.lookup n then
      unless a == got do throw (p.error s!"TYPE: {n} 的实参类型不一致，得到 {a} 和 {got}")
      return acc
    return (n,got) :: acc
  | .applied n pats =>
    let (k,args) ← match got with
      | .named key => origin key
      | .cell t => pure (Stdlib.cellName,[t])
      | .applied k args => pure (k,args)
      | _ => throw (p.error s!"TYPE: 需要 {n}")
    unless k == n && pats.length == args.length do throw (p.error s!"TYPE: 需要 {n}")
    let mut out := acc
    for a in pats, b in args do out ← collect p ps a b out
    return out
  | _ => return acc

-- L2 只匹配来源类型，不登记布局。解释器仍在 ground 时统一生成实例。
def matchInput (p : Token) (ps : List Token) (pat got : Ty) (env : Types) : Except String Types := do
  return (← (collect p ps pat got env).run {remaining := 0}).1

-- L2 先看到 Pair 1 2 或 Option.Some 42，再看到用它特化的调用。此处不登记布局。
def inferConstructor? (m : Module) (k : Token) (args : Array Ty) : Option Ty := do
  let (name,ps,pats) ← match k.text.splitOn "." with
    | [n,tag] => do
      let d ← enum? m n
      let (_,a) ← d.variants.find? (·.1.text == tag)
      guard (!d.nullary.contains tag)
      pure (n,d.parameters,#[a])
    | _ => do
      let d ← record? m k.text
      pure (k.text,d.parameters,d.fields.map Prod.snd)
  guard (!ps.isEmpty && args.size == pats.size)
  let mut env := []
  for pat in pats, got in args do
    let (next,_) ← ((collect k ps pat got env).run {remaining := 0}).toOption
    env := next
  return .applied name (← ps.mapM fun p => env.lookup p.text)

private def targetName (expected : Option Ty) : Gen (Option String) := do
  if let some (.named n) := expected then return some (← origin n).1
  return none

private def construct? (m : Module) (env : Env) (k : Token) (expected : Option Ty) :
    Gen (Option (String × Option String)) := do
  let parts := k.text.splitOn "."
  if (env.lookup (parts.headD "")).isSome then return none
  if let [n,tag] := parts then
    if let some d := enum? m n then
      if m.funcs.any (·.name.text == k.text) then return none
      unless d.variants.any (·.1.text == tag) do throw (k.error s!"TYPE: {n} 没有变体 {tag}")
      return some (n,some tag)
    return none
  if let some n ← targetName expected then
    if (enum? m n).any (fun d => d.variants.any (·.1.text == k.text)) then
      return some (n,some k.text)
  if (record? m k.text).isSome then return some (k.text,none)
  if m.enums.any (fun d => d.variants.any (·.1.text == k.text)) &&
      !m.funcs.any (·.name.text == k.text) then
    throw (k.error "TYPE: 变体需要目标枚举类型或枚举名前缀")
  return none

private partial def expression (m : Module) (env : Env) (e : Expr) (expected : Option Ty) :
    Gen (Expr × Option Ty) := do
  let go := expression m env
  let (k,args) ← match e with
    | .num .. => return (e,some (.integer m.target.defaultInt))
    | .byte .. => return (e,some (.integer .u8))
    | .str .. => return (e,some .str)
    | .real .. => return (e,some .f64)
    | .bool .. => return (e,some .bool)
    | .unit => return (e,some .unit)
    | .alloc eToken init =>
      let a := expected.bind Ty.payload?
      let (init,got) ← go init a
      return (.alloc eToken init,some (.cell (a.getD (got.getD .i32))))
    | .clone x => return (e,← lookup env x.text)
    | .read x => return (e,(← lookup env x.text).bind Ty.payload?)
    | .binary op a b =>
      let (a,ty) ← go a none
      let (b,right) ← go b none
      let ty := if a.useRightWidth right m (fun n => (env.lookup n).isSome) then right else ty
      return (.binary op a b,if op.shortCircuit || (Binary.parse op.text).any Binary.comparison then some .bool else ty)
    | .var t => pure (t,#[])
    | .field x key => pure ({x with text := x.text ++ "." ++ key.text},#[])
    | .call t xs => pure (t,xs)
  let some (n,tag) ← construct? m env k expected | do
    if let .call _ _ := e then
      -- L2 已选定具体方法。实参中的构造器也需要与签名相同的具体布局名。
      let (k,args,f) ← if m.libraries.contains "concurrency.task" &&
          (TypedTask.isSpawn k.text || k.text == "task.result") then do
        let some (Expr.var x) := args[0]? | throw (k.error "TASK: 需要工作函数或任务绑定")
        let spawn := TypedTask.isSpawn k.text
        let key ← if spawn then do
            if (env.lookup x.text).isSome then throw (x.error "TASK: 需要静态工作函数")
            pure x.text
          else do
            let some n := (← lookup env x.text).bind TypedTask.worker?
              | throw (x.error "TASK: 需要 task.spawn 创建的任务")
            pure n
        let some worker := m.funcs.find? (·.name.text == key)
          | throw (x.error "TASK: 需要具体工作函数")
        if worker.projection.isSome || worker.ffi.isSome || worker.libraryPrivate || worker.total || !worker.clauses.isEmpty then
          throw (x.error "TASK_CAPABILITY: 工作函数需要普通、可见且无外部契约的入口")
        let w := TypedTask.wrapper k worker
        if !(← get).tasks.any (·.name.text == w.name.text) then
          modify fun s => {s with tasks := s.tasks.push w}
        let actual := if spawn then args.extract 1 args.size else args
        unless actual.size == w.params.size do throw (k.error "TASK: 任务实参数量不符")
        pure (w.name,actual,some w)
      else pure (k,args,m.funcs.find? (·.name.text == k.text))
      let params := (f.map Func.params).getD #[]
      let mut cooked := #[]
      for arg in args, i in [:args.size] do
        let (value,ty) ← go arg (params[i]?.map Prod.snd)
        -- 展开器要求复合实参已有绑定。空变体没有求值副作用，按本次调用的签名构造。
        if let .var tag := value then
          if let some (.named key) := ty then
            if (← get).enums.any (fun d => d.name.text == key &&
                d.nullary.any (fun n => key ++ "." ++ n == tag.text)) then
              let s ← get
              let tmp := {tag with text := s!"#variant{s.serial}"}
              set {s with serial := s.serial + 1, temporaries := s.temporaries.push (.bind tmp ty value)}
              cooked := cooked.push (.var tmp,ty)
              continue
        cooked := cooked.push (value,ty)
      let call := Expr.call k (cooked.map Prod.fst)
      if let some fn := f then
        if args.size == params.size then return (call,some fn.result)
      if let some result := fixedPrimitiveResult? k.text then return (call,some result)
      let op := Binary.parse k.text
      if op.isSome || k.text == "bit_not" then
        if op.any Binary.comparison then return (call,some .bool)
        if let #[(a,_),(_,b)] := cooked then
          if a.useRightWidth b m (fun n => (env.lookup n).isSome) then return (call,b)
        if let some (_,ty) := cooked[0]? then return (call,ty)
      return (call,← lookup env k.text)
    return (e,← lookup env k.text)
  let ps := (params? m n).getD []
  let pats ← match tag with
    | some name =>
      let some d := enum? m n | throw (k.error "TYPE: 需要枚举")
      let some (_,a) := d.variants.find? (·.1.text == name) | throw (k.error "TYPE: 未知变体")
      if d.nullary.contains name then pure #[] else pure #[a]
    | none =>
      let some d := record? m n | throw (k.error "TYPE: 需要结构体")
      pure (d.fields.map Prod.snd)
  unless args.size == pats.size do throw (k.error s!"ARITY: {k.text} 需要 {pats.size} 个参数")
  let mut key := n
  let mut cooked := #[]
  let target := (← targetName expected) == some n
  if !ps.isEmpty && !target then
    let mut acc := []
    for arg in args, pat in pats do
      let (item,ty) ← go arg none
      if let some got := ty then acc ← collect k ps pat got acc
      cooked := cooked.push item
    let mut actual := #[]
    for p in ps do
      let some ty := acc.lookup p.text | throw (k.error s!"TYPE: 无法确定 {n} 的类型参数 {p.text}，请标注目标类型")
      actual := actual.push ty
    let .named id ← ground m k (.applied n actual.toList) | throw (k.error "TYPE: 需要数据类型")
    key := id
  else
    if let some (.named id) := expected then
      if !target then throw (k.error s!"TYPE: 需要 {id}，实际为 {n}")
      key := id
    let fields ← members key
    let types := match tag with
      | none => fields.map Prod.snd
      | some name => (fields.filter (fun (v : Token × Ty) => v.1.text == name)).map Prod.snd
    for arg in args, ty in types do cooked := cooked.push (← go arg (some ty)).1
  let token := {k with text := if let some name := tag then key ++ "." ++ name else key}
  let out := if cooked.isEmpty && tag.isSome then Expr.var token else Expr.call token cooked
  return (out,some (.named key))

-- 在特化后核对真实变体、穷尽性和提前返回的类型。只把经过核对的名字交给展开器。
private def checkBinding (m : Module) (pat : MatchBinding) (ty : Option Ty) (ret : Ty) :
    Gen (MatchBinding × Ty) := do
  let p := pat.site
  let some (.named src) := ty | throw (p.error "RESULT: match 需要枚举")
  let pat ← if pat.keep.text == "_" && pat.stop.text == "_" then do
      let name := (← origin src).1
      let some kind := m.carrier? name
        | throw (p.error "RESULT: 传播需要 std.core.option 或 std.core.result")
      let family := {p with text := name}
      let keep := {p with text := if kind == .optional then "Some" else "Ok"}
      let stop := {p with text := if kind == .optional then "None" else "Err"}
      let custom := pat.target.text == "#exit"
      let tag := {pat with
        family := some family, keep, stop, target := if custom then pat.target else stop,
        nullary := kind == .optional}
      pure tag
    else pure pat
  if pat.target.text == "#exit" then
    let some d := (← get).enums.find? (·.name.text == src) | throw (p.error "RESULT: 需要枚举")
    let some (_,a) := d.variants.find? (·.1.text == pat.keep.text)
      | throw (p.error "RESULT: 缺少成功分支")
    return (pat,a)
  let .named dst := ret | throw (p.error "RESULT: 所在函数需要返回枚举")
  if let some family := pat.family then
    if family.text == "Result" && m.carrier? family.text != some .fallible then
      throw (p.error "RESULT: 需要 std.core.result")
    unless (← origin src).1 == family.text && (← origin dst).1 == family.text do
      throw (p.error s!"RESULT: 输入和返回值都需要 {family.text}")
  let enums := (← get).enums
  let some input := enums.find? (·.name.text == src) | throw (p.error "RESULT: match 需要枚举")
  let some output := enums.find? (·.name.text == dst) | throw (p.error "RESULT: 所在函数需要返回枚举")
  let some (keep,ok) := input.variants.find? (·.1.matchesVariant pat.keep)
    | throw (pat.keep.error "PATTERN: 未知变体")
  let some (stop,err) := input.variants.find? (·.1.matchesVariant pat.stop)
    | throw (pat.stop.error "PATTERN: 未知变体")
  let some (target,expected) := output.variants.find? (·.1.matchesVariant pat.target)
    | throw (pat.target.error "RESULT: 未知返回变体")
  unless keep.text != stop.text && input.variants.size == 2 do
    throw (p.error "PATTERN: 绑定必须恰好覆盖两个不同的变体")
  if input.nullary.contains keep.text || input.nullary.contains stop.text != pat.nullary ||
      output.nullary.contains target.text != pat.nullary then
    throw (p.error "PATTERN: 变体载荷数量不符")
  unless err == expected do throw (p.error s!"RESULT: 返回载荷需要 {expected}，实际为 {err}")
  return ({pat with keep,stop,target},ok)

private partial def block (m : Module) (ret : Ty) (start : Env) (body : Array Stmt) :
    Gen (Array Stmt) := do
  let mut env := start
  let outer := (← get).temporaries
  modify fun s => {s with temporaries := #[]}
  let mut out := #[]
  for stmt in body do
    let sub := block m ret
    match stmt with
    | .bind x ann e =>
      let ann ← ann.mapM fun t => ground m x t
      let (e,a) ← expression m env e ann
      env := (x.text,ann.orElse (fun _ => a)) :: env
      out := out.push (.bind x ann e)
    | .bindMatch pat x ann e =>
      let (rhs,ty) ← expression m env e none
      let (pat,ok) ← checkBinding m pat ty ret
      if let some a := ann then
        let want ← ground m x a
        unless want == ok do throw (x.error s!"TYPE: 需要 {want}，实际为 {ok}")
      env := (x.text,some ok) :: env
      out := out.push (.bindMatch pat x (some ok) rhs)
    | .assign x e => out := out.push (.assign x (← expression m env e (← lookup env x.text)).1)
    | .ret k e => out := out.push (.ret k (← expression m env e (some ret)).1)
    | .unpack ctor names x =>
      let mut ctor := ctor
      let src ← lookup env x.text
      if let some (.named n) := (src.bind Ty.payload?).orElse (fun _ => src) then
        if (← origin n).1 == ctor.text then ctor := {ctor with text := n}
      for x in names, (_,ty) in ← members ctor.text do
        env := (x.text,some ty) :: env
      out := out.push (.unpack ctor names x)
    | .cases p x arms =>
      let fields ← match ← lookup env x.text with
        | some (.named n) => members n
        | _ => pure #[]
      let mut branches := #[]
      for (tag,binder,b) in arms do
        let field := fields.find? (·.1.matchesVariant tag)
        let ty := field.map Prod.snd
        let tag := {tag with text := (field.map (·.1.text)).getD tag.text}
        let child := match binder with
          | some k => (k.text,ty) :: env
          | none => env
        branches := branches.push (tag,binder,← sub child b)
      out := out.push (.cases p x branches)
    | .attempt p e x a b =>
      let (e,ty) ← expression m env e none
      let ty := if e.storageRequest?.isSome then Ty.storage else Ty.owned (ty.getD .i32)
      out := out.push (.attempt p e x (← sub ((x.text,some ty) :: env) a) (← sub env b))
    | .scope p b => out := out.push (.scope p (← sub env b))
    | .branch p e a b => out := out.push (.branch p (← expression m env e none).1 (← sub env a) (← sub env b))
    | .loop p e b => out := out.push (.loop p (← expression m env e none).1 (← sub env b))
    | .discard p e => out := out.push (.discard p (← expression m env e none).1)
    | .write p e => out := out.push (.write p (← expression m env e none).1)
    | _ => out := out.push stmt
    let temps := (← get).temporaries
    unless temps.isEmpty do
      out := (out.pop ++ temps).push out.back!
      modify fun s => {s with temporaries := #[]}
  modify fun s => {s with temporaries := outer}
  return out

private def elaborate (m : Module) : Gen Module := do
  let field := fun (k,t) => do return (k,← ground m k t)
  for d in m.records do
    if d.parameters.isEmpty then
      let fields ← d.fields.mapM field
      modify fun s => {s with records := s.records.push {d with fields}}
  for d in m.enums do
    if d.parameters.isEmpty then
      let variants ← d.variants.mapM field
      modify fun s => {s with enums := s.enums.push {d with variants}}
  let funcs ← m.funcs.mapM fun f => do
    let groups ← f.groups.mapM (fun ps => ps.mapM field)
    return {f with groups, result := ← ground m f.name f.result}
  let m := {m with funcs}
  let funcs ← funcs.mapM fun f => do
    let env := f.params.toList.map fun (k,t) => (k.text,some t)
    return {f with body := ← block m f.result env f.body}
  return {m with funcs := funcs ++ (← get).tasks, records := (← get).records, enums := (← get).enums}

def prepare (m : Module) (limit : Nat) : Except String Module := do
  validate m
  if m.enums.isEmpty && m.records.isEmpty && !m.libraries.contains "concurrency.task" then return m
  return (← (elaborate m).run {remaining := limit}).1

end Accord.Data
