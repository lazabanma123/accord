import Accord.Frontend.Foreign
import Accord.Frontend.Temporaries

/-! 将局部复合值展开为词法绑定。标记保留源名字的可用性，真实资源只在叶子上。
    生成名包含源码标识符无法拼写的 #，复用普通移交、写回和作用域检查。 -/
namespace Accord.Expand

abbrev Check := Except String

private def record? (m : Module) (name : String) := m.records.find? (·.name.text == name)
private def enum? (m : Module) (name : String) := m.enums.find? (·.name.text == name)
private def function? (m : Module) (name : String) := m.funcs.find? (·.name.text == name)
private def alt? (m : Module) (name : String) :=
  m.enums.find? fun e => e.variants.any (fun v => e.name.text ++ "." ++ v.1.text == name)

-- 数据特化已消去类型应用，只有 Owned 允许保留间接的具名目标。
def inlineNames (m : Module) (field : Token) (ty : Ty) : Check (List String) := do
  match ty with
  | .applied n [.named child] =>
    unless n == Stdlib.cellName do throw (field.error s!"TYPE: 未解析的类型构造器 {n}")
    unless (record? m child).isSome || (enum? m child).isSome do
      throw (field.error s!"TYPE: 未知 Owned 目标类型 {child}")
    return []
  | .applied n _ => throw (field.error s!"TYPE: 未解析的类型构造器 {n}")
  | .named n => return [n]
  | .arrow .. => throw (field.error "COPY: 暂不支持函数字段")
  | _ => return []

-- 在展开前拒绝按值递归。构造器与函数共用名字空间。
private partial def visit (m : Module) (n : Token) (path done : List String) :
    Check (List String) := do
  if done.contains n.text then return done
  if path.contains n.text then throw (n.error "COPY: 按值递归")
  let fields ← match record? m n.text, enum? m n.text with
    | some d, _ => pure d.fields
    | _, some e => pure e.variants
    | _, _ => throw (n.error "TYPE: 未知字段类型")
  let mut seen := done
  for (field,ty) in fields do
    for child in ← inlineNames m field ty do
      seen ← visit m {field with text := child} (n.text :: path) seen
  return n.text :: seen

private def hook? (m : Module) (ty : Ty) : Option Func :=
  m.funcs.find? fun f => f.isRelease && f.params[0]?.any (·.2 == ty)

def validate (m : Module) : Check Unit := do
  let mut names := m.funcs.toList.map (·.name.text) ++ m.records.toList.map (·.name.text)
  for e in m.enums do
    if names.contains e.name.text then throw (e.name.error "DUPLICATE: 类型或函数重名")
    names := e.name.text :: names
    let mut tags := []
    for (t,_) in e.variants do
      if tags.contains t.text then throw (t.error "DUPLICATE: 变体重名")
      tags := t.text :: tags
  let mut done := []
  for n in m.records.map (·.name) ++ m.enums.map (·.name) do
    done ← visit m n [] done

inductive Layout where
  | leaf (t : Token) (ty : Ty)
  | product (n : String) (fields : Array (String × Layout))
  | choice (n : String) (tag : Token) (payloads : Array Layout)
  | closure (fnName : Token) (ty : Ty) (captures : Array Layout)
  deriving Inhabited

def Layout.ty : Layout → Ty
  | .leaf _ t | .closure _ t _ => t
  | .product n _ | .choice n .. => .named n

partial def Layout.leaves : Layout → List (Token × Ty)
  | .leaf t ty => [(t,ty)]
  | .product _ fs => fs.toList.flatMap fun (_,f) => f.leaves
  | .choice _ t vs => (t,Ty.i32) :: vs.toList.flatMap Layout.leaves
  | .closure _ _ xs => xs.toList.flatMap Layout.leaves

def Layout.owners (v : Layout) :=
  v.leaves.filterMap fun (x,ty) => if ty.resource then some x else none

structure Local where
  value : Layout
  -- 普通叶子由下层检查。聚合值另有一个源名字，模式别名只在臂内可见。
  marker : Option Token := none
  locked : Bool := false
  releasing : Bool := false
  intent : Intent := .byValue
  deriving Inhabited

abbrev Env := List (String × Option Local)

private structure InstanceKey where
  callee : String
  index : Nat
  target : String
  layout : List Ty
  deriving Inhabited, BEq

structure Job where
  key : InstanceKey
  fn : Func
  env : Env := []
  deriving Inhabited

structure State where
  privateFields : List (String × String) := []
  privateClone : List (String × String) := []
  parentTickets : List String := []
  serial : Nat := 0
  code : Array Stmt := #[]
  extra : Array Job := #[]
  result : Ty := .unit
  releases : List ReleasePlan := []
  restores : List String := []

abbrev Gen := StateT State (Except String)

private def emit (s : Stmt) : Gen Unit := modify fun st => {st with code := st.code.push s}

private def fresh (t : Token) (label : String) : Gen Token := do
  let i := (← get).serial
  if i ≥ 65536 then throw (t.error "LIMIT: 展开的字段或特化过多")
  modify fun s => {s with serial := i+1}
  return {t with text := s!"#{i}.{label}"}

private def isolate (run : Gen Unit) : Gen (Array Stmt) := do
  let outer := (← get).code
  modify fun s => {s with code := #[]}
  run
  let inner := (← get).code
  modify fun s => {s with code := outer}
  return inner

private def requireType (x : Token) (expected : Option Ty) (got : Ty) : Gen Unit := do
  if let some t := expected then
    if got != t then throw (x.error s!"TYPE: 需要 {t}，实际为 {got}")

private def lookup (env : Env) (x : Token) := (env.lookup x.text).join

private def mark (l : Local) (t : Token) (consume := false) : Gen Unit := do
  if consume && l.value.owners.isEmpty && l.intent != .byValue then
    throw (t.error "BALANCE: ref 或 mut 不能移交整个形参")
  if consume && l.releasing then
    throw (t.error "RELEASE: 不能再次移交正在清理的整体，请解构后移交字段")
  if l.locked then throw (t.error "MATCH: 分支内只能通过模式访问载荷")
  if let some k := l.marker then emit (.mark {t with text := k.text} consume)

-- 仅所属模块可以构造或拆开这些资源。含类型实参的记录使用同一条规则。
private def checkFields (x : Token) (n : String) : Gen Unit := do
  requireFields (← get).privateFields x n

-- 走完 Move 结构已展开的部分。遇到整值存储的 Copy 记录时，
-- 读写都把余下路径交给 Lower，那里会核对每层记录的字段权限。
private def locate (env : Env) (x : Token) (replay := false) : Gen (Option (Layout × List String)) := do
  let root :: keys := x.text.splitOn "." | return none
  let some l := lookup env {x with text := root} | return none
  mark l x
  let mut v := l.value
  let mut rest := keys
  while let k :: ks := rest do
    if let .leaf _ (.named _) := v then break
    let .product n fs := v | throw (x.error "FIELD: 需要结构体，枚举请用 match")
    -- 重放只沿定义点已检查的路径走，不改变调用者访问其他字段的权限。
    unless replay do checkFields x n
    let some (_,field) := fs.find? (·.1 == k) | throw (x.error s!"FIELD: 未知字段 {k}")
    v := field
    rest := ks
  return some (v,rest)

private def select (env : Env) (x : Token) : Gen (Option Layout) := do
  let some (v,rest) ← locate env x | return none
  unless rest.isEmpty do throw (x.error "FIELD: 需要独立绑定的字段")
  return some v

private def place (env : Env) (x : Token) : Gen Token := do
  let some v ← select env x | return x
  let .leaf k _ := v | throw (x.error "TYPE: 需要单个字段")
  return {x with text := k.text}

private def argsOf (v : Layout) (saved : Option Token := none) : Array Expr :=
  v.leaves.toArray.mapIdx fun i (t,ty) =>
    match saved with
    | some name => if ty.resource then .var t else Temporaries.saved (.var t) (Temporaries.member name i)
    | none => .var t

private def fieldPath (x key : Token) := {x with text := x.text ++ "." ++ key.text}

private def argumentName (site : Token) : Expr → Gen Token
  | .var x => pure x
  | .field x k => pure (fieldPath x k)
  | _ => throw (site.error "ARG: 复合实参请先绑定")

-- 只特化一个已知回调。把其环境作为额外形参，交回原来的调用契约推导。
private def specialize (callee : Func) (idx : Nat) (v : Layout) (atCall : Token) :
    Gen Token := do
  if callee.ffi.any (!·.callback) then throw (atCall.error "FFI: 未声明回调契约")
  let .closure target ty _ := v | throw (atCall.error "CALL: 需要闭包")
  let (key,want) := callee.params[idx]!
  requireType atCall (some want) ty
  -- 先登记再展开。递归边复用过程名，实参、环境所有者与调用帧仍在各次调用时传入。
  let instanceKey : InstanceKey := ⟨callee.name.text,idx,target.text,v.leaves.map Prod.snd⟩
  if let some prior := (← get).extra.find? (·.key == instanceKey) then
    return {atCall with text := prior.fn.name.text}
  let n ← fresh atCall callee.name.text
  let mut caps := #[]
  let mut ps := #[]
  for (arg,t) in v.leaves do
    let a ← fresh arg "capture"
    caps := caps.push (Layout.leaf a t)
    ps := ps.push (a,t)
  let params := callee.params.extract 0 idx ++ ps ++ callee.params.extract (idx+1) callee.params.size
  let fn := {callee with name := n, exported := false, groups := [params.toList]}
  let cb : Local := ⟨.closure target ty caps,none,false,false,.byValue⟩
  let env := (key.text,some cb) :: params.toList.map fun (x,_) => (x.text,none)
  if (← get).extra.size ≥ 256 then throw (atCall.error "LIMIT: 闭包特化过多")
  modify fun s => {s with extra := s.extra.push ⟨instanceKey,fn,env⟩}
  return n

private def compound (m : Module) : Ty → Bool
  | .named n => (record? m n).any (!·.copyable) || (enum? m n).isSome
  | _ => false

-- 值布局按字段对齐。枚举只为最大载荷留空间，间接字段在此截断递归。
private def roundTo (n alignment : Nat) := (n + alignment - 1) / alignment * alignment

partial def ownedLayout (m : Module) (p : Token) (ty : Ty) : Check (Nat × Nat) := do
  if (hook? m ty).isSome then
    throw (p.error "RELEASE: Owned 载荷尚不能保存自定义清理义务")
  if let some w := ty.byteWidth? m.target then return (w,w)
  match ty with
  | .unit => return (0,1)
  | .cell _ | .storage =>
    let w := (Ty.byteWidth? m.target (.integer .usize)).getD 0
    return (w,w)
  | .named n =>
    if let some d := record? m n then
      if d.copyable then
        let l ← Foreign.valueLayout m d
        return (l.size,l.alignment)
      let mut size := 0
      let mut alignment := 1
      for (k,a) in d.fields do
        let (w,b) ← ownedLayout m k a
        size := roundTo size b + w
        alignment := max alignment b
      return (roundTo size alignment,alignment)
    if let some d := enum? m n then
      let mut size := 0
      let mut alignment := 4
      for (k,a) in d.variants do
        let (w,b) ← ownedLayout m k a
        size := max size w
        alignment := max alignment b
      return (roundTo 4 alignment + roundTo size alignment,alignment)
    throw (p.error "TYPE: 未知载荷类型")
  | _ => throw (p.error s!"TYPE: Owned 暂不支持载荷字段 {ty}")

-- 只打包已有完整布局的值。外部句柄的清理与任务依赖不能藏进普通堆对象。
private def packTree? (m : Module) (env : Env) (pos x : Token) (storage : Option Token) :
    Gen (Option Expr) := do
  let some l := lookup env x | return none
  unless compound m l.value.ty do return none
  mark l x true
  let dst ← fresh pos "owned"
  emit (.seal dst storage l.value.ty l.value.leaves)
  return some (.var dst)

-- 有捕获时，构造闭包在前端写成只提供环境的调用。无捕获时保留函数名，
-- 即使是零参函数，调用表达式也必须和函数值区分开。
private def directLambda? (m : Module) (ms : Modes) (e : Expr) : Option Token := do
  let (k,n) ← match e with
    | .var k => some (k,0)
    | .call k args => if args.isEmpty then none else some (k,args.size)
    | _ => none
  guard (k.text.startsWith "#lambda")
  let f ← function? m k.text
  guard (f.captures == n && f.direct ms)
  return k

-- 用未绑定的函数类型定位原参数组。特化后的捕获字段已经压平，
-- 安排求值和实际展开必须使用同一组剩余形参。
private def boundCount? (target : Func) (ty : Ty) : Option Nat := do
  let mut rest := target.signature
  let mut count := 0
  for group in target.groups do
    if rest == ty then return count
    let .arrow _ tail := rest | none
    count := count + group.length
    rest := tail
  guard (rest == ty)
  return count

private def target? (m : Module) (env : Env) (n : String) : Option (Func × Nat) := do
  let some entry := env.lookup n | return (← function? m n,0)
  let some l := entry | none
  let .closure key ty _ := l.value | none
  let f ← function? m key.text
  return (f,← boundCount? f ty)

-- 必须实际给齐参数。构造闭包时，只保存捕获环境，不运行函数体。
private def compoundResult? (m : Module) (env : Env) (expr : Expr) : Option Ty := do
  let .call k args := expr | none
  let (f,n) ← target? m env k.text
  guard (n + args.size == f.params.size && compound m f.result)
  guard (!(n == 0 && f.captures > 0 && args.size == f.captures))
  return f.result

private partial def rewrite (m : Module) (ms : Modes) (env : Env) (e : Expr)
    (fill : Option String := none) (allowField := false) : Gen Expr := do
  match e with
  | .var x =>
    if let some l := lookup env x then
      mark l x
      if l.value matches .closure .. then
        let targets := (← get).restores
        if l.value.leaves.any (fun (k,_) => targets.contains k.text) then
          throw (x.error "CAPTURE_ESCAPE: 带 mut 归还义务的闭包不能离开原绑定")
      let .leaf t _ := l.value | throw (x.error "TYPE: 复合值需要整体绑定或解构")
      return .var {x with text := t.text}
    return e
  | .field x k =>
    if let some (v,rest) ← locate env (fieldPath x k) then
      let .leaf t ty := v | throw (x.error "PARTIAL: 请整体解构")
      unless rest.isEmpty do return .field t {k with text := String.intercalate "." rest}
      if ty.resource && !allowField then throw (x.error "PARTIAL: 取走资源字段请整体解构")
      return .var {x with text := t.text}
    return e
  | .read x => return .read (← place env x)
  | .clone x => return .clone (← place env x)
  | .alloc t init => return .alloc t (← rewrite m ms env init)
  | .binary op a b => return .binary op (← rewrite m ms env a) (← rewrite m ms env b)
  | .call name args =>
    if (directLambda? m ms e).isSome then
      throw (name.error "ARITY: 创建闭包不会调用函数，请用 let 绑定后调用或显式加上调用括号")
    if (function? m name.text).any Func.isRelease then
      throw (name.error "RELEASE: release 仅由编译器调用")
    if (env.lookup name.text).isNone && (function? m name.text).isNone then
      if ["value_size","value_align"].contains name.text then
        if let #[.var x] := args then
          if let some l := lookup env x then
            if compound m l.value.ty then
              mark l x
              let (size,alignment) ← ownedLayout m x l.value.ty
              return .num name (if name.text == "value_size" then size else alignment)
    let mut t := name
    let mut cooked := #[]
    let mut bound := 0
    if let some l := lookup env t then
      let .closure fnName _ _ := l.value | throw (t.error "TYPE: 目标不是函数")
      let captures := ((ms.lookup fnName.text).getD []).take l.value.leaves.length
      if (env.lookup fnName.text).isSome then throw (t.error "CALL: 捕获的目标函数已被遮蔽")
      t := {name with text := fnName.text}
      cooked := argsOf l.value
      let some target := function? m fnName.text | throw (t.error "CALL: 缺少闭包目标")
      let some count := boundCount? target l.value.ty | throw (t.error "CALL: 闭包签名不匹配")
      bound := count
      -- 只有标量叶子的 Move 结构也会被按值调用消耗。特化后仍须看源参数组。
      let moveValue := (target.params.extract 0 bound).any fun (p,ty) =>
        compound m ty && target.intents.lookup p.text == some .byValue
      if moveValue && l.marker.isNone && l.value.owners.isEmpty then
        throw (name.error "CALL: 暂不支持将只含普通值的 Move 捕获交给高阶函数")
      mark l name (moveValue || captures.contains .taken)
    let mut special := none
    let callee := if (env.lookup t.text).isSome then none else function? m t.text
    let signature := callee.map (fun f => f.params.extract bound f.params.size) |>.getD #[]
    if let some f := callee then
      if args.size < signature.size then
        for (p,_) in signature.extract 0 args.size do
          if f.intents.lookup p.text == some .readOnly then
            throw (name.error "CAPTURE_REF: 闭包不能保存 ref，请给齐实参或传入拥有的共享句柄")
    let modes := (ms.lookup t.text).getD []
    let packed := signature.any fun (_,ty) => compound m ty
    if packed && args.size != signature.size then throw (t.error "ARITY: 复合形参必须给齐")
    for a in args, i in [:args.size] do
      if let some (formal,ty) := signature[i]? then
        if compound m ty then
          let saved := Temporaries.saved? a
          let x ← argumentName name ((saved.map Prod.fst).getD a)
          let some v ← select env x | throw (x.error s!"TYPE: 需要 {ty}")
          requireType x (some ty) v.ty
          let used := (modes.drop cooked.size).take v.leaves.length
          let byValue := callee.any fun f => f.intents.lookup formal.text == some .byValue
          if (byValue || used.contains .taken) && fill != some x.text then
            if x.text.contains "." then
              throw (x.error "PARTIAL: 取走整个子结构请先解构")
            if let some l := lookup env x then mark l x true
          cooked := cooked ++ argsOf v (saved.map Prod.snd)
          continue
      if let .var x := a then
        if let some l := lookup env x then
          if let .closure .. := l.value then
            let some f := function? m t.text | throw (x.error "CALL: 闭包需要已知的接收函数")
            unless !packed && args.size == f.params.size && special.isNone && (env.lookup t.text).isNone do
              throw (x.error "ARITY: 特化需要给齐参数且仅传一个资源闭包")
            let key ← specialize f i l.value t
            let modes := ((ms.lookup key.text).getD []).drop cooked.size
            mark l x ((modes.take l.value.leaves.length).contains .taken)
            special := some key
            cooked := cooked ++ argsOf l.value
            continue
      let mode := modes[cooked.size]?
      let bufferArg := i == 0 &&
        (t.text == "#slice" || t.text.startsWith "#element_" || t.text == "buffer_size")
      -- heap 是无状态的根分配器值。给泛型 mut 分配器形参一个独立的空绑定。
      if mode == some .update && (a matches .var ⟨"heap",_,_,_,_⟩) && m.libraries.contains "memory.alloc" then
        let root ← fresh name "allocator"
        emit (.bind root (some (.named "HeapAlloc")) a)
        cooked := cooked.push (.var root)
        continue
      let arg ← rewrite m ms env a none ((mode.isSome && callee.isSome) || bufferArg)
      if let .field .. := a then
        if let .var x := arg then
          if mode == some .taken && fill != some x.text then
            throw (x.error "PARTIAL: 接管字段须整体解构或在本条赋值内补齐")
      -- 单参回调 f (f x) 的内层调用先求值，移交后外层仍须检查环境。
      if let .call inner _ := arg then
        if (lookup env name).isSome then
          if inner.text == t.text && i == 0 && args.size == 1 &&
             ((ms.lookup t.text).getD []).contains .taken then
            let k ← fresh name "arg"
            emit (.bind k none arg)
            cooked := cooked.push (.var k)
            continue
      cooked := cooked.push arg
    return .call (special.getD t) cooked
  | _ => return e

-- 只有整条右值可以发出额外语句。不能把循环条件或嵌套调用中的分配提前。
private def rewriteRhs (m : Module) (ms : Modes) (env : Env) (e : Expr)
    (fill : Option String := none) : Gen Expr := do
  match e with
  | .alloc t (.var x) =>
    if let some packed ← packTree? m env t x none then return packed
  | .call name #[.var raw,.var x] =>
    if name.text == "init_buffer" && (env.lookup name.text).isNone &&
        (function? m name.text).isNone && (record? m name.text).isNone then
      if let some packed ← packTree? m env name x (some (← place env raw)) then return packed
  | _ => pure ()
  rewrite m ms env e fill

-- 每个叶子使用独立的内部名，整树移交和 clone 只在叶子上的操作不同。
private partial def transfer (v : Layout) (atUse : Token) (label : String) (clone := false) :
    Gen Layout := do
  match v with
  | .leaf x ty =>
    let y ← fresh atUse label
    let src := {atUse with text := x.text}
    emit (.bind y (some ty) (if clone then .clone src else .var src))
    return .leaf y ty
  | .product n fs =>
    if clone then
      requireFields (← get).privateClone atUse n
      if (← get).parentTickets.contains n then
        throw (atUse.error "PARENT: 不能克隆带归还义务的凭证")
    let fields ← fs.mapM fun (k,c) => do
      return (k,← transfer c atUse (label ++ "." ++ k) clone)
    return .product n fields
  | .choice n tag vs =>
    let t ← fresh atUse (label ++ ".tag")
    emit (.bind t (some .i32) (.var tag))
    return .choice n t (← vs.mapM fun c => transfer c atUse label clone)
  | .closure target ty caps =>
    if clone then throw (atUse.error "CLONE: 暂不支持克隆闭包")
    return .closure target ty (← caps.mapM fun c => transfer c atUse label)

private def leaf (t : Token) (label : String) (ty : Ty) (rhs : Option Expr) : Gen Layout := do
  let k ← fresh t label
  if let some e := rhs then emit (.bind k (some ty) e)
  else emit (.vacant k ty)
  return .leaf k ty

private def construction : Expr → Option (Token × Array Expr)
  | .var t => some (t,#[])
  | .call t args => some (t,args)
  | _ => none

-- payload 为 none 表示不活跃的变体。其资源位置只保留投影形状，不分配堆内存。
private partial def build (m : Module) (ms : Modes) (env : Env) (pos : Token)
    (label : String) (ty : Ty) (payload : Option Expr) : Gen Layout := do
  if ty matches .applied .. then
    throw (pos.error s!"TYPE: {ty} 目前仅支持字段布局检查，尚不能展开为运行期值")
  if let some (.var x) := payload then
    if let some l := lookup env x then
      requireType x (some ty) l.value.ty
      mark l x true
      return ← transfer l.value x label
  if let .named n := ty then
    if let some d := record? m n then
      if !d.copyable then
        let mut args := #[]
        if let some rhs := payload then
          checkFields pos n
          let some (ctor,xs) := construction rhs | throw (pos.error s!"TYPE: 需要 {n}")
          if ctor.text != n || (env.lookup n).isSome then throw (pos.error s!"TYPE: 需要构造 {n}")
          if xs.size != d.fields.size then throw (pos.error "ARITY: 构造器需要完整字段")
          args := xs
        let mut fs := #[]
        for (key,a) in d.fields, i in [:d.fields.size] do
          let v ← build m ms env pos (label ++ "." ++ key.text) a args[i]?
          fs := fs.push (key.text,v)
        return .product n fs
    if let some d := enum? m n then
      unless d.parameters.isEmpty do throw (pos.error s!"TYPE: {n} 需要具体的枚举实例")
      let mut tag := 0
      let mut arg := none
      if let some rhs := payload then
        let some (ctor,xs) := construction rhs | throw (pos.error s!"TYPE: 需要 {n} 的变体")
        let some i := d.variants.findIdx? (fun v =>
            v.1.text == ctor.text || n ++ "." ++ v.1.text == ctor.text)
          | throw (ctor.error s!"TYPE: 需要 {n} 的变体")
        tag := i
        if (env.lookup ctor.text).isSome then throw (ctor.error "TYPE: 变体已被遮蔽")
        if d.nullary.contains d.variants[i]!.1.text then
          unless rhs matches .var .. do throw (ctor.error "ARITY: 空变体不接收参数")
          arg := some Expr.unit
        else if let #[x] := xs then arg := some x
        else throw (ctor.error "ARITY: 枚举变体载荷数量不匹配")
      let k ← fresh pos (label ++ ".tag")
      emit (.bind k (some .i32) (.num pos tag))
      let mut vs := #[]
      for (name,a) in d.variants, i in [:d.variants.size] do
        vs := vs.push (← build m ms env pos (label ++ "." ++ name.text) a
          (if i == tag then arg else none))
      return .choice n k vs
  let val ← payload.mapM fun e => rewriteRhs m ms env e
  leaf pos label ty val

-- 按返回类型计算端口布局，不执行占位初始化。
private def layout (m : Module) (t : Token) (ty : Ty) : Gen Layout := do
  let before := (← get).code
  let v ← build m [] [] t t.text ty none
  modify fun s => {s with code := before}
  return v

-- 和形参共用展开布局，各叶只登记别名。没有第二个所有者或 Release 计划。
private def borrowPlace (m : Module) (env : Env) (x : Token) (ty : Ty)
    (op : Token) (intent : Intent) (e : Expr) : Gen Env := do
  let src ← argumentName op e
  let alias := fun (dst : Token) (a : Ty) (home : Token) =>
    emit (.bind dst (some a) (.call op #[.var home]))
  let some (value,rest) ← locate env src op.replaysPath | do
    emit (.bind x (some ty) (.call op #[e]))
    return (x.text,none) :: env
  unless rest.isEmpty do
    let .leaf k _ := value | throw (src.error "FIELD: 需要独立的字段")
    emit (.bind x (some ty) (.call op #[.field k {src with text := String.intercalate "." rest}]))
    return (x.text,none) :: env
  requireType x (some ty) value.ty
  if let .leaf t a := value then
    alias x a t
    return (x.text,none) :: env
  let v ← layout m x ty
  if let some marker := (lookup env src).bind (·.marker) then alias x .unit marker
  else emit (.bind x (some .unit) .unit)
  unless v.leaves.map Prod.snd == value.leaves.map Prod.snd do
    throw (x.error "LOAN: 源布局与借用不一致")
  for (dst,a) in v.leaves, (home,_) in value.leaves do alias dst a home
  return (x.text,some ⟨v,some x,false,false,intent⟩) :: env

-- 在检查过字段权限的宿主上只开放槽位。只有标准库中具体化的 Vec
-- 才能走这里，普通记录即使有同名字段也不能把原始 Buffer 当作容器。
private def indexed (m : Module) (env : Env) (site : Token) (src : Expr) :
    Gen (Expr × Option (String × Token)) := do
  let path ← argumentName site src
  let some (v,rest) ← locate env path site.replaysPath | return (src,none)
  match v with
  | .leaf k _ =>
    if rest.isEmpty then return (.var k,none)
    return (.field k {path with text := String.intercalate "." rest},none)
  | .product n #[("buffer",.leaf b .storage),("len",.leaf len (.integer .usize))] =>
    unless m.libraries.contains "collections.vec" && n.startsWith "Vec[" do
      throw (site.error "LOAN: 需要标准库 Vec")
    return (.var b,some (n,len))
  | _ => throw (site.error "LOAN: 下标需要 Vec 或 Array")

private def borrowIndex (m : Module) (env : Env) (x : Token) (ty : Ty) (op : Token)
    (intent : Intent) (src : Expr) (index : Token) : Gen Env := do
  let (base,vec) ← indexed m env op src
  let mut args := #[base,.var index]
  if let some (n,len) := vec then
    unless n == "Vec[" ++ toString ty ++ "]" do throw (x.error s!"TYPE: 无法从 {n} 借用 {ty}")
    -- 同时锁住具名宿主的标记。后续访问在源位置报冲突，不必等到
    -- 实参展开后才指向内部的 buffer 或 len。字段宿主仍只冻结自身。
    if intent == .writeback then
      if let .var host := src then
        if let some key := (lookup env host).bind (·.marker) then
          emit (.bind (← fresh x "host") (some .unit) (.call op #[.var key]))
    args := args.push (.var len)
    if intent == .readOnly && (compound m ty || ty.resource) then
      -- 只保留宿主、已求值的下标和静态列号。读取子树不执行 take，
      -- 即使同一根上还有另一个视图，也不需要暂时撤掉任何所有者。
      let h ← fresh x "source"
      let count ← fresh x "length"
      emit (.bind count (some (.integer .usize)) (.call op #[.var len]))
      emit (.bind h (some .storage) (.call op #[base]))
      let view := fun (dst : Token) (a : Ty) (k : Nat) =>
        emit (.bind dst (some a) (.call {op with text := "#view"} #[.var h,.var index,.num op k]))
      if !compound m ty then
        view x ty 0
        return (x.text,none) :: env
      let v ← layout m x ty
      emit (.bind x (some .unit) .unit)
      for (dst,a) in v.leaves, j in [:v.leaves.length] do view dst a (j+1)
      return (x.text,some ⟨v,some x,false,false,intent⟩) :: env
    if compound m ty then
      let box ← fresh x "slot"
      let v ← layout m x ty
      emit (.bind x (some .unit) .unit)
      emit (.bind box (some (.cell ty)) (.call {op with text := "#mutBox"} args))
      emit (.openCell box ty v.leaves)
      return (x.text,some ⟨v,some x,false,false,intent⟩) :: env
  emit (.bind x (some ty) (.call op args))
  return (x.text,none) :: env

private def receive (m : Module) (ms : Modes) (env : Env) (t : Token) (e : Expr)
    (ty : Ty) (fill : Option Token := none) (restore : List Token := []) : Gen (Layout × Array Expr) := do
  let .call target args ← rewrite m ms env e (fill.map (·.text))
    | throw (t.error "CALL: 需要直接调用")
  let v ← layout m t ty
  emit (.scatter target args v.leaves restore)
  return (v,args)

private def make? (m : Module) (ms : Modes) (env : Env) (t : Token) (expr : Expr) :
    Gen (Option Layout) := do
  match expr with
  | .var x | .clone x =>
    if let some l := lookup env x then
      if l.value matches .leaf .. then return none
      let clone := expr matches .clone ..
      mark l x (!clone)
      -- 移动局部闭包只换名字。环境和它唯一的归还义务保持绑定。
      if !clone && (l.value matches .closure ..) then return some l.value
      return some (← transfer l.value x t.text clone)
  | _ => pure ()
  if let some ty := compoundResult? m env expr then
    return some (← receive m ms env t expr ty).1
  let some (ctor,args) := construction expr | return none
  if (env.lookup ctor.text).isSome then return none
  if (record? m ctor.text).any (!·.copyable) then
    return some (← build m ms env t t.text (.named ctor.text) (some expr))
  if let some e := alt? m ctor.text then
    return some (← build m ms env t t.text (.named e.name.text) (some expr))
  let some f := function? m ctor.text | return none
  if (expr matches .var ..) && ctor.text.startsWith "#lambda" && (f.direct ms || compound m f.result) then
    return some (.closure ctor f.signature #[])
  let closing := f.captures > 0 && args.size == f.captures
  if args.isEmpty || (!closing && args.size ≥ f.params.size) then return none
  for (p,_) in f.params.extract 0 args.size do
    if f.intents.lookup p.text == some .readOnly then
      throw (ctor.error "CAPTURE_REF: 闭包不能保存 ref，请给齐实参或传入拥有的共享句柄")
  if !f.resource && !compound m f.result && !f.params.any (compound m ·.2) &&
      !f.intents.any (·.2 != .byValue) then return none
  let mut ty := f.signature
  let mut i := 0
  while i < args.size do
    let .arrow group result := ty | throw (ctor.error "ARITY: 无法部分应用")
    if group.isEmpty || i + group.length > args.size then
      throw (ctor.error "ARITY: 参数组须一次给齐")
    i := i + group.length
    ty := result
  if (f.params.extract i f.params.size).any (·.2.resource) then
    throw (ctor.error "ARITY: 须先捕获所有堆参数")
  let mut caps := #[]
  for e in args, (p,a) in f.params do
    let label := t.text ++ "." ++ p.text
    if f.intents.lookup p.text == some .writeback then
      let x ← match e with
        | .var x => pure x
        | .field x k => pure (fieldPath x k)
        | _ => throw (t.error "ARG: mut 捕获需要可写绑定")
      let v ← if let some src ← select env x then do
          requireType x (some a) src.ty
          transfer src x label
        else leaf t label a (some (.var x))
      modify fun s => {s with restores := v.leaves.map (·.1.text) ++ s.restores}
      caps := caps.push v
    else
      caps := caps.push (← build m ms env t label a (some e))
  return some (.closure ctor ty caps)

-- 在布局被压平之前关联唯一的清理入口。父对象接管后，由其方法体负责子对象。
private partial def plans (m : Module) (v : Layout)
    (tags : List (Token × Nat) := []) : List ReleasePlan :=
  match hook? m v.ty with
  | some f => [⟨f.name,v.leaves.map Prod.fst,tags⟩]
  | none => match v with
    | .product _ fields => fields.toList.flatMap fun (_,child) => plans m child tags
    | .closure _ _ caps => caps.toList.flatMap fun child => plans m child tags
    | .choice _ tag vs =>
      vs.toList.zipIdx.flatMap fun (child,i) => plans m child ((tag,i) :: tags)
    | .leaf .. => []

private def track (m : Module) (v : Layout) : Gen Unit := do
  modify fun s => {s with releases := plans m v ++ s.releases}

-- 把临时值交给独立的清理作用域，先前的实参移交留在外层。
private def retire (t : Token) (v : Layout) : Gen Unit := do
  unless v.owners.isEmpty do
    emit (.ports v.owners false)
    emit (.scope t #[.ports v.owners true])

private def discardValue (m : Module) (t : Token) (v : Layout) : Gen Unit := do
  track m v
  retire t v

private def install (m : Module) (env : Env) (x : Token) (v : Layout) : Gen Env := do
  if let .leaf t ty := v then
    emit (.bind x (some ty) (.var t))
    return (x.text,none) :: env
  track m v
  emit (.bind x (some .unit) .unit)
  return (x.text,some ⟨v,some x,false,false,.byValue⟩) :: env

private def unpack (m : Module) (env : Env) (ctor src : Token) (names : Array Token) : Gen Env := do
  let value ← match lookup env src with
    | some l@⟨.product ..,_,_,_,_⟩ => do
      if !l.releasing && (hook? m l.value.ty).isSome then
        throw (src.error "RELEASE: 请在 release 内解构受管理的对象")
      mark {l with releasing := false} src true
      pure l.value
    | _ => do
      -- 对 Owned S 整体解构时只展开 S 一层。内部 Owned 字段仍是一个所有者。
      let ty := Ty.named ctor.text
      unless (record? m ctor.text).any (!·.copyable) do throw (ctor.error "TYPE: 需要 Move 结构体")
      let v ← layout m ctor ty
      emit (.openCell (← place env src) ty v.leaves)
      pure v
  let .product n fs := value | throw (src.error "TYPE: 需要结构体")
  checkFields ctor n
  if ctor.text != n || names.size != fs.size then throw (ctor.error "PATTERN: 整体解构须匹配所有字段")
  let mut next := env
  for x in names, (_,v) in fs do
    let moved ← transfer v src x.text
    if x.text != "_" then next ← install m next x moved
    else track m moved
  return next

private def replace (m : Module) (ms : Modes) (env : Env) (t : Token) (e : Expr) :
    Gen Unit := do
  let mut target := t
  if let some (v,rest) ← locate env t then
    if let .leaf k _ := v then
      target := {t with text := String.intercalate "." (k.text :: rest)}
    else
      if v matches .closure .. then throw (t.error "TYPE: 不支持替换闭包目标")
      if let .var x := e then
        if x.text == t.text then return
      if (lookup env t).any (·.releasing) then
        throw (t.error "RELEASE: 不能整体替换正在清理的 self")
      let direct : Bool := match e with
        | .call k _ => (env.lookup k.text).isNone && (function? m k.text).any (·.result == v.ty)
        | _ => false
      let mut consumed := false
      let src ← if direct then do
          let (src,args) ← receive m ms env t e v.ty (some t) v.owners
          if let .call k _ := e then
            for arg in args, mode in (ms.lookup k.text).getD [] do
              if let .var x := arg then
                if mode == .taken && v.owners.any (·.text == x.text) then consumed := true
          pure src
        else do
          let some src ← make? m ms env t e | throw (t.error "TYPE: 需要完整的复合值")
          pure src
      requireType t (some v.ty) src.ty
      if consumed || (plans m v).isEmpty then
        for (a,_) in v.leaves, (b,_) in src.leaves do emit (.assign a (.var b))
      else
        -- 先整体换入新值，再让旧值进入单独的清理作用域。
        let old ← layout m t v.ty
        for (a,_) in v.leaves, (b,_) in src.leaves, (tmp,ty) in old.leaves do
          emit (.bind tmp (some ty) (.exchange t a b))
        discardValue m t old
      return
  emit (.assign target (← rewriteRhs m ms env e (some target.text)))

private def dispatch (m : Module) (ms : Modes) (env : Env) (p src : Token)
    (arms : Array (Token × Option Token × Array Stmt))
    (lower : Env → Array Stmt → Gen Unit) : Gen Unit := do
  let some l := lookup env src | throw (src.error "TYPE: 需要枚举绑定")
  let .choice n tag vs := l.value | throw (src.error "TYPE: 需要枚举")
  let some d := enum? m n | throw (src.error "TYPE: 未知枚举")
  if arms.size != vs.size then throw (p.error "MATCH: 必须覆盖所有变体")
  -- matchOnce 的结果没有后续读者，即使分支只借读也必须在匹配结束时清理。
  let mut consume := src.text.startsWith "#match"
  let mut blocks := #[]
  let owners := l.value.owners
  for (variant,_) in d.variants, payload in vs do
    let some (_,binder,body) := arms.find? (·.1.text == variant.text)
      | throw (p.error s!"MATCH: 缺少 {variant.text}")
    let mut inner := (src.text,some {l with locked := true}) :: env
    let mut marker := none
    if let some x := binder then
      if d.nullary.contains variant.text then throw (x.error "PATTERN: 空变体没有载荷")
      if x.text != "_" then
        if !(payload matches .leaf ..) then marker := some x
        inner := (x.text,some ⟨payload,marker,false,false,.byValue⟩) :: inner
    else if !d.nullary.contains variant.text then throw (p.error "PATTERN: 请绑定载荷或用 _ 忽略")
    let arm ← isolate do
      if let some x := marker then emit (.bind x (some .unit) .unit)
      lower inner body
    -- 无堆字段的 Move 载荷也有交接义务。跳过本臂刚建立的模式绑定，
    -- 让扫描从已有名字开始，内层同名声明仍会遮蔽它。
    let moved := match marker with
      | some x => Modes.takes ms (x :: owners) (arm.extract 1 arm.size)
      | none => Modes.takes ms owners arm
    consume := consume || moved
    -- 只有实际选中的变体可能持有任务。运行期同时校验非活动槽。
    let absent := owners.filter fun x => !(payload.owners.any (·.text == x.text))
    blocks := blocks.push (if absent.isEmpty then arm else #[Stmt.inactive absent] ++ arm)
  mark l src consume
  -- 消费时先将所有者交给分派点。每条臂接回同一批名字作为本臂局部对象。
  if consume then emit (.ports owners false)
  let mut tail := #[]
  for i in [:blocks.size] do
    let j := blocks.size - i - 1
    let arm := if consume then #[Stmt.ports owners true] ++ blocks[j]! else blocks[j]!
    if i == 0 then tail := arm
    else
      let test := Expr.binary {p with text := "=="} (.var tag) (.num p j)
      tail := #[.branch p test arm tail]
  emit (.scope p tail)

private def finish (m : Module) (ms : Modes) (env : Env) (t : Token) (e : Expr) : Gen Unit := do
  let ty := (← get).result
  if !compound m ty then
    emit (.ret t (← rewriteRhs m ms env e))
    return
  let v ← if let some actual := compoundResult? m env e then do
      requireType t (some ty) actual
      pure (← receive m ms env t e ty).1
    else build m ms env t "return" ty (some e)
  emit (.gather t v.leaves)

private def variantIndices (m : Module) (p : Token) (n keep stop : String) : Gen (Nat × Nat) := do
  let some d := enum? m n | throw (p.error "RESULT: 需要枚举")
  let some i := d.variants.findIdx? (·.1.text == keep) | throw (p.error s!"RESULT: 缺少 {keep}")
  let some j := d.variants.findIdx? (·.1.text == stop) | throw (p.error s!"RESULT: 缺少 {stop}")
  unless i != j && d.variants.size == 2 do throw (p.error "RESULT: 需要两个不同的变体")
  return (i,j)

-- let 的成功路径继续使用原来的词法作用域。只给提前返回的一臂建立局部环境。
private def bindMatch (m : Module) (ms : Modes) (env : Env) (pat : MatchBinding) (x : Token)
    (ann : Option Ty) (rhs : Expr) : Gen Env := do
  let p := pat.site
  let some (.choice n tag arms) ← make? m ms env x rhs
    | throw (p.error "RESULT: 需要枚举绑定或直接调用")
  let (i,j) ← variantIndices m p n pat.keep.text pat.stop.text
  let ok := arms[i]!
  let err := arms[j]!
  requireType x ann ok.ty
  let .named dst := (← get).result | throw (p.error "RESULT: 需要返回枚举")
  let failed ← isolate do
    unless ok.owners.isEmpty do emit (.inactive ok.owners)
    let key ← fresh p "err"
    let inner := (key.text,some ({value := err} : Local)) :: env
    let ctor := {p with text := dst ++ "." ++ pat.target.text}
    finish m ms inner p (if pat.nullary then .var ctor else .call ctor #[.var key])
  emit (.branch p (.binary {p with text := "=="} (.var tag) (.num p j)) failed #[])
  unless err.owners.isEmpty do emit (.inactive err.owners)
  -- 清理计划按字段名查找。带 Release 的值只在成功后移入新名字，
  -- 以免提前返回时为未激活的载荷占位调用用户清理方法。
  let value ← if (plans m ok).isEmpty then pure ok else transfer ok x x.text
  install m env x value

private def plan (m : Module) (ms : Modes) (env : Env) (e : Expr) (nested := true) : Gen Temporaries.Plan :=
  Temporaries.plan ⟨target? m env, record? m, compound m, (fun n => (env.lookup n).isSome),
      fun n => ((ms.lookup n).getD []).contains .taken⟩
    (fun site => do
      let raw ← fresh site "arg"
      return {raw with text := raw.text.replace "." "_"}) e nested

private def releaseArgs (env : Env) (names : List Token) : Gen Unit := do
  for x in names do
    let some l := lookup env x | throw (x.error "ARG: 临时接收者缺少布局")
    retire x l.value

private partial def materialize (m : Module) (ms : Modes) (start : Env)
    (steps : Array Temporaries.Step) : Gen Env := do
  let mut env := start
  for step in steps do
    match step with
    | .guarded op dst inner rhs release =>
      -- dst 已保存左值。只在需要时执行右侧，分支结束后只留下 Bool 结果。
      let arm ← isolate do
        let localEnv ← materialize m ms env inner
        emit (.assign dst (← rewriteRhs m ms localEnv rhs))
        releaseArgs localEnv release
      let (yes,no) := if op.text == "and" then (arm,#[]) else (#[],arm)
      emit (.branch op (.var dst) yes no)
    | .bind s =>
      if s.ty.any (compound m) then
        if s.rhs matches .var .. | .field .. then
          -- 先读普通列。资源列与可用性标记仍在最终调用处检查、移交。
          let x ← argumentName s.name s.rhs
          let some v ← select env x | throw (x.error "TYPE: 需要复合实参")
          requireType x s.ty v.ty
          for (k,ty) in v.leaves, i in [:v.leaves.length] do
            unless ty.resource do emit (.bind (Temporaries.member s.name i) (some ty) (.var k))
        else
          let some v ← make? m ms env s.name s.rhs | throw (s.name.error "ARG: 需要复合实参")
          requireType s.name s.ty v.ty
          env ← install m env s.name v
      else
        emit (.bind s.name s.ty (← rewriteRhs m ms env s.rhs))
      releaseArgs env s.release
  return env

-- 独立调用中，立即调用的闭包或首个回调先于其余实参求值。用一条语句的作用域
-- 保存需要写回或移交的环境，让下一条语句能用归还的值。后续实参不能提前求值。
private def scopeCallback (m : Module) (ms : Modes) (s : Stmt) : Gen Stmt := do
  let .discard p (.call head args) := s | return s
  let some base := args[0]? | return s
  let some k := directLambda? m ms base | return s
  let raw ← fresh k "callback"
  let x := {raw with text := raw.text.replace "." "_"}
  let call := if head.text == "#apply" then Expr.call x (args.extract 1 args.size)
              else Expr.call head (args.set! 0 (.var x))
  return .scope p #[.bind x none base, .discard p call]

private partial def block (m : Module) (ms : Modes) (start : Env) (body : Array Stmt) : Gen Unit := do
  let mut env := start
  for stmt in body do
    if let .branch p (.call k #[src,.var i]) _ no := stmt then
      if k.text == "#inBounds" then
        let (base,vec) ← indexed m env k src
        let len := match vec with
          | some (_,n) => Expr.var n
          | none => .call {p with text := "#arrayLength"} #[base]
        let test := Expr.binary {p with text := "<"} (.var i) len
        emit (.branch p test #[] (← isolate (block m ms env no)))
        continue
    if let .bind x (some a) (.call op args) := stmt then
      if let some intent := op.loan? then
        env ← match args with
          | #[src] => borrowPlace m env x a op intent src
          | #[src,.var i] => borrowIndex m env x a op intent src i
          | _ => throw (op.error "LOAN: 无效的借用位置")
        continue
    let prepare := fun (e : Expr) (wrap : Expr → Stmt) (nested : Bool) => do
      let p ← plan m ms env e nested
      let inner ← materialize m ms env p.steps
      pure (inner,wrap p.value,p.release)
    let stmt ← scopeCallback m ms stmt
    let (inner,s,release) ← match stmt with
      | .bind x ann e => prepare e (.bind x ann) false
      | .bindMatch p x ann e => prepare e (.bindMatch p x ann) false
      | .ret p e => prepare e (.ret p) false
      | .discard p e => prepare e (.discard p) false
      | .assign x e => prepare e (.assign x) false
      | .write x e => prepare e (.write x) true
      | .branch p e a b => prepare e (fun test => .branch p test a b) true
      | .attempt p e x a b => prepare e (fun init => .attempt p init x a b) true
      | _ => pure (env,stmt,[])
    env := inner
    match s with
    | .bind x ann e =>
      if let some ty := ann then
        if x.text == "#element_layout" then
          let (size,_) ← ownedLayout m x ty
          if size == 0 then throw (x.error "LAYOUT: 空载荷")
          continue
        if let .call k _ := e then
          if k.text == "#element_take" && compound m ty then
            -- 取出完整的槽后再拆箱。未激活的枚举载荷仍保留空位。
            let box ← fresh x "element"
            let v ← layout m x ty
            emit (.bind box (some (.cell ty)) (← rewrite m ms env e))
            emit (.openCell box ty v.leaves)
            env ← install m env x v
            continue
      -- 查询现有复合绑定只需验证其活性，无须将借来的字段移入临时对象。
      if x.text == "#query" then
        if let .var src := e then
          if let some l := lookup env src then
            requireType x ann l.value.ty
            mark l src
            continue
      if let some v ← make? m ms env x e then
        requireType x ann v.ty
        env ← install m env x v
      else
        let rhs ← rewriteRhs m ms env e
        emit (.bind x ann rhs)
        env := (x.text,none) :: env
    | .bindMatch p x ann rhs => env ← bindMatch m ms env p x ann rhs
    | .unpack ctor names src => env ← unpack m env ctor src names
    | .assign x e => replace m ms env x e
    | .write x e => emit (.write (← place env x) (← rewrite m ms env e))
    | .discard t e =>
      if let some ty := compoundResult? m env e then
        let (v,_) ← receive m ms env t e ty
        discardValue m t v
      else emit (.discard t (← rewrite m ms env e))
    | .ret t e => finish m ms env t e
    | .cases p src arms => dispatch m ms env p src arms (block m ms)
    | .attempt t init x a b =>
      -- 两条路径都接管初值。成功时移入原槽，失败时由该臂清理。
      if let .var src := init then
        if let some l := lookup env src then
          if compound m l.value.ty then
            mark l src true
            let raw ← fresh t "storage"
            let v := l.value
            let (size,alignment) ← ownedLayout m t v.ty
            if size == 0 then throw (src.error "LAYOUT: 空载荷")
            let request := Expr.call {t with text := "#storage"} #[.num t size,.num t alignment]
            let owners := v.owners
            emit (.ports owners false)
            let yes ← isolate do
              emit (.ports owners true)
              emit (.seal x (some raw) v.ty v.leaves)
              block m ms ((x.text,none) :: env) a
            let no ← isolate do
              emit (.ports owners true)
              block m ms env b
            emit (.attempt t request raw yes no)
            continue
      emit (.attempt t (← rewrite m ms env init) x
        (← isolate (block m ms ((x.text,none) :: env) a)) (← isolate (block m ms env b)))
    | .branch p test a b =>
      emit (.branch p (← rewrite m ms env test)
        (← isolate (block m ms env a)) (← isolate (block m ms env b)))
    | .loop p test xs =>
      let test ← plan m ms env test
      if test.steps.isEmpty then
        emit (.loop p (← rewrite m ms env test.value) (← isolate (block m ms env xs)))
      else
        -- 条件产生的语句位于循环顶部。continue 重新执行条件，break 不执行下一次。
        let body ← isolate do
          let inner ← materialize m ms env test.steps
          let cond ← rewrite m ms inner test.value
          emit (.branch p cond #[] #[.jump {p with text := "break"}])
          block m ms env xs
        emit (.loop p (.bool p true) body)
    | .scope p xs =>
      -- match f(x) 的临时名字只在展开子块可见。交接发生在选择分支之前，
      -- 由 dispatch 的作用域接管结果，避免把 f 消耗的 x 当作要归还的外层值。
      if let #[.bind x none _, .cases _ src _] := xs then
        if p.text == "match" && x.text.startsWith "#match" && x.text == src.text then
          block m ms env xs
          continue
      emit (.scope p (← isolate (block m ms env xs)))
    | .jump .. => emit s
    | _ => throw "内部错误：重复展开"
    unless s matches .ret .. do releaseArgs env release

private def lower (m : Module) (ms : Modes) (env : Env) (f : Func) : Gen Func := do
  modify fun s => {s with
    result := f.result
    releases := []
    restores := []
    privateFields := m.hiddenFields f
    privateClone := (m.hiddenFields f).filter fun (_,lib) => lib.startsWith "#"}
  let mut names := env
  let mut intents := f.intents
  let mut widths := #[]
  let mut params := #[]
  let mut prologue := #[]
  for (x,ty) in f.params do
    if compound m ty then
      let v ← layout m x ty
      if f.isRelease && v.owners.isEmpty then throw (x.error "RELEASE: 需要至少一个资源字段")
      widths := widths.push v.leaves.length
      params := params ++ v.leaves.toArray
      if let some intent := f.intents.lookup x.text then
        intents := v.leaves.map (fun (k,_) => (k.text,intent)) ++ intents
      prologue := prologue.push (Stmt.bind x (some .unit) .unit)
      let mut localValue := v
      if f.isRelease then
        -- 把形参移入清理帧。普通 Move 推导出 taken，剩余字段沿正常出口清理。
        let before := (← get).code
        modify fun s => {s with code := #[]}
        localValue ← transfer v x "self"
        prologue := prologue ++ (← get).code
        modify fun s => {s with code := before}
        let .product _ fs := localValue | throw (x.error "RELEASE: 需要结构体")
        for (_,child) in fs do track m child
      else track m v
      names := (x.text,some ⟨localValue,some x,false,f.isRelease,(f.intents.lookup x.text).getD .byValue⟩) :: names
    else
      params := params.push (x,ty)
      widths := widths.push 1
  if f.isRelease && !params.any (·.2.resource) then
    throw (f.name.error "RELEASE: 需要至少一个资源字段")
  let body ← isolate (block m ms names f.body)
  let f := if prologue.isEmpty then f else {f with groups := [params.toList], widths := widths.toList}
  let outputs ← if compound m f.result then do
      let v ← layout m f.name f.result
      pure (some (v.leaves.map Prod.snd))
    else pure none
  return {f with body := prologue ++ body,outputs,intents,releases := (← get).releases, restores := (← get).restores}

private def pass (m : Module) (ms : Modes) : Gen Module := do
  let mut fs := #[]
  for f in m.funcs do
    let env := f.params.toList.map fun (x,_) => (x.text,none)
    fs := fs.push (← lower m ms env f)
  let mut i := 0
  while i < (← get).extra.size do
    let j := (← get).extra[i]!
    fs := fs.push (← lower m ms j.env j.fn)
    i := i + 1
  return {m with funcs := fs}

-- rewrite 按已展开的叶子数切分参数。第一轮也要按同一布局提供权限，
-- 否则后一个 Owned 的 taken 可能落进前一个 ref 或 mut 结构体的字段。
private def initialModes (m : Module) : Gen Modes := do
  let mut result := #[]
  for f in m.funcs, (name,source) in Modes.infer m do
    if !f.params.any (fun (_,ty) => compound m ty) then
      result := result.push (name,source)
      continue
    let mut modes := #[]
    for (x,ty) in f.params, mode in source do
      if compound m ty then
        for (_,leaf) in (← layout m x ty).leaves do
          let fallback := if leaf.resource then Passing.shared else Passing.value
          modes := modes.push (Modes.declared f x leaf fallback)
      else
        modes := modes.push mode
    result := result.push (name,modes.toList)
  return result.toList

-- 复合参数权限已经在收敛轮次得到验证，交给降级器直接使用。
def runWithModes (m : Module) (parentTickets : List String := []) : Check (Module × Modes) := do
  validate m
  let (initial,_) ← (initialModes m).run {}
  let mut ms := initial
  -- 构造器和回调展开后，形参可能从只读变为移交。用最后的实参契约复核字段访问。
  for _ in [:m.funcs.size + 3] do
    let (out,_) ← (pass m ms).run {parentTickets}
    let actual := Modes.infer out
    if actual == ms then
      for f in out.funcs do
        let mut modes := (actual.lookup f.name.text).getD []
        for width in f.widths do
          let group := (modes.take width).filter Passing.heap
          if group.contains .taken && !group.all (· == .taken) then
            throw (f.name.error "BALANCE: 复合形参必须整体归还或整体移交")
          modes := modes.drop width
      return (out,actual)
    ms := actual
  throw "MODE: 复合参数未收敛"

def run (m : Module) (parentTickets : List String := []) : Check Module := do
  return (← runWithModes m parentTickets).1

end Accord.Expand
