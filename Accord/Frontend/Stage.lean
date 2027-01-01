import Accord.Frontend.LocalModules
import Accord.Frontend.Infer
import Accord.Frontend.Methods
import Accord.Frontend.Stdlib
import Accord.IR.Data

/-! 按需提升和实例化。L1 只能看到已经检查过的标量和选定实现的直接调用。 -/
namespace Accord.Stage

private structure Local where
  ty : Ty
  value : Option Int := none
  length : Option Int := none
  deriving Inhabited

private abbrev Env := List (String × Local)

-- 未证明值保持不变时忘掉旧常量，避免把修改前的值当成新布局。
private partial def writes (ctx : Context) (e : Expr) : List String := Id.run do
  match e with
  | .call t args =>
    if t.text == "type_of" then return []
    let mut ns := []
    if let x :: _ :: _ := t.text.splitOn "." then
      if (find? ctx.m t.text).isNone then ns := x :: ns
    let modes := ctx.modes.lookup t.text
    let primitive := modes.isNone && ((Binary.parse t.text).isSome || t.text == "bit_not")
    for a in args, i in [:args.size] do
      ns := writes ctx a ++ ns
      if let .var x := a then
        if !primitive && !(modes.bind (·[i]?)).any (· == .value) then
          ns := x.text :: ns
    return ns
  | .alloc _ a => return writes ctx a
  | .binary _ a b => return writes ctx a ++ writes ctx b
  | _ => return []

private def staticInt (ctx : Context) (env : Env) (p : Token) (a : Ty) (e : Expr) : Gen Int := do
  let mut args := #[]
  let changed := writes ctx e
  for n in (uses [] true e).eraseDups do
    if let some v := env.lookup n then
      if changed.contains n then throw (p.error s!"L2: 求值不能写回外层变量 {n}")
      let some val := v.value | throw (p.error s!"L2: {n} 依赖运行期的值")
      let x := {p with text := n}
      args := args.push (.bind x (some v.ty) (.num x val))
  withStepBudget fun steps =>
    (evaluate ctx.m ctx.needs p a e args steps ctx.limits.heap).mapError fun err =>
      p.error s!"L2: 静态整数求值失败，{err}"

private def specialize (ctx : Context) (env : Env) (p : Token) (f : Func)
    (args : Array (Expr × Ty)) (caller : Types := []) (expected : Option Ty := none) : Gen (Expr × Ty) := do
  if args.size != f.params.size then throw (p.error "ARITY: 特化需要完整实参")
  let mut types : Types := []
  for (x,a) in f.params, (e,got) in args do
    if a != typeTy && a != ctorTy then continue
    if let .var k := e then
      if (env.lookup k.text).isSome then throw (k.error "TYPE: 实参是值")
    let ty ← if a == ctorTy then do
        let .var k := e | throw (p.error "TYPE: 需要一元类型构造器")
        if (constructor ctx.m k.text).isNone then throw (k.error "TYPE: 需要一元类型构造器")
        pure (Ty.named k.text)
      else if let .call k _ := e then do
        if k.text == "type_of" then pure got
        else resolve ctx.m [] p (← ofExcept (TypeFlow.term ctx.m caller p e))
      else ofExcept (TypeFlow.term ctx.m caller p e)
    types := (x.text,ty) :: types
  types ← inferInputs ctx p f args types expected
  let mut values := []
  let mut runtime := #[]
  let ns := (ctx.needs.lookup f.name.text).getD []
  for (x,a) in f.params, (e,_) in args, i in [:args.size] do
    unless a == typeTy || a == ctorTy do
      if ns.contains i then
        if ((ctx.modes.lookup f.name.text).bind (·[i]?)).any Passing.exclusive then
          throw (x.error "L2: 静态形参不能写回调用者")
        let ty ← resolve ctx.m types x a
        let n ← staticInt ctx env p ty e
        values := (x.text,n) :: values
      else runtime := runtime.push e
  let g ← enqueue ctx p f types values
  return (.call {p with text := g.name.text} runtime,g.result)

private def application (a : Ty) (count : Nat) : Ty := Id.run do
  let mut ty := a
  let mut left := count
  repeat
    let .arrow ps r := ty | break
    if ps.length > left then break
    ty := r
    left := left-ps.length
    if left == 0 then break
  return ty

-- 类型关联入口已精确解析。仅剩的 heap 或局部绑定可作为分配器。
private def allocation? (ctx : Context) (env : Env) (site : Token) (xs : Array (Expr × Ty)) :
    Gen (Option (Expr × Ty)) := do
  let [receiver,"try_new"] := site.text.splitOn "." | return none
  if (find? ctx.m site.text).isSome then return none
  let atSite := fun n => {site with text := n}
  let (allocator,ty) ← if receiver == "heap" then
      pure (Expr.var (atSite "heap"),Ty.named "HeapAlloc")
    else do
      let some binding := env.lookup receiver | do
        if ctx.m.enums.any (·.name.text == receiver) then return none
        if receiver == "Arena" then throw (site.error "IMPORT: 需要 import std.memory.arena;")
        throw (site.error s!"UNBOUND: 未找到类型或分配器 {receiver}")
      pure (Expr.var (atSite receiver),binding.ty)
  unless ctx.m.libraries.contains "memory.owned" do
    throw (site.error "IMPORT: 分配器点调用需要 import std.memory.owned;")
  let some f := find? ctx.m "try_new" | throw (site.error "IMPORT: 缺少 std.memory.owned 的构造函数")
  let #[(value,payload)] := xs | throw (site.error "ARITY: try_new 需要一个初值")
  let name ← match payload with
    | .integer k => pure (toString k)
    | .f64 => pure "f64"
    | .bool => pure "Bool"
    | .named n => pure n
    | _ => throw (site.error s!"TYPE: 无法为 {payload} 构造 Owned")
  let args := #[(Expr.var (atSite name),typeTy),(allocator,ty),(value,payload)]
  -- 唯一的静态参数是已解析的载荷类型，不能被调用点的同名值遮蔽。
  return some (← specialize ctx [] site f args)

-- 容器模板显式提供元素类型。步长、对齐、上限及准备元素必须选用同一种表示。
private structure ElementSlot where
  ty : Ty
  boxed : Bool
  layout : CellLayout

private def elementSlot (m : Module) (job : Job) (t : Token) (arg : Expr) : Gen ElementSlot := do
  let ty ← resolve m [] t (← ofExcept (TypeFlow.term m job.types t arg))
  -- 只封装复合 Move 值。标量、Copy 和已有 Owned 均直接存入槽内。
  let boxed := match ty with
    | .named n | .applied n _ => concrete m n && !Interfaces.satisfies m "Copy" ty
    | _ => false
  let layout ← ofExcept (elementLayout m t (if boxed then Ty.cell ty else ty))
  if layout.size == 0 then throw (t.error "LAYOUT: 空载荷")
  return ⟨ty,boxed,layout⟩

-- 只有标准库自己的模板能提出这些请求。类型实参在这里消去，不进入运行期。
private def bufferCall (m : Module) (job : Job) (t : Token) (arg : Expr) (args : Array Expr) :
    Gen (Expr × Ty) := do
  let slot ← elementSlot m job t arg
  let l := slot.layout
  let op := {t with text := "#element_" ++ t.text, postfixCall := false}
  match t.text, args with
  | "stride", #[] =>
    -- 步长可能只是一个指针的宽度。待数据类型具化后再核对其指向的实际载荷，
    -- 即使没有插入任何元素也不能略去。Expand 消去此检查，不生成运行期代码。
    if slot.boxed then
      let site := job.f.instantiatedAt.getD t
      let check := Stmt.bind {site with text := "#element_layout"} (some slot.ty) .unit
      modify fun s => {s with queries := s.queries.push check}
    return (.num t l.size,.integer .usize)
  | "alignment", #[] => return (.num t l.alignment,.integer .usize)
  | "max_capacity", #[] => return (.num t ((m.target.range .usize).hi / l.size),.integer .usize)
  | "swap_last", #[b,i] => return (.call op #[b,i,.num t l.size,.num t l.alignment],.unit)
  | "get", #[b,i] | "take", #[b,i] => return (.call op #[b,i],slot.ty)
  | "take", #[b] => return (.call op #[b],slot.ty)
  | "append", #[b,x] | "relocate", #[b,x] => return (.call op #[b,x],.unit)
  | "set", #[b,i,x] => return (.call op #[b,i,x],.unit)
  | _, _ => throw (t.error s!"TYPE: 无效的内部元素操作 {t.text}")

-- 这里仅处理 matchOnce 生成的一次求值。直接存储时消去失败臂，
-- 封箱时沿用普通分配的成功移交与失败清理。
private def prepareElement (m : Module) (job : Job) (body : Array Stmt) : Gen (Array Stmt) := do
  unless job.f.library == some "collections.vec" do return body
  let #[.bind dst none (.call t #[.var base,arg,value]),.cases p src arms] := body | return body
  unless dst.text == src.text && t.postfixCall && base.text == "Buffer" && t.text == "try_prepare" do return body
  let #[(ok,some x,yes),(err,some unused,no)] := arms | throw (p.error "MATCH: 无效的元素准备分支")
  unless ok.text == "Ok" && err.text == "Err" && unused.text == "_" do
    throw (p.error "MATCH: 准备元素需要 Ok 与 Err(_) 分支")
  let slot ← elementSlot m job t arg
  if slot.boxed then return #[.attempt p value x yes no]
  return #[.bind x (some slot.ty) value] ++ yes

private def fieldStep (m : Module) (owner : Ty) (key : Token) : Gen Ty := do
  if let .overflow k := owner then
    return if key.text == "value" then .integer k else .bool
  let (n,args) ← match owner with
    | .named n => pure (n,[])
    | .applied n args => pure (n,args)
    | _ => return .unit
  let some d := m.records.find? (·.name.text == n) | return .unit
  let some (_,a) := d.fields.find? (·.1.text == key.text) | return .unit
  resolve m ((d.parameters.map Token.text).zip args) key a

-- 保留原绑定和整条字段路径。每一步均以外层实际类型替换字段形参，
-- 真正的字段可见性、借用和写回仍由展开器和降级器核对。
private def fieldType (m : Module) (owner : Ty) (key : Token) : Gen Ty :=
  (key.text.splitOn ".").foldlM (fun ty k => fieldStep m ty {key with text := k}) owner

private def localPath (t : Token) (root : String) (keys : List String) : Expr :=
  let x := {t with text := root}
  if keys.isEmpty then .var x else .field x {t with text := String.intercalate "." keys}

-- read/write 也能是普通方法。先按完整路径辨认堆单元，不能把堆访问改成方法。
private def accessTarget (m : Module) (env : Env) (t : Token) : Gen (Option (Expr × Ty)) := do
  let root :: keys := t.text.splitOn "." | return none
  let some owner := env.lookup root | return none
  let base := localPath t root keys
  let ty ← if let .field _ key := base then fieldType m owner.ty key else pure owner.ty
  return some (base,ty)

private partial def rewrite (ctx : Context) (job : Job) (env : Env) (e : Expr)
    (expected : Option Ty := none) : Gen (Expr × Ty) := do
  let go := fun arg => rewrite ctx job env arg none
  let defaultTy := Ty.integer ctx.m.target.defaultInt
  match e with
  | .num .. => return (e,defaultTy)
  | .byte .. => return (e,.integer .u8)
  | .str .. => return (e,.str)
  | .real .. => return (e,.f64)
  | .bool .. => return (e,.bool)
  | .unit => return (e,.unit)
  | .alloc t init =>
    let (v,a) ← go init
    return (.alloc t v,Ty.owned a)
  | .read x =>
    let some (base,ty) ← accessTarget ctx.m env x | return (e,.i32)
    if ty.payload?.isNone && ctx.methods.contains "read" then
      return ← rewrite ctx job env (.call {x with text := "read", postfixCall := true} #[base]) expected
    return (e,ty.payload?.getD .i32)
  | .var x | .clone x =>
    if let some v := env.lookup x.text then
      if v.length.isSome then throw (x.error "L2: 类型不能作为运行期值")
      return (e,v.ty)
    if let some f := find? ctx.m x.text then
      -- 无值捕获的匿名函数直接以名字出现，签名仍可引用外层的类型实参。
      if x.text.startsWith "#lambda" then
        if (ctx.needs.lookup x.text).isSome then
          throw (x.error "L2: 含静态形参的匿名函数不能直接作为值，请先给齐实参")
        if f.needsTypes then
          for param in f.inferred do
            if (job.types.lookup param.text).isNone then
              throw (param.error s!"TYPE: 无法确定匿名函数的类型参数 {param.text}，请给出具体类型")
          let g ← enqueue ctx x f job.types []
          return (.var {x with text := g.name.text},g.signature)
      return (e,f.signature)
    return (e,.named x.text)
  | .field obj key =>
    let some owner := env.lookup obj.text | return (e,.unit)
    return (e,← fieldType ctx.m owner.ty key)
  | .binary op l r =>
    let (l,a) ← go l
    let (r,b) ← go r
    let a := if l.useRightWidth (some b) ctx.m (fun n => (env.lookup n).isSome) then b else a
    return (.binary op l r,if op.shortCircuit || (Binary.parse op.text).any Binary.comparison then .bool else a)
  | .call t args =>
    -- 局部接收者和复合表达式的后缀调用共用同一个解析入口。
    if let x :: k :: rest := t.text.splitOn "." then
      if let some v := env.lookup x then
        -- 仅两段名字存在 vec.get(vec, i) 与 vec.get(i) 的限定入口歧义。
        if !rest.isEmpty || asReceiver ctx t v.ty args.size then
          let path := k :: rest
          let base := localPath t x path.dropLast
          let call := Expr.call {t with text := path.getLast!, postfixCall := true} (#[base] ++ args)
          return ← rewrite ctx job env call expected
      else if rest.isEmpty && x != "heap" && !ctx.m.interfaces.any (·.name.text == x) then
        checkAssociatedSpelling ctx t
    if job.f.library == some "collections.vec" && t.postfixCall then
      if let #[.var base,param] := args then
        if base.text == "Buffer" then return ← bufferCall ctx.m job t param #[]
      if let some receiver := args[0]? then
        let path := match receiver with
          | .var x => some x
          | .field x k => some {x with text := x.text ++ "." ++ k.text}
          | _ => none
        if let some target := path then
          if let some (b,.storage) ← accessTarget ctx.m env target then
            if t.text == "byte_len" && args.size == 1 then
              return (.call {t with text := "buffer_size", postfixCall := false} #[b],.integer .usize)
            let some param := args[1]? | throw (t.error "TYPE: 缺少元素类型")
            return ← bufferCall ctx.m job t param (#[b] ++ args.extract 2 args.size)
    if !t.postfixCall && t.text == "array_len" then
      if let #[.var x] := args then
        if let some n := (env.lookup x.text).bind (·.length) then return (.num t n,defaultTy)
      -- 值实参仍须求值，交给 Lower 处理其类型、调用效果和长度。
      let #[arg] := args | throw (t.error "ARITY: array_len 需要一个数组")
      return (.call t #[(← go arg).1],.integer .usize)
    if !t.postfixCall && t.text == "type_of" then
      let #[arg] := args | throw (t.error "ARITY: type_of 需要一个表达式")
      let (rhs,a) ← go arg
      if let .named name := a then
        unless concrete ctx.m name && (Interfaces.params? ctx.m name).any List.isEmpty do
          throw (t.error "TYPE: type_of 需要能独立确定类型的表达式")
      -- 用不可由源码构造的内部作用域复用普通类型和活性检查。
      let probe := Stmt.scope {t with text := "#type_of"}
        #[.bind {t with text := "#query"} (some a) rhs]
      modify fun s => {s with queries := s.queries.push probe}
      return (e,a)
    let xs ← args.mapM go
    -- 每个实参只改写一次，接收者只越过前置的静态类型实参。
    let (t,xs) ← if !t.postfixCall && (env.lookup t.text).isSome then pure (t,xs)
      else selectMethod ctx job t xs
    if t.text.startsWith "#field_" then
      let some (base,a) := xs[0]? | throw (t.error "FIELD: 缺少接收者")
      let key := {t with text := (t.text.drop 7).toString}
      return (.call t #[base],← fieldType ctx.m a key)
    if t.text == "#apply" then
      let some (_,head) := xs[0]? | throw (t.error "ARITY: 缺少调用目标")
      return (.call t (xs.map Prod.fst),application head (args.size - 1))
    if ctx.m.libraries.contains "concurrency.task" then
      if TypedTask.isSpawn t.text then
        if let some (Expr.var x) := args[0]? then
          return (.call t (xs.map Prod.fst),TypedTask.handle x.text)
      if t.text == "task.result" then
        if let some (_,a) := xs[0]? then
          if let some key := TypedTask.worker? a then
            if let some f := find? ctx.m key then return (.call t (xs.map Prod.fst),f.result)
    if t.text.endsWith ".try_new" then
      if let some call ← allocation? ctx env t xs then return call
    let vals := xs.map Prod.fst
    if let some v := env.lookup t.text then return (.call t vals,application v.ty vals.size)
    let n := t.text
    if n.startsWith "#impl[Release," then
      throw (t.error "RELEASE: release 仅由编译器调用")
    let call := Expr.call {t with text := n} vals
    if let some g := (← get).keys.lookup n then return (call,application g.signature vals.size)
    if call.storageRequest?.isSome then return (call,.storage)
    if let some f := find? ctx.m n then
      if f.result == typeTy then return (e,typeTy)
      if f.captures > 0 then
        -- 创建闭包只传捕获组，函数本身的组要留给后续调用。
        unless f.captures == xs.size do throw (t.error "ARITY: 闭包环境不完整")
        let mut types := job.types
        for x in f.inferred, (_,ty) in xs do types := (x.text,ty) :: types
        let g ← enqueue ctx t f types []
        return (.call {t with text := g.name.text} vals,application g.signature vals.size)
      if f.needsTypes || (ctx.needs.lookup n).isSome then
        return ← specialize ctx env t f xs job.types expected
      return (call,application f.signature vals.size)
    if n == "array_repeat" then
      if let #[.num _ len,_] := vals then
        let hint := expected.bind Ty.fixedArray?
        let kind := (hint.map Prod.fst).orElse fun _ => xs[1]?.bind (·.2.intKind?)
        if let some k := kind then return (call,.fixedArray k len.toNat)
    if n == "array_get" || n == "array_set" then
      if let some (_,ty@(Ty.fixedArray k _)) := xs[0]? then
        return (call,if n == "array_get" then .integer k else ty)
    if ["value_size","value_align","buffer_size","buffer_align"].contains n then return (call,.integer .usize)
    if n == "buffer_byte" then return (call,.integer .u8)
    if let some result := fixedPrimitiveResult? n then return (call,result)
    if n == "as_overflow" then
      if let some (Expr.var k) := args[0]? then
        if let some kind := IntKind.parse k.text then return (call,.overflow kind)
    if n == "valid_layout" then return (call,.bool)
    if n == "init_buffer" then return (call,Ty.owned ((xs[1]?.map Prod.snd).getD defaultTy))
    let op := Binary.parse n
    if op.isSome || n == "bit_not" then
      if op.any Binary.comparison then return (call,.bool)
      if let #[(a,_),(_,b)] := xs then
        if a.useRightWidth (some b) ctx.m (fun n => (env.lookup n).isSome) then return (call,b)
      return (call,(xs[0]?.map Prod.snd).getD defaultTy)
    if let some d := ctx.m.enums.find? (fun d => d.variants.any (·.1.text == n)) then
      return (call,.named d.name.text)
    -- 交换表达式交回目标的旧值，供后续 type_of 和泛型调用使用。
    if let some (dst,_) := call.exchange? (fun k => !concrete ctx.m k.text) then
      if let some v := env.lookup dst.text then return (call,v.ty)
    return (call,(Data.inferConstructor? ctx.m t (xs.map Prod.snd)).getD (.named n))

private def layout? (m : Module) (e : Expr) : Check (Option (Token × Ty × Expr)) := do
  let .call t args := e | return none
  if t.text == "Array" then
    let #[.var k,n] := args | throw (t.error "L2: 需要 Array(整数类型, 长度)")
    if (IntKind.parse k.text).isNone then throw (k.error "TYPE: 需要整数元素类型")
    return some (t,.integer m.target.defaultInt,n)
  if let some f := find? m t.text then
    if (arrayKind f).isSome then
      let #[n] := args | throw (t.error "ARITY: 需要数组长度")
      return some (t,f.params[0]!.2,n)
  return none

private partial def changes (ctx : Context) (body : Array Stmt) : List String := Id.run do
  let mut ns := []
  for s in body do
    match s with
    | .assign x e => ns := x.text :: writes ctx e ++ ns
    | .bind _ _ e | .bindMatch _ _ _ e | .discard _ e | .write _ e | .ret _ e => ns := writes ctx e ++ ns
    | .scope _ b => ns := changes ctx b ++ ns
    | .loop _ e b => ns := writes ctx e ++ changes ctx b ++ ns
    | .branch _ e a b | .attempt _ e _ a b =>
      ns := writes ctx e ++ changes ctx a ++ changes ctx b ++ ns
    | .cases _ _ arms => for (_,_,b) in arms do ns := changes ctx b ++ ns
    | _ => pure ()
  return ns

private def forget (env : Env) (ns : List String) : Env :=
  env.map fun (k,v) => (k,if ns.contains k then {v with value := none} else v)

-- 在数据布局展开之前，接口特化就需要 match 绑定的实际类型。
private def payloadType (m : Module) (ty : Ty) (tag : Token) : Gen Ty := do
  let (name,args) ← match ty with
    | .named n => pure (n,[])
    | .applied n args => pure (n,args)
    | _ => return .unit
  let some d := m.enums.find? (·.name.text == name) | return .unit
  let tag := if tag.text == "_" then
      match m.carrier? name with
      | some .optional => {tag with text := "Some"}
      | some .fallible => {tag with text := "Ok"}
      | _ => tag
    else tag
  let some (_,payload) := d.variants.find? (·.1.matchesVariant tag) | return .unit
  resolve m ((d.parameters.map Token.text).zip args) tag payload

private def takeQueries : Gen (Array Stmt) := do
  let xs := (← get).queries
  unless xs.isEmpty do modify fun s => {s with queries := #[]}
  return xs

private def typeBinding (ctx : Context) (job : Job) (env : Env) (p : Token)
    (ann : Option Ty) (e : Expr) : Gen (Option Ty) := do
  match e with
  | .call k _ =>
    if k.text == "type_of" then return some (← rewrite ctx job env e).2
    if (TypeFlow.function? ctx.m k.text).isNone && k.text != "#ownedType" && ann != some typeTy then
      return none
  | .var k =>
    if (env.lookup k.text).isSome then return none
    if ann != some typeTy && (job.types.lookup k.text).isNone &&
        (Ty.builtin? k.text).isNone &&
        !ctx.m.records.any (fun d => d.name.text == k.text && !d.fields.isEmpty) &&
        !ctx.m.enums.any (·.name.text == k.text) then return none
  | _ => return none
  let t ← ofExcept (TypeFlow.term ctx.m job.types p e)
  return some (← resolve ctx.m [] p t)

private partial def block (ctx : Context) (initial : Job) (d : Demand) (path : List Nat)
    (start : Env) (body : Array Stmt) : Gen (Array Stmt) := do
  let mut job := initial
  let mut env := start
  let outer := (← get).queries
  modify fun s => {s with queries := #[]}
  let mut out := #[]
  for s in body, i in [:body.size] do
    let here := i :: path
    let sub := fun j => block ctx job d (j :: here)
    let go := fun arg => rewrite ctx job env arg none
    let nextEnv := forget env (changes ctx #[s])
    match s with
    | .bind x ann e =>
      if let some (p,ty,len) ← ofExcept (layout? ctx.m e) then
        if (env.lookup x.text).isSome || (ann.isSome && ann != some typeTy) then
          throw (x.error "L2: 数组布局需要新类型名")
        let (len,a) ← go len
        let n ← staticInt ctx env p (if p.text == "Array" then a else ty) len
        if n < 0 || !(ctx.m.target.range .usize).fits n then throw (p.error "L2: 数组长度超出 usize")
        out := out ++ (← takeQueries)
        env := (x.text,⟨typeTy,none,some n⟩) :: env
        continue
      if (env.lookup x.text).any (·.length.isSome) then throw (x.error "L2: 布局名冲突")
      if let some alias ← typeBinding ctx job env x ann e then
        if ann.isSome && ann != some typeTy then throw (x.error "TYPE: 需要 Type")
        if (env.lookup x.text).isSome || (job.types.lookup x.text).isSome || concrete ctx.m x.text then
          throw (x.error "DUPLICATE: 类型名冲突")
        job := {job with types := (x.text,alias) :: job.types}
        out := out ++ (← takeQueries)
        continue
      let ann ← ann.mapM fun t => resolve ctx.m job.types x t
      let (e,a) ← rewrite ctx job env e ann
      out := out ++ (← takeQueries)
      let ty := ann.getD a
      if let some origin := d.bindings.lookup here then
        let n ← try staticInt ctx env x ty e catch err =>
          throw (origin.error s!"L2: {origin.text} 要求静态实参，{err}")
        env := (x.text,⟨ty,some n,none⟩) :: env
        out := out.push (.bind x (some ty) (.num x n))
      else
        env := (x.text,⟨ty,none,none⟩) :: nextEnv
        out := out.push (.bind x ann e)
      continue
    | .bindMatch p x ann e =>
      let ann ← ann.mapM fun t => resolve ctx.m job.types x t
      let (rhs,ty) ← go e
      let ok ← payloadType ctx.m ty p.keep
      out := out ++ (← takeQueries)
      out := out.push (.bindMatch p x ann rhs)
      env := (x.text,⟨ann.getD ok,none,none⟩) :: nextEnv
      continue
    | .ret p e => out := out.push (.ret p (← rewrite ctx job env e (some job.f.result)).1)
    | .assign x e => out := out.push (.assign x (← rewrite ctx job env e ((env.lookup x.text).map Local.ty)).1)
    | .write x e =>
      let dst ← accessTarget ctx.m env x
      if let some (base,_) := dst.filter (fun (_,ty) => ty.payload?.isNone && ctx.methods.contains "write") then
        let call := Expr.call {x with text := "write", postfixCall := true} #[base,e]
        out := out.push (.discard x (← go call).1)
      else out := out.push (.write x (← go e).1)
    | .discard p e => out := out.push (.discard p (← go e).1)
    | .scope p b => out := out.push (.scope p (← sub 0 env (← prepareElement ctx.m job b)))
    | .branch p e a b =>
      let child := forget env (writes ctx e)
      out := out.push (.branch p (← go e).1 (← sub 0 child a) (← sub 1 child b))
    | .loop p e b =>
      out := out.push (.loop p (← rewrite ctx job nextEnv e).1 (← sub 0 nextEnv b))
    | .attempt p e x a b =>
      let child := forget env (writes ctx e)
      let (init,ty) ← go e
      let cell := if init.storageRequest?.isSome then .storage else Ty.owned ty
      out := out.push (.attempt p init x
        (← sub 0 ((x.text,⟨cell,none,none⟩) :: child) a) (← sub 1 child b))
    | .cases p x arms =>
      let mut branches := #[]
      for (k,t,b) in arms, j in [:arms.size] do
        let ty ← payloadType ctx.m ((env.lookup x.text).map (·.ty) |>.getD .unit) k
        let child := if let some y := t then (y.text,⟨ty,none,none⟩) :: env else env
        branches := branches.push (k,t,← sub j child b)
      out := out.push (.cases p x branches)
    | .unpack c names x =>
      if let some r := ctx.m.records.find? (·.name.text == c.text) then
        let types := match (env.lookup x.text).map (·.ty) with
          | some (.applied _ args) => (r.parameters.map Token.text).zip args
          | _ => []
        for n in names, (_,a) in r.fields do
          let ty ← resolve ctx.m types n a
          env := (n.text,⟨ty,none,none⟩) :: env
      out := out.push (.unpack c names x)
      continue
    | _ => out := out.push s
    let checks ← takeQueries
    unless checks.isEmpty do out := (out.pop ++ checks).push out.back!
    env := nextEnv
  modify fun s => {s with queries := outer}
  return out

private def process (ctx : Context) (job : Job) : Gen Func := do
  let f := job.f
  let mut env : Env := []
  let mut init := #[]
  for (x,a) in f.params do env := (x.text,⟨a,none,none⟩) :: env
  if let some original := job.original then
    for (x,t) in original.params do
      if let some n := job.values.lookup x.text then
        let a ← resolve ctx.m job.types x t
        env := (x.text,⟨a,some n,none⟩) :: env
        init := init.push (Stmt.bind x (some a) (.num x n))
  let body ← block ctx job (scan ctx.needs f.body) [] env f.body
  return {f with body := init ++ body}

private def instantiate (m : Module) (limits : Limits) : Gen Module := do
  let needs := inferNeeds m.funcs
  let ctx : Context := ⟨m,needs,limits,Modes.infer m,indexMethods m⟩
  let mut fs := #[]
  let mut templates := #[]
  for f in m.funcs do
    -- 类型特化保留 clauses，等实例有了具体形参再交给 LIR。
    -- 消去静态值参数会改变契约可见的名字，尚未提供这种替换。
    if (f.total || !f.clauses.isEmpty) &&
        (f.result == typeTy || (needs.lookup f.name.text).isSome || (f.total && f.needsTypes)) then
      throw (f.name.error "LIR: 类型函数、静态值模板和泛型 total 谓词暂不支持逻辑契约")
    if f.result == typeTy then continue
    if !f.needsTypes && (needs.lookup f.name.text).isNone then
      fs := fs.push (← process ctx {f})
    else
      if f.name.text == "main" then throw (f.name.error "L2: 入口不能要求静态形参")
      templates := templates.push f
  let mut i := 0
  while i < (← get).jobs.size do
    let job := (← get).jobs[i]!
    fs := fs.push (← process ctx job)
    i := i+1
  for f in templates do
    if f.exported && !fs.any (·.name.text.startsWith (f.name.text ++ "[")) then
      throw (f.name.error "API: 公开模板需要具体实例")
  -- 在类型特化后，短方法名已有确切的形参权限。把写回义务交给原有捕获分析。
  return Parse.resolveCaptures {m with funcs := fs, interfaces := #[]}

private def specializeModule (m : Module) (limits : Limits) : Check (Module × Limits) := do
  for imp in m.implementations do
    let n := match imp.receiver with
      | .named n | .applied n _ => n
      | _ => ""
    if let some owner := m.opaqueOwner? n then
      -- 空的 Copy 实现没有方法可查。链接时 requireResourceOwner 已核对定义模块，
      -- 后续与普通结构体共用字段可复制性检查，私有字段仍受 hiddenFields 保护。
      if imp.name.text == "Release" && imp.methods.any (fun f => Module.localKey f.modulePath != owner) then
        throw (imp.name.error "PRIVATE: 不透明结构体只能在定义模块内实现 Release")
  let m ← Foreign.prepare (Interfaces.markRecords (Parse.resolveCaptures m))
  let (m,st) ← (definitions m >>= (instantiate · limits)).run {steps := limits.steps}
  return (m,{limits with steps := st.steps, instances := limits.instances - st.keys.length})

private def stage (input : Module × Array Token × Limits × Bool) : Check Module := do
  let (m,ts,limits,dotCalls) := input
  -- 快速路径也要识别嵌套块里的类型别名。
  let hasAlias := ts.zipIdx.any fun (t,i) =>
    t.text == "=" && ts[i+1]?.any fun k =>
      concrete m k.text || (Ty.builtin? k.text).isSome || k.text == Stdlib.cellName
  if !hasAlias && !dotCalls && m.interfaces.isEmpty && m.implementations.isEmpty &&
      !m.funcs.any (fun f => f.needsTypes || f.method.isSome) &&
      !ts.any (fun t => ["Array","Type","type_of","array_len","try_new"].contains t.text) then return m
  -- L2 可能擦除声明，先检查原始外部边界，再由 compile 复核生成物。
  return (← specializeModule m limits).1

private def finish (input : Module × Array Token × Limits × Bool) (instances : Nat) : Check Module := do
  let m ← Data.prepare (← stage input) instances
  return {m with implementations := #[]}

def prepare (src : SourceText) (target : IntTarget := {}) (limits : Limits := {}) : Check Module := do
  finish (← LocalModules.prepare specializeModule src target limits) limits.instances

structure Cache where
  private mk ::
  private parts : LocalModules.Cache specializeModule

def Cache.empty : Cache := ⟨LocalModules.Cache.empty⟩

def prepareCached (src : SourceText) (limits : Limits) (old : Cache) : Check (Module × Cache × Nat) := do
  let (input,parts,reused) ← LocalModules.prepareCached specializeModule src limits old.parts
  return (← finish input limits.instances,⟨parts⟩,reused)

end Accord.Stage
