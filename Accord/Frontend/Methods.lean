import Accord.Frontend.Generic

/-! 只有显式声明的固有方法与接口方法参与点调用。选定实现后仍走普通函数特化。 -/
namespace Accord.Stage

abbrev MethodIndex := Std.HashMap String (List (Option Implementation × Func))

def indexMethods (m : Module) : MethodIndex := Id.run do
  let mut methods : MethodIndex := {}
  for f in m.funcs do
    if let some k := f.method then
      methods := methods.insert k ((none,f) :: methods[k]?.getD [])
  for imp in m.implementations do
    for f in imp.methods do
      let k := f.name.text
      methods := methods.insert k ((some imp,f) :: methods[k]?.getD [])
  return methods

-- 已有的标准库显式入口保留完整实参形式。局部名字与模块同名时，
-- vec.get(vec, i) 是限定调用，vec.get(i) 才可能接收局部的 vec。
def asReceiver (ctx : Context) (t : Token) (ty : Ty) (count : Nat) : Bool := Id.run do
  if let some f := find? ctx.m t.text then
    return f.method.isSome && count + 1 == f.params.size &&
      f.receiver?.any (fun pat => (Interfaces.bindings? ctx.m pat ty).isSome)
  if t.text == "str.len" then return false
  if t.text.endsWith ".try_new" then
    return (ctx.methods["try_new"]?.getD []).any fun (_,f) =>
      f.receiver?.any (fun pat => (Interfaces.bindings? ctx.m pat ty).isSome)
  return true

-- 必须查看替换之前的签名。impl I for i32 中普通的 i32 形参不能冒充 Self。
private def selfPosition (m : Module) (name k : String) (arity : Nat) : Option Nat := do
  let d ← m.interfaces.find? (·.name.text == name)
  let (_,sig) ← d.methods.find? (·.1.text == k)
  let mut rest := sig
  for i in [:arity] do
    let .arrow [a] tail := rest | failure
    if a == .named "Self" then return i
    rest := tail
  failure

-- 只在未绑定的限定名查找失败后建议拼写，绝不按大小写折叠选择目标。
def checkAssociatedSpelling (ctx : Context) (t : Token) : Gen Unit := do
  if (find? ctx.m t.text).isSome then return
  let folded := t.text.toLower
  let hits := ctx.m.funcs.filter fun f =>
    f.method.isNone && !f.libraryPrivate && f.name.text.toLower == folded
  if let #[f] := hits then
    throw (t.error s!"METHOD: {t.text} 区分大小写，请使用 {f.name.text}")

private structure Candidate where
  impl : Option Implementation
  target : Ty
  decl : Func
  receiver : Nat
  label : String

-- 接口可被直接限定调用。未限定时只考虑调用方可见的接口，不能继承依赖的导入。
-- 只有以 Self 为第一个运行期形参的方法可以点调用，普通函数不参与候选。
def selectMethod (ctx : Context) (job : Job) (t : Token)
    (args : Array (Expr × Ty)) : Gen (Token × Array (Expr × Ty)) := do
  let dot := t.postfixCall
  if !dot && (find? ctx.m t.text).isSome then return (t,args)
  let (owner,k) := match t.text.splitOn "." with
    | [n,k] => if ctx.m.interfaces.any (·.name.text == n) then (some n,k) else (none,t.text)
    | _ => (none,t.text)
  let bound := job.methods.lookup k
  if !dot && owner.isNone then
    if let some key := bound then
      if key == "#ambiguous" then throw (t.error s!"AMBIGUOUS: 请用接口名限定 {k}")
      return ({t with text := key},args)
    unless ctx.methods.contains k do return (t,args)
  let mut candidates : Array Candidate := #[]
  let mut hidden := false
  for (imp,f) in ctx.methods[k]?.getD [] do
    let some i := f.receiverIndex? | continue
    let mut target := f.params[i]!.2
    let mut label := f.name.text
    let mut visible := true
    if let some d := imp then
      let name := d.name.text
      if owner.any (· != name) then continue
      visible := owner.isSome || methodVisible ctx.m job.f name
      label := name ++ "." ++ k
      -- 接口允许有前置上下文参数。直接调用时仍按 Self 所在位置选择实现。
      if let some pos := selfPosition ctx.m name k f.params.size then
        if dot && pos != i then continue
        let some (_,a) := args[if dot then 0 else pos]? | continue
        if (Interfaces.bindings? ctx.m d.receiver a).isNone then continue
        target := a
      else
        if dot then continue
        target := d.receiver
        if f.params.map Prod.snd != args.map Prod.snd then continue
      if bound.any (fun key => key != "#ambiguous" && !key.startsWith ("#impl[" ++ name ++ ",")) && owner.isNone then
        continue
    else
      if !dot then continue
      let some (_,a) := args[0]? | continue
      if (Interfaces.bindings? ctx.m target a).isNone then continue
      label := s!"impl {target} · {k}"
      visible := methodVisible ctx.m job.f f.name.text &&
        (!f.libraryPrivate || job.f.library == f.library)
      target := a
    unless visible do
      hidden := true
      continue
    candidates := candidates.push ⟨imp,target,f,i,label⟩
  if candidates.size > 1 then
    let names := String.intercalate "、" ((candidates.map (·.label)).toList.mergeSort)
    throw (t.error s!"AMBIGUOUS: {k} 有多个候选 {names}，请显式限定")
  let some c := candidates[0]? | do
    if hidden then throw (t.error s!"PRIVATE: 未导入提供 {k} 的接口或方法")
    if dot || owner.isSome then throw (t.error s!"METHOD: 找不到适用的 {t.text}，请检查接收者和接口导入")
    return (t,args)
  let mut key := c.decl.name.text
  if let some d := c.impl then
    let methods ← bindMethods ctx t d.name.text c.target
    let some actual := methods.lookup k | throw (t.error s!"INTERFACE: 缺少方法 {k}")
    key := actual
  -- 只越过静态类型实参，不调整任意两个运行期实参的求值次序。
  let i := c.receiver
  if dot && args.size <= i then throw (t.error s!"ARITY: {c.label} 缺少类型实参")
  let ordered := if !dot || i == 0 then args
    else (args.extract 1 (i+1)).push args[0]! ++ args.extract (i+1) args.size
  return ({t with text := key, postfixCall := false},ordered)

end Accord.Stage
