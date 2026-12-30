import Accord.Frontend.Parser

/-! 接口选择只依赖类型。条件沿接收者的直接类型实参递降。 -/
namespace Accord.Interfaces

abbrev Bindings := List (String × Ty)

def params? (m : Module) (n : String) : Option (List Token) :=
  ((m.records.find? (·.name.text == n)).map RecordDef.parameters).orElse fun _ =>
    (m.enums.find? (·.name.text == n)).map EnumDef.parameters

-- 首版实现头只接受完整模板或具体类型。模板沿用声明上的形参，避免把拼错的类型当通配符。
def variables (m : Module) (a : Ty) : List String := Id.run do
  let .applied n args := a | return []
  let ps := ((params? m n).getD []).map Token.text
  return if args == ps.map Ty.named then ps else []

def bindings? (m : Module) (pat a : Ty) : Option Bindings := do
  let vs := variables m pat
  if vs.isEmpty then
    guard (pat == a)
    return []
  let .applied n _ := pat | none
  let .applied k args := a | none
  guard (n == k && vs.length == args.length)
  return vs.zip args

-- 只有类型的定义模块能决定隐式复制和作用域清理。普通接口仍可跨模块实现。
def requireResourceOwner (imp : Implementation) (external : String → Bool) : Except String Unit := do
  unless ["Copy","Release"].contains imp.name.text do return
  match imp.receiver with
  | .named n | .applied n _ =>
    if external n then
      throw (imp.name.error s!"PRIVATE: 只能在 {n} 的定义模块内实现 {imp.name.text}")
  | _ => pure ()

-- 排除写错的形参名和部分模板。否则 Pair(T, i32) 会被误当作永远匹配不到的具体类型。
private partial def closed (m : Module) : Ty → Bool
  | .named n => (params? m n).any List.isEmpty
  | .applied n args =>
    let arity := if n == Stdlib.cellName then some 1 else (params? m n).map List.length
    arity == some args.length && args.all (closed m)
  | .arrow ps r => ps.all (closed m) && closed m r
  | _ => true

-- 实现头只有完整模板和具体类型两种。只要一边能匹配另一边，就不能并存，
-- 即便两个实现附加了不同约束，也不按声明次序选择或推测约束互斥。
def checkHeads (m : Module) : Except String Unit := do
  let mut seen : Std.HashMap String (List Implementation) := {}
  for imp in m.implementations do
    let ty := imp.receiver
    if let .applied .. := ty then
      if (variables m ty).isEmpty && !closed m ty then
        throw (imp.name.error s!"INTERFACE: {ty} 需要具体类型或沿用声明的全部类型形参")
    let prior := seen[imp.name.text]?.getD []
    for other in prior do
      if (bindings? m other.receiver ty).isSome || (bindings? m ty other.receiver).isSome then
        throw (imp.name.error s!"DUPLICATE: {imp.name.text} 对 {ty} 的实现与 {other.name.location} 的 {other.receiver} 重叠")
    seen := seen.insert imp.name.text (imp :: prior)

def primitiveCopy (a : Ty) := a matches .integer .. | .str | .f64 | .fixedArray .. | .bool | .unit

partial def satisfies (m : Module) (name : String) (a : Ty)
    (assume : List (String × String) := []) : Bool := Id.run do
  if name == "Copy" && primitiveCopy a then return true
  if let .named v := a then
    if assume.contains (name,v) then return true
  for imp in m.implementations do
    if imp.name.text != name then continue
    let some env := bindings? m imp.receiver a | continue
    return imp.constraints.all fun (d,x) =>
      (env.lookup x.text).any fun t => satisfies m d.text t assume
  return false

def markRecords (m : Module) : Module :=
  {m with records := m.records.map fun d =>
    {d with copyable := d.parameters.isEmpty && satisfies m "Copy" (.named d.name.text)}}

end Accord.Interfaces
