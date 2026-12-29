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
