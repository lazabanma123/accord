import Accord.Frontend.Generic
import Accord.Frontend.Stdlib
import Accord.IR.Data

/-! 反射只读取当前声明快照。单次展开结束后丢弃所有句柄，只有重新解析的源码进入目标模块。 -/
namespace Accord.Stage.Reflect

open Syntax
open Run (Value SyntaxState)
abbrev Host := StateT SyntaxState (Except String)
abbrev Call := Array Value → Host Value

def intern (ts : Tokens) : Host Value := do
  let s ← get
  if ts.size > s.remaining then throw "LIMIT: L2 反射与生成的词元超出预算"
  set {s with pieces := s.pieces.push ts, remaining := s.remaining - ts.size}
  return .record #[.scalar s.pieces.size]

def index (v : Value) : Host Nat := do
  let .scalar i := v | throw "L2: 需要整数下标"
  if i < 0 then throw "L2: 下标不能为负"
  return i.toNat

def piece (v : Value) : Host Tokens := do
  let some tokens := (← get).pieces[← index v]? | throw "L2: 无效的编译期句柄"
  return tokens

def unbox (v : Value) : Host Tokens := do
  let .record #[i] := v | throw "L2: 需要编译期句柄"
  piece i

def spelling (v : Value) : Host String := do
  let #[t] ← unbox v | throw "L2: 需要单个名称"
  return t.text

def readType (m : Module) (ts : Tokens) : Check Ty := do
  let some t := ts[0]? | throw "L2: 缺少类型"
  let (a,s) ← Parse.ty.run {ts := ts.push {t with text := "<eof>"}, handles := m.handles}
  unless s.pos == ts.size do throw (t.error "L2: 需要单个类型")
  return a

private def asType (m : Module) (v : Value) : Host Ty := do
  ofExcept (readType m (← unbox v))

private def typeKey (a : Ty) : Host Value := do
  intern (← ofExcept (Parse.lex (toString a))).pop

private def parts : Ty → String × List Ty
  | .named n => (n,[])
  | .applied n args => (n,args)
  | _ => ("",[])

private def fields (m : Module) (a : Ty) : Check (RecordDef × Types) := do
  let (n,args) := parts a
  if (m.privateFields.lookup n).isSome then throw s!"REFLECT: {n} 的字段不公开"
  let some d := m.records.find? (·.name.text == n) | throw s!"REFLECT: {a} 不是结构体"
  return (d,(d.parameters.map Token.text).zip args)

private def reflectType (m : Module) (env : Types) (p : Token) (a : Ty) : Check Ty :=
  (resolve m env p a).run' {steps := ({} : Limits).steps}

private def methods (m : Module) (a : Ty) : Check (Array (Token × Token × Ty)) := do
  let mut rows := #[]
  for imp in m.implementations do
    let some env := Interfaces.bindings? m imp.receiver a | continue
    unless Interfaces.satisfies m imp.name.text a do continue
    for f in imp.methods do
      rows := rows.push (f.name,imp.name,← reflectType m env f.name f.signature)
  return rows

private def view (m : Module) (isField : Bool) : Call := fun args => do
  let #[src] := args | throw "L2: 需要目标类型"
  let a ← asType m src
  let n ← if isField then do pure (← ofExcept (fields m a)).1.fields.size
          else do pure (← ofExcept (methods m a)).size
  return .record #[src,.scalar n]

private def member (m : Module) (isField : Bool) : Call := fun args => do
  let #[.record #[src,_],i] := args | throw "L2: 需要反射视图和下标"
  let a ← asType m src
  let j ← index i
  if isField then
    let (d,env) ← ofExcept (fields m a)
    let some (k,t) := d.fields[j]? | throw s!"REFLECT: {a} 字段下标 {j} 越界"
    let ty ← ofExcept (reflectType m env k t)
    return .record #[← intern #[k],← typeKey ty]
  let some (k,owner,sig) := (← ofExcept (methods m a))[j]? | throw s!"REFLECT: {a} 方法下标 {j} 越界"
  let .arrow ps r := sig | throw "REFLECT: 方法缺少签名"
  let unary := ps == [a] && !(r matches .arrow ..)
  return .record #[← intern #[k],← intern #[owner],← typeKey sig,← typeKey r,.scalar (if unary then 1 else 0)]

private def query (m : Module) : Call := fun args => do
  let #[t,i] := args | throw "L2: 需要类型与接口"
  let ok := Interfaces.satisfies m (← spelling i) (← asType m t)
  return .scalar (if ok then 1 else 0)

private def same : Call := fun args => do
  let #[a,b] := args | throw "L2: 需要两个名称"
  let eq := (← unbox a).map Token.text == (← unbox b).map Token.text
  return .scalar (if eq then 1 else 0)

def calls (m : Module) : List (String × Call) :=
  [("fields_of",view m true), ("methods_of",view m false),
   ("field_at",member m true), ("method_at",member m false),
   ("implements",query m), ("same_interface",same), ("interface_named",same), ("same_name",same), ("name_is",same), ("syntax_is",same), ("same_type",same),
   ("reflect_error",fun _ => throw "REFLECT: 生成器拒绝该声明")]

-- 模板槽由词法扫描确定。插入的数据只能来自本次展开，不接受源码字符串。
def render (body : Tokens) : Call := fun args => do
  let mut out := #[]
  let mut i := 0
  let mut hole := false
  let max := (← get).remaining
  for t in body do
    if hole then
      let some v := args[i]? | throw "L2: 缺少 quote 插入值"
      let ts ← piece v
      if out.size + ts.size > max then throw "LIMIT: L2 生成的词元超出预算"
      out := out ++ ts
      i := i+1
      hole := false
    else if t.text == "#" then hole := true
    else out := out.push t
  intern out

end Accord.Stage.Reflect
