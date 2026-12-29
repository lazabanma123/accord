import Accord.Frontend.Reflect

/-! 直线函数体的只读视图。每个表达式按先实参后调用的顺序展开，
    宏可以用返回的临时名字拼接新代码，无需自行解析词元。 -/
namespace Accord.Stage.Reflect
open Syntax
open Run (Value)

-- 视图使用独立的空片段作键。即使插值也不会把宿主行号解释成已有源码。
private def rows (kind : String) (items : Array Value) : Host Value := do
  let s ← get
  if s.remaining ≤ items.size then throw "LIMIT: L2 反射视图超出预算"
  let key := s.pieces.size
  set {s with pieces := s.pieces.push #[], remaining := s.remaining - items.size - 1,
              views := s.views.insert key (kind,items)}
  return .record #[.scalar key,.scalar items.size]

private def rowAt (kind : String) : Call := fun args => do
  let #[.record #[key,_],i] := args | throw "REFLECT: 需要视图和下标"
  let some (actual,items) := (← get).views[← index key]? | throw "REFLECT: 无效视图"
  unless actual == kind do throw "REFLECT: 视图类型不符"
  let j ← index i
  let some row := items[j]? | throw s!"REFLECT: {kind} 下标 {j} 越界"
  return row

def partsOf (m : Module) (ts : Tokens) : Check Parse.FunctionParts := do
  let some t := ts[0]? | throw "REFLECT: 缺少函数"
  let parser := do Parse.functionParts (← Parse.accept "pub")
  let (info,s) ← parser.run {ts := ts.push {t with text := "<eof>"}, handles := m.handles}
  unless s.pos == ts.size do throw (t.error "REFLECT: 需要单个函数")
  return info

-- 不把参数组拆成柯里化形参，也不丢弃 ref 或 mut。
private def parameters (m : Module) : Call := fun args => do
  let #[raw] := args | throw "REFLECT: 需要函数声明"
  let ts ← unbox raw
  let f ← ofExcept (partsOf m ts)
  let mut out := #[]
  let mut cursor := f.paramsAt
  for (x,_) in f.decl.params do
    unless word ts cursor == x.text && f.decl.intents.lookup x.text == some .byValue do
      throw (x.error "REFLECT: 参数视图只支持未分组的按值形参")
    let (_,s) ← ofExcept (Parse.ty.run {ts, pos := cursor + 2, handles := m.handles})
    out := out.push (.record #[← intern #[x], ← intern (ts.extract (cursor+2) s.pos)])
    cursor := s.pos + 1
  rows "parameter" out

private def bit (v : Bool) : Value := .scalar (if v then 1 else 0)

-- 每个操作给出独立的目标名、原操作和已经算好的实参名。数字保留负号。
private partial def steps (site : Token) (e : Expr) (acc : Array Value) : Host (Array Value × Token) := do
  let mut out := acc
  let mut args := #[]
  let (t,op,lit,call) ← match e with
    | .num t n =>
      let digits := {t with text := toString n.natAbs}
      let ts := if n < 0 then #[{t with text := "-"},digits] else #[digits]
      pure (t,ts,true,false)
    | .var x => pure (x,#[x],false,false)
    | .call k xs => do
      unless Parse.isName k.text && !k.text.contains "." do
        throw (k.error "REFLECT: 表达式视图需要普通直接调用")
      for x in xs do
        let (more,arg) ← steps site x out
        out := more
        -- 模板写 #op(#args)，实参片段只提供名字和分隔逗号。零参时插入空片段。
        if !args.isEmpty then args := args.push {k with text := ","}
        args := args.push arg
      pure (k,#[k],false,true)
    | _ => throw (site.error "REFLECT: 表达式视图只支持整数、变量和直接调用")
  -- 每次模块展开都扣一次配额，同一管线中的两次遍历不会复用临时名。
  let s ← get
  let dst := {t with text := s!"__#expr{s.expansion}_{s.pieces.size}"}
  let row := Value.record #[← intern #[dst], ← intern op, ← intern args, bit lit, bit call]
  return (out.push row,dst)

private def statements (m : Module) : Call := fun args => do
  let #[raw] := args | throw "REFLECT: 需要函数体"
  let ts ← unbox raw
  let some t := ts[0]? | throw "REFLECT: 缺少函数体"
  let (body,s) ← ofExcept (Parse.block.run {ts := ts.push {t with text := "<eof>"}, handles := m.handles})
  unless s.pos == ts.size do throw (t.error "REFLECT: 需要单个函数体")
  let mut out := #[]
  for stmt in body do
    let (site,name,e,ret) ← match stmt with
      | .bind x none e => pure (x,#[x],e,false)
      | .ret p e => pure (p,#[],e,true)
      | _ => throw (t.error "REFLECT: 语句视图只支持无标注 let 和返回")
    let (ops,last) ← steps site e #[]
    out := out.push (.record #[← intern name, ← intern #[last], ← rows "expression" ops, bit ret])
  rows "statement" out

def bodyCalls (m : Module) : List (String × Call) :=
  [("parameters_of",parameters m), ("parameter_at",rowAt "parameter"),
   ("statements_of",statements m), ("statement_at",rowAt "statement"),
   ("expression_at",rowAt "expression")]

end Accord.Stage.Reflect
