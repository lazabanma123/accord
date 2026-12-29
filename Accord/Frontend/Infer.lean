import Accord.Frontend.Generic
import Accord.IR.Data

/-! 一个调用内先收集确定的类型来源，再处理需要选择条件分支的输入。
    只求结构匹配，不尝试对任意类型计算求逆。 -/
namespace Accord.Stage
open TypeFlow (Candidate)

private structure Pending where
  rows : List Candidate
  got : Ty
  literal : Bool

private def missing (f : Func) (env : Types) :=
  f.inferred.filter fun x => (env.lookup x.text).isNone

private def expandInput (ctx : Context) (p : Token) (vars : List String) (a : Ty) :
    Gen (List Candidate) := do
  let (rows,left) ← ofExcept (TypeFlow.candidates ctx.m p vars a (← get).steps)
  modify fun s => {s with steps := left}
  return rows

-- 给选项逐个试填独立的表。尚未决出的条件要保留，不能靠遍历顺序解决歧义。
private def narrow (ctx : Context) (p : Token) (f : Func) (env : Types)
    (item : Pending) : Gen (Option Types) := do
  let mut choices : List Types := []
  let mut waiting := false
  for row in item.rows do
    let .ok trial := Data.matchInput p f.inferred row.ty item.got env | continue
    let ty := TypeFlow.subst trial row.ty
    if ty != item.got && !(item.literal && ty.intKind?.isSome) then continue
    -- 只用已经有具体实参的接口限制淘汰候选。值契约留给实例的 LIR。
    if f.constraints.any (fun (d,x) =>
        (trial.lookup x.text).any fun a => !Interfaces.satisfies ctx.m d.text a) then continue
    let (ok,left) ← ofExcept (TypeFlow.decide ctx.m p trial ((missing f trial).map Token.text)
      row.guards (← get).steps)
    modify fun s => {s with steps := left}
    if ok.isNone then waiting := true
    if ok == some true then choices := trial :: choices
  if waiting || choices.length > 1 then return none
  let [one] := choices | throw (p.error "TYPE: 没有符合条件的类型分支")
  return some one

private def inferFrom (p : Token) (f : Func) (pat got : Ty) (env : Types) : Check Types := do
  if let .named n := pat then
    if (env.lookup n).isSome then return env
  return ← Data.matchInput p f.inferred pat got env

-- 只有能独立确定类型的表达式才提供证据。None 一类变体由最终签名反向提供上下文。
private def contextual (m : Module) (e : Expr) (got : Ty) : Bool :=
  match e with
  | .var x => got == .named x.text && m.enums.any (fun d => d.nullary.contains x.text)
  | .field x _ => m.enums.any (·.name.text == x.text)
  | .call k _ => m.enums.any fun d =>
    (got == .named d.name.text && !d.parameters.isEmpty && d.variants.any (·.1.text == k.text)) ||
    (got == .named k.text && k.text.startsWith (d.name.text ++ "."))
  | _ => false

private partial def computed (m : Module) : Ty → Bool
  | .applied n args => (TypeFlow.function? m n).isSome || args.any (computed m)
  | _ => false

def inferInputs (ctx : Context) (p : Token) (f : Func) (args : Array (Expr × Ty))
    (explicit : Types) (expected : Option Ty) : Gen Types := do
  if f.inferred.isEmpty then return explicit
  let vars := f.inferred.map Token.text
  let mut env := explicit
  let mut bare := #[]
  let mut literals := #[]
  let mut later : Array (Ty × Ty × Bool) := #[]
  for (_,a) in f.params, (e,got) in args do
    unless a.inputNames.any vars.contains do continue
    if contextual ctx.m e got then continue
    let pat := TypeFlow.subst explicit a
    if computed ctx.m pat then later := later.push (pat,got,e matches .num ..)
    else if pat matches .applied .. then env ← ofExcept (inferFrom p f pat got env)
    else if e matches .num .. then literals := literals.push (pat,got)
    else bare := bare.push (pat,got)
  for (pat,got) in bare do env ← ofExcept (inferFrom p f pat got env)
  if let some ty := expected then
    if !(missing f env).isEmpty && f.result.inputNames.any vars.contains then
      let pat := TypeFlow.subst explicit f.result
      if computed ctx.m pat then later := later.push (pat,ty,false)
      else env ← ofExcept (inferFrom p f pat ty env)
  for (pat,got) in literals do env ← ofExcept (inferFrom p f pat got env)
  -- 先看完所有直接来源。已知参数可以直接求值，不展开其未选择的分支。
  let mut pending := #[]
  for (pat,got,literal) in later do
    let unknown := (missing f env).map Token.text
    unless pat.inputNames.any unknown.contains do continue
    let rows ← expandInput ctx p unknown (TypeFlow.subst env pat)
    if let [⟨ty,[]⟩] := rows then env ← ofExcept (inferFrom p f ty got env)
    else pending := pending.push (Pending.mk rows got literal)
  -- 每次重试必须至少补出一个形参。无进展就报告歧义或信息不足。
  while !pending.isEmpty do
    let before := env.length
    let mut next := #[]
    for item in pending do
      if let some solved ← narrow ctx p f env item then env := solved
      else next := next.push item
    if !next.isEmpty && env.length == before then
      throw (p.error "AMBIGUOUS: 类型分支不唯一或条件未定，请补充类型信息")
    pending := next
  if let x :: _ := missing f env then
    throw (p.error s!"TYPE: 无法从入参确定 {x.text}，请标注目标类型或显式提供类型")
  -- 发现顺序不参与缓存身份。
  return ((f.inferred.map fun x => (x.text,(env.lookup x.text).get!)).reverse ++ explicit)

end Accord.Stage
