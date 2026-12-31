import Accord.IR.Predicates

/-! 沿执行计划检查调用与正常出口。每次未知写入都分配新符号。
    过程间只代入契约，递归调用不展开函数体。 -/
namespace Accord.LIR

private structure State where
  facts : Facts := {}
  next : Nat := 1
  vars : Std.HashMap Nat Value := {}
  stack : List Value := []
  result : Option Value := none
  deriving Inhabited

private def State.fresh (s : State) : Value × State :=
  (.num ⟨s.next,0⟩,{s with next := s.next + 1})

private def State.unknown (s : State) (drop : Nat := 0) : State :=
  let (x,r) := s.fresh
  {r with stack := x :: s.stack.drop drop}

private def State.pop (s : State) : Check (Value × State) := do
  let x :: xs := s.stack | throw "LIR: 缺少操作数"
  return (x,{s with stack := xs})

private def State.get (s : State) (i : Nat) : Check Value := do
  let some v := s.vars[i]? | throw s!"LIR: 缺少绑定 #{i}"
  return v

private def verify (facts : Facts) (t : Token) (label : String) (q : Test) : Check Unit := do
  if facts.entails q then return
  let reason := if facts.entails q.neg then "已证违反" else "无法证明"
  throw (t.error s!"LIR: {label} {reason} {q.render}")

private def binary (op : Binary) (a b : Value) : Option Value := do
  if op.comparison then return .test (← compare? op a b)
  let .num x := a | none
  let .num y := b | none
  -- 仅描述受检运算成功后的值。运行时的溢出检查仍然保留。
  if op == .add && x.base == 0 then return .num (y.shift x.offset)
  if op == .add && y.base == 0 then return .num (x.shift y.offset)
  if op == .sub && y.base == 0 then return .num (x.shift (-y.offset))
  none

private def call (specs : Specs) (start : State) (t : Token) (args : List (Passing × Nat))
    (target : Option Nat) (fields : Option (List (Nat × Ty))) : Check State := do
  let count := args.countP (·.1 == .value)
  let mut values := (start.stack.take count).reverse
  let mut s := {start with stack := start.stack.drop count}
  let mut before := #[]
  let mut after := #[]
  for (mode,id) in args do
    let a ← match mode with
      | .value => do
        let x :: xs := values | throw (t.error "LIR: 调用缺少实参")
        values := xs
        pure x
      | .update => start.get id
      | _ => pure (Value.num (.lit 0)) -- 资源位置不可出现在谓词里
    before := before.push a
    if mode == .update then
      let (v,r) := s.fresh
      s := {r with vars := r.vars.insert id v}
      after := after.push v
    else after := after.push a
  if let some p := specs.preds.lookup t.text then
    let q ← p.instantiate before.toList
    return {s with stack := .test q :: s.stack}
  let rule := (specs.rules.lookup t.text).getD {}
  for (kw,p) in rule.pre do
    verify s.facts t s!"{t.text} {kw.text}" (← p.instantiate before.toList)
  let (out,r) := s.fresh
  s := r
  for (_,p) in rule.post do
    let q ← p.instantiate (after.toList ++ [out] ++ before.toList)
    s := {s with facts := s.facts.add q}
  for (id,ty) in fields.getD [] do
    if !ty.resource then
      let (v,r) := s.fresh
      s := {r with vars := r.vars.insert id v}
  if target.isSome || fields.isSome then return s
  return {s with stack := out :: s.stack}

private def block (specs : Specs) (start : State) (ops : List Op) : Check State := do
  let mut s := start
  for op in ops do
    match op with
    | .push n => s := {s with stack := .num (.lit n) :: s.stack}
    | .get i => s := {s with stack := (← s.get i) :: s.stack}
    | .set i =>
      let (x,r) ← s.pop
      s := {r with vars := r.vars.insert i x}
    | .text (.literal _) => s := s.unknown
    | .text .length => s := s.unknown 1
    | .text .byteAt => s := s.unknown 2
    | .floating _ (.binary _) => s := s.unknown 2
    | .floating .. => s := s.unknown 1
    | .binary _ op _ =>
      let (b,r) ← s.pop
      let (a,r) ← r.pop
      if let some v := binary op a b then s := {r with stack := v :: r.stack}
      else s := r.unknown
    | .ret =>
      let (x,r) ← s.pop
      s := {r with result := some x}
    | .invoke t args target fields _ => s ← call specs s t args target fields
    | .drop | .mem (.create ..) _ | .mem (.write ..) _ | .fresh .. | .acquire .. =>
      s := (← s.pop).2
    | .mem (.read _) _ | .available | .worker .. => s := s.unknown
    | .function _ n => s := s.unknown n
    | .elements (.get _ id _) _ | .elements (.take _ id _ _) _ =>
      let (v,r) := s.fresh
      s := {r with vars := r.vars.insert id v}
    | .elements .. | .seal .. => pure ()
    | .openCell _ fields _ =>
      for (id,ty) in fields do
        if !ty.resource then
          let (v,r) := s.fresh
          s := {r with vars := r.vars.insert id v}
    | .storage .reserve => s := ((s.unknown 2).unknown).unknown
    | .storage (.arrayRepeat ..) | .storage (.inspect ..) => s := s.unknown 1
    | .storage .arraySet => s := s.unknown 3
    | .storage (.child ..) => pure ()
    | .storage .size | .storage .alignment | .storage (.packValue _) | .storage (.unpackValue _) => s := s.unknown 1
    | .storage .. => s := s.unknown 2
    | .convert _ | .field _ => s := s.unknown 1
    | .pack n => s := s.unknown n
    | .apply _ n => s := s.unknown (n+1)
    | .mem (.move ..) _ | .mem (.free _) _ | .port _ | .host .. | .launch .. |
      .inactive _ | .gather _ | .duplicate .. | .vacant .. => pure ()
  return s

-- 合流只继承两臂都没有改变的入口值。回边和 break 出口保守忘掉所有局部值。
private def forget (base : State) (keep : Nat → Value → Bool) : State := Id.run do
  let mut s := base
  for (id,x) in base.vars do
    if !(keep id x) then
      let (v,r) := s.fresh
      s := {r with vars := r.vars.insert id v}
  return s

private structure Context where
  specs : Specs
  name : String
  post : List (Token × Test)
  inputs : List Value

private def walk (ctx : Context) (s : State) : Code → Check (Option State)
  | .block ops => some <$> block ctx.specs s ops
  | .seq a b => do
    let some r ← walk ctx s a | return none
    walk ctx r b
  | .exit .returned => do
    let some out := s.result | throw "LIR: 出口缺少结果"
    let current ← (List.range ctx.inputs.length).mapM fun i => s.get (i+1)
    for (kw,p) in ctx.post do
      verify s.facts kw s!"{ctx.name} {kw.text}" (← p.instantiate (current ++ [out] ++ ctx.inputs))
    return none
  | .exit _ => pure none
  | .branch a b => do
    let (v,r) ← s.pop
    let test := v.condition
    let left ← walk ctx {r with facts := r.facts.add test} a
    let right ← walk ctx {r with facts := r.facts.add test.neg} b
    match left,right with
    | some x,some y =>
      unless x.stack.isEmpty && y.stack.isEmpty do throw "LIR: 分支出口栈未清空"
      return some (forget {r with stack := []} fun i t =>
        x.vars[i]? == some t && y.vars[i]? == some t)
    | _,_ => return left <|> right
  | .loop test body => do
    let head := forget s (fun _ _ => false)
    let (cond,r) ← (← block ctx.specs head test).pop
    discard (walk ctx {r with facts := r.facts.add cond.condition} body)
    return some head

def check (specs : Specs) (ps : Array Procedure) : Check Unit := do
  if specs.rules.isEmpty then return
  for p in ps do
    let rule := specs.rules.lookup p.name
    if rule.isNone && p.code.allOps (fun
        | .invoke t .. => (specs.rules.lookup t.text).isNone
        | _ => true) then continue
    let contract := rule.getD {}
    let inputs := (List.range p.arity).map fun i => Value.num ⟨i+1,0⟩
    let mut s : State := {next := p.arity + 1}
    for v in inputs, i in [:p.arity] do s := {s with vars := s.vars.insert (i+1) v}
    for (kw,q) in contract.pre do
      if p.name == "main" then verify s.facts kw s!"main {kw.text}" q
      s := {s with facts := s.facts.add q}
    discard (walk ⟨specs,p.name,contract.post,inputs⟩ s p.code)

end Accord.LIR
