import Accord.IR.Plan
import Accord.Proof.OrderProof

/-! 逻辑投影只接收类型检查后的比较。符号 0 为常数原点。
    函数摘要中的位置依次为出口形参、out、入口形参。 -/
namespace Accord.LIR

structure Term where
  base : Nat
  offset : Int := 0
  deriving DecidableEq, Inhabited, Repr

def Term.lit (n : Int) : Term := ⟨0,n⟩
def Term.shift (x : Term) (d : Int) : Term := {x with offset := x.offset + d}

def Term.render (x : Term) : String :=
  if x.base == 0 then toString x.offset
  else if x.offset == 0 then s!"#{x.base}"
  else s!"(#{x.base} + {x.offset})"

inductive Rel where
  | le | lt | eq | ne
  deriving BEq, Inhabited, Repr

structure Test where
  a : Term
  op : Rel
  b : Term
  deriving BEq, Inhabited, Repr

def Test.render (p : Test) : String :=
  let symbol := match p.op with
    | .le => "<=" | .lt => "<" | .eq => "==" | .ne => "!="
  s!"{p.a.render} {symbol} {p.b.render}"

def Test.neg (p : Test) : Test :=
  match p.op with
  | .le => ⟨p.b,.lt,p.a⟩
  | .lt => ⟨p.b,.le,p.a⟩
  | .eq => {p with op := .ne}
  | .ne => {p with op := .eq}

def edge (a b : Term) (strict := false) : Edge :=
  ⟨a.base,b.base,a.offset - b.offset + if strict then 1 else 0⟩

-- 不等是析取，不能任选一个方向。保留原命题供相同目标使用。
structure Facts where
  edges : List Edge := []
  distinct : List (Term × Term) := []

def Facts.add (s : Facts) (p : Test) : Facts :=
  match p.op with
  | .le | .lt => {s with edges := edge p.a p.b (p.op == .lt) :: s.edges}
  | .eq => {s with edges := edge p.a p.b :: edge p.b p.a :: s.edges}
  | .ne => {s with distinct := (p.a,p.b) :: s.distinct}

def Facts.entails (s : Facts) (p : Test) : Bool :=
  match p.op with
  | .le | .lt => prove s.edges (edge p.a p.b (p.op == .lt))
  | .eq => prove s.edges (edge p.a p.b) && prove s.edges (edge p.b p.a)
  | .ne => s.distinct.contains (p.a,p.b) || s.distinct.contains (p.b,p.a) ||
      prove s.edges (edge p.a p.b true) || prove s.edges (edge p.b p.a true)

-- 差分边的 0 号点是相对原点，整体平移不改变任意比较。
def Term.eval (ρ : Nat → Int) (x : Term) := ρ x.base - ρ 0 + x.offset

def Test.holds (ρ : Nat → Int) (p : Test) : Prop :=
  match p.op with
  | .le => p.a.eval ρ ≤ p.b.eval ρ
  | .lt => p.a.eval ρ < p.b.eval ρ
  | .eq => p.a.eval ρ = p.b.eval ρ
  | .ne => p.a.eval ρ ≠ p.b.eval ρ

def Facts.valid (ρ : Nat → Int) (s : Facts) :=
  (∀ e ∈ s.edges, e.holds ρ) ∧ (∀ pair ∈ s.distinct, pair.1.eval ρ ≠ pair.2.eval ρ)

theorem Test.neg_holds (ρ : Nat → Int) (p : Test) :
    p.neg.holds ρ ↔ ¬ p.holds ρ := by
  cases p with
  | mk a op b => cases op <;> simp [neg, holds]

theorem Facts.add_valid (ρ : Nat → Int) (s : Facts) (p : Test)
    (h : s.valid ρ) (hp : p.holds ρ) : (s.add p).valid ρ := by
  obtain ⟨hs,hd⟩ := h
  cases p with
  | mk a op b =>
    cases op <;> simp only [add, valid, Test.holds, List.forall_mem_cons] at hp ⊢
    · refine ⟨⟨?_,hs⟩,hd⟩
      change ρ a.base + (a.offset - b.offset + 0) ≤ ρ b.base
      unfold Term.eval at hp
      omega
    · refine ⟨⟨?_,hs⟩,hd⟩
      change ρ a.base + (a.offset - b.offset + 1) ≤ ρ b.base
      unfold Term.eval at hp
      omega
    · refine ⟨⟨?_,?_,hs⟩,hd⟩ <;> simp [Edge.holds, edge, Term.eval] at hp ⊢ <;> omega
    · exact ⟨hs,hp,hd⟩

theorem Facts.entails_sound (s : Facts) (p : Test) (ok : s.entails p = true)
    (ρ : Nat → Int) (h : s.valid ρ) : p.holds ρ := by
  have le (a b : Term) (v : prove s.edges (edge a b) = true) : a.eval ρ ≤ b.eval ρ := by
    have r := prove_sound _ _ v ρ h.1
    simp [edge, Edge.holds, Term.eval] at r ⊢
    omega
  have lt (a b : Term) (v : prove s.edges (edge a b true) = true) : a.eval ρ < b.eval ρ := by
    have r := prove_sound _ _ v ρ h.1
    simp [edge, Edge.holds, Term.eval] at r ⊢
    omega
  cases p with
  | mk a op b =>
    cases op <;> simp [entails, Test.holds] at ok ⊢
    · exact le a b ok
    · exact lt a b ok
    · exact Int.le_antisymm (le a b ok.1) (le b a ok.2)
    · rcases ok with ((hab | hba) | hab) | hba
      · exact h.2 (a,b) hab
      · exact Ne.symm (h.2 (b,a) hba)
      · exact Int.ne_of_lt (lt a b hab)
      · exact Ne.symm <| Int.ne_of_lt (lt b a hba)

inductive Value where
  | num (x : Term)
  | test (p : Test)
  deriving BEq, Inhabited

def Value.condition : Value → Test
  | .num x => ⟨x,.eq,.lit 1⟩
  | .test p => p

def compare? (op : Binary) (a b : Value) : Option Test := do
  match a,b with
  | .num x,.num y =>
    match op with
    | .lt => return ⟨x,.lt,y⟩
    | .le => return ⟨x,.le,y⟩
    | .gt => return ⟨y,.lt,x⟩
    | .ge => return ⟨y,.le,x⟩
    | .eq => return ⟨x,.eq,y⟩
    | .ne => return ⟨x,.ne,y⟩
    | _ => none
  | .test p,.num k | .num k,.test p =>
    guard (k.base == 0 && (op == .eq || op == .ne))
    return if (k.offset == 1) == (op == .eq) then p else p.neg
  | .test _,.test _ => none

def Test.instantiate (p : Test) (xs : List Value) : Check Test := do
  let getVal := fun (x : Term) => do
    if x.base == 0 then return Value.num x
    let some v := xs[x.base-1]? | throw "LIR: 缺少实参"
    if x.offset != 0 then throw "LIR: 契约模板不能含算术"
    return v
  let op := match p.op with
    | .le => Binary.le | .lt => .lt | .eq => .eq | .ne => .ne
  let some q := compare? op (← getVal p.a) (← getVal p.b)
    | throw "LIR: 暂不支持两个复合布尔表达式的比较"
  return q

abbrev Predicates := List (String × Test)

-- 白名单同时排除递归、外部效果、可失败算术和资源访问。
private def predicate (site : Token) (allowed : Predicates) (ops : List Op) : Check Test := do
  let mut stack : List Value := []
  for op in ops do
    match op with
    | .push n => stack := .num (.lit n) :: stack
    | .get i => stack := .num ⟨i,0⟩ :: stack
    | .binary t cmp _ =>
      let b :: a :: rest := stack | throw "LIR: 比较缺少值"
      let some test := compare? cmp a b | throw (t.error "LIR: 谓词只支持标量比较")
      stack := .test test :: rest
    | .invoke t args none none _ =>
      let some p := allowed.lookup t.text | throw (t.error "LIR: 需要已验证的 total fn")
      unless args.all (·.1 == .value) do throw (t.error "LIR: 谓词只接收值")
      let q ← p.instantiate (stack.take args.length).reverse
      stack := .test q :: stack.drop args.length
    | _ => throw (site.error "LIR: 谓词包含不支持的操作")
  let [v] := stack | throw (site.error "LIR: 谓词需要单个 Bool 结果")
  return v.condition

structure Spec where
  pre : List (Token × Test) := []
  post : List (Token × Test) := []
  deriving Inhabited

structure Specs where
  preds : Predicates := []
  rules : List (String × Spec) := []

def Specs.api (specs : Specs) (name : String) : List String := Id.run do
  if let some p := specs.preds.lookup name then return ["total " ++ p.render]
  let some s := specs.rules.lookup name | return []
  return (s.pre.map fun (_,p) => "requires " ++ p.render) ++
    (s.post.map fun (_,p) => "ensures " ++ p.render)

private def totalPredicate (f : Func) (p : Procedure) : Check Test := do
  unless f.result == .bool && f.params.all (fun (_,a) => a.intKind?.isSome || a == .bool) &&
      f.clauses.isEmpty && p.modes.all (· == .value) do
    throw (f.name.error "LIR: total fn 需要无前提的标量到 Bool 谓词")
  let .seq (.block ops) _ := p.code | throw (f.name.error "LIR: total fn 需要单个返回表达式")
  let [.ret ..] := f.body.toList | throw (f.name.error "LIR: total fn 需要单个返回表达式")
  let .ret :: rev := ops.reverse | throw (f.name.error "LIR: total fn 缺少返回值")
  predicate f.name [] rev.reverse

abbrev Elaborate := Func → Clause → Bool → Check (List Op)

def collect (fs : Module) (ps : Array Procedure) (lower : Elaborate) : Check Specs := do
  let mut specs : Specs := {}
  for f in fs.funcs, p in ps do
    if f.total then
      let pred ← totalPredicate f p
      specs := {specs with preds := (p.name,pred) :: specs.preds}
  for f in fs.funcs do
    if f.clauses.isEmpty then continue
    if f.params.any (·.1.text == "out") || !f.widths.isEmpty || f.outputs.isSome then
      throw (f.name.error "LIR: out 为保留结果名，暂不展开复合端口")
    let mut s : Spec := {}
    for c in f.clauses do
      let k := c.keyword
      let q ← predicate k specs.preds (← lower f c c.post)
      if c.post then s := {s with post := (k,q) :: s.post}
      else s := {s with pre := (k,q) :: s.pre}
    let ordered : Spec := ⟨s.pre.reverse,s.post.reverse⟩
    specs := {specs with rules := (f.name.text,ordered) :: specs.rules}
  return specs

end Accord.LIR
