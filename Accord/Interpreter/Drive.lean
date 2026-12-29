import Accord.Proof.ExecutionPath

/-! 解释器和证明共用控制流驱动。计算状态与单条操作由调用方提供。
    实际执行只返回状态和出口，指令路径及中间状态只在命题中出现。 -/
namespace Accord.Drive

variable {σ : Type} (tick : σ → Check σ) (popCond : σ → Check (Bool × σ))
  (step : σ → Op → Check σ)

def runOps (ops : List Op) (s : σ) : Check σ :=
  ops.foldlM (fun f op => do step (← tick f) op) s

-- 每次测试都进入一个独立的块。循环节点本身只在第一次进入时扣费。
def testCond (ops : List Op) (s : σ) : Check (Bool × σ) := do
  let f ← tick s
  let out ← runOps tick step ops f
  popCond out

-- s 已经过了当前节点的 tick。fuel 只限制递归深度，真实的总预算随状态传递。
-- 向下进入子树至少经过一次 tick，回边上的下一次测试也至少经过一次 tick。
def go : Nat → Code → σ → Check (σ × Option Exit)
  | 0, _, _ => .error "LIMIT: 超出解释步数"
  | n+1, p, s =>
    match p with
    | .block ops => do
      let t ← runOps tick step ops s
      return (t,none)
    | .exit e => .ok (s,some e)
    | .seq a b => do
      let x ← tick s
      let (m,d) ← go n a x
      match d with
      | none => go n b (← tick m)
      | some e => return (m,some e)
    | .branch a b => do
      let (choose,x) ← popCond s
      go n (if choose then a else b) (← tick x)
    | .loop test body => do
      let (again,x) ← testCond tick popCond step test s
      if again then
        let y ← tick x
        let (m,d) ← go n body y
        match d with
        | some .returned => return (m,some .returned)
        | some .stop => return (m,none)
        | none | some .again => go n (.loop test body) m
      else return (x,none)

def run (fuel : Nat) (p : Code) (s : σ) : Check (σ × Option Exit) := do
  go tick popCond step fuel p (← tick s)

/-- 从进入节点的 tick 之后开始观察。每次选择和跳转都以实际状态转移为依据。 -/
inductive Visit : Code → σ → σ → List Op → Option Exit → Prop where
  | block : runOps tick step ops s = .ok t → Visit (.block ops) s t ops none
  | exit : Visit (.exit d) s s [] (some d)
  | next : tick s = .ok x → Visit a x m xs none → tick m = .ok y → Visit b y t ys d →
      Visit (.seq a b) s t (xs ++ ys) d
  | skip : tick s = .ok x → Visit a x t xs (some d) → Visit (.seq a b) s t xs (some d)
  | left : popCond s = .ok (true,x) → tick x = .ok y → Visit a y t xs d →
      Visit (.branch a b) s t xs d
  | right : popCond s = .ok (false,x) → tick x = .ok y → Visit b y t xs d →
      Visit (.branch a b) s t xs d
  | done : testCond tick popCond step test s = .ok (false,t) → Visit (.loop test body) s t test none
  | stop : testCond tick popCond step test s = .ok (true,x) → tick x = .ok y →
      Visit body y t xs (some .stop) → Visit (.loop test body) s t (test ++ xs) none
  | ret : testCond tick popCond step test s = .ok (true,x) → tick x = .ok y →
      Visit body y t xs (some .returned) → Visit (.loop test body) s t (test ++ xs) (some .returned)
  | again : testCond tick popCond step test s = .ok (true,x) → tick x = .ok y →
      Visit body y m xs d → (d = none ∨ d = some .again) → Visit (.loop test body) m t ys out →
      Visit (.loop test body) s t ((test ++ xs) ++ ys) out

def Trace (p : Code) (s t : σ) (ops : List Op) (d : Option Exit) : Prop :=
  ∃ x, tick s = .ok x ∧ Visit tick popCond step p x t ops d

variable {tick popCond step}

theorem Visit.path {p s t ops d} (visit : Visit tick popCond step p s t ops d) :
    ExecutionPath p ops d := by
  induction visit with
  | block => exact .block
  | exit => exact .exit
  | next _ _ _ _ first second => exact .next first second
  | skip _ _ ih => exact .skip ih
  | left _ _ _ ih => exact .left ih
  | right _ _ _ ih => exact .right ih
  | done => exact .done
  | stop _ _ _ ih => exact .stop ih
  | ret _ _ _ ih => exact .ret ih
  | again _ _ _ back _ first more => exact .again back first more

private theorem bindOk {α β : Type} {m : Check α} {f : α → Check β} {v}
    (hit : (m >>= f) = .ok v) : ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m with
  | error => contradiction
  | ok x => exact ⟨x,rfl,hit⟩

private theorem go_sound {fuel p s t d}
    (hit : go tick popCond step fuel p s = .ok (t,d)) :
    ∃ ops, Visit tick popCond step p s t ops d := by
  induction fuel generalizing p s t d with
  | zero => rw [go] at hit; contradiction
  | succ n ih =>
    cases p with
    | block ops =>
      rw [go] at hit
      obtain ⟨_,done,eq⟩ := bindOk hit
      cases eq
      exact ⟨_,.block done⟩
    | exit e => rw [go] at hit; cases hit; exact ⟨_,.exit⟩
    | seq a b =>
      rw [go] at hit
      obtain ⟨x,enter,rest⟩ := bindOk hit
      obtain ⟨⟨m,out⟩,one,rest⟩ := bindOk rest
      obtain ⟨_,first⟩ := ih one
      cases out with
      | some e =>
        cases rest
        exact ⟨_,.skip enter first⟩
      | none =>
        obtain ⟨_,resume,two⟩ := bindOk rest
        obtain ⟨_,last⟩ := ih two
        exact ⟨_,.next enter first resume last⟩
    | branch a b =>
      rw [go] at hit
      obtain ⟨⟨cond,x⟩,choose,rest⟩ := bindOk hit
      obtain ⟨_,enter,body⟩ := bindOk rest
      obtain ⟨_,taken⟩ := ih body
      cases cond with
      | true => exact ⟨_,.left choose enter taken⟩
      | false => exact ⟨_,.right choose enter taken⟩
    | loop test body =>
      rw [go] at hit
      obtain ⟨⟨cond,x⟩,choose,rest⟩ := bindOk hit
      cases cond with
      | false => cases rest; exact ⟨_,.done choose⟩
      | true =>
        obtain ⟨_,enter,rest⟩ := bindOk rest
        obtain ⟨⟨m,out⟩,one,rest⟩ := bindOk rest
        obtain ⟨_,first⟩ := ih one
        have back (h : out = none ∨ out = some .again)
            (next : go tick popCond step n (.loop test body) m = .ok (t,d)) :
            ∃ ops, Visit tick popCond step (.loop test body) s t ops d := by
          obtain ⟨_,more⟩ := ih next
          exact ⟨_,.again choose enter first h more⟩
        cases out with
        | none => exact back (.inl rfl) rest
        | some e =>
          cases e with
          | again => exact back (.inr rfl) rest
          | stop => cases rest; exact ⟨_,.stop choose enter first⟩
          | returned => cases rest; exact ⟨_,.ret choose enter first⟩

theorem sound {fuel p s t d} (ok : run tick popCond step fuel p s = .ok (t,d)) :
    ∃ ops, Trace tick popCond step p s t ops d ∧ ExecutionPath p ops d := by
  obtain ⟨x,enter,hit⟩ := bindOk ok
  obtain ⟨ops,visit⟩ := go_sound hit
  exact ⟨ops,⟨x,enter,visit⟩,visit.path⟩

end Accord.Drive
