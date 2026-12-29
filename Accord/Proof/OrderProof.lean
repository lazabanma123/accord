import Std

/-! 差分约束的证书。边 a → b 权重 k 表示 ρ a + k ≤ ρ b。
    搜索可以失败。可信结论只依赖逐边回放，不依赖搜索的实现。 -/
namespace Accord.LIR

structure Edge where
  src : Nat
  dst : Nat
  weight : Int
  deriving DecidableEq, Repr, Inhabited

def Edge.holds (ρ : Nat → Int) (e : Edge) := ρ e.src + e.weight ≤ ρ e.dst

def replay (facts : List Edge) (goal : Edge) : List Edge → Bool
  | [] => decide (goal.src = goal.dst ∧ goal.weight ≤ 0)
  | e :: es =>
    decide (e ∈ facts ∧ e.src = goal.src) &&
      replay facts ⟨e.dst,goal.dst,goal.weight - e.weight⟩ es

theorem replay_sound (facts : List Edge) (goal : Edge) (path : List Edge)
    (ok : replay facts goal path = true) (ρ : Nat → Int)
    (valid : ∀ e ∈ facts, Edge.holds ρ e) : Edge.holds ρ goal := by
  induction path generalizing goal with
  | nil =>
    simp only [replay, decide_eq_true_eq] at ok
    unfold Edge.holds
    rw [ok.1]
    omega
  | cons e rest ih =>
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := valid e ok.1.1
    have tail := ih _ ok.2
    simp only [Edge.holds, ok.1.2] at h tail ⊢
    omega

private structure Route where
  weight : Int
  back : List Edge

-- 每次只从上一轮延伸一条边。简单路径的长度不超过边数。
def search (facts : List Edge) (goal : Edge) : Option (List Edge) := Id.run do
  let mut routes : Std.HashMap Nat Route := ({} : Std.HashMap Nat Route).insert goal.src ⟨0,[]⟩
  for _ in [:facts.length + 1] do
    if let some r := routes[goal.dst]? then
      if r.weight ≥ goal.weight then return some r.back.reverse
    let prev := routes
    let mut changed := false
    for e in facts do
      let some r := prev[e.src]? | continue
      let w := r.weight + e.weight
      if routes[e.dst]?.any (·.weight ≥ w) then continue
      routes := routes.insert e.dst ⟨w,e :: r.back⟩
      changed := true
    if !changed then break
  return none

def prove (facts : List Edge) (goal : Edge) : Bool :=
  (search facts goal).any (replay facts goal)

theorem prove_sound (facts : List Edge) (goal : Edge) (ok : prove facts goal = true)
    (ρ : Nat → Int) (valid : ∀ e ∈ facts, Edge.holds ρ e) : Edge.holds ρ goal := by
  unfold prove at ok
  cases h : search facts goal with
  | none => simp [h] at ok
  | some path =>
    apply replay_sound facts goal path _ ρ valid
    simpa [h] using ok

end Accord.LIR
