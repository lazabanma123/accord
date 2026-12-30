import Accord.Proof.InputReady

/-! 在顺序块中逆推空列。Move 成功时目标原来没有占位，
    因此追踪被移动的值，不追踪同一名字的旧内容。 -/
namespace Accord.Activation
open Run Run.Physical Run.Entry Acceptance

variable {a f g : Frame} {xs : List Nat} {op : Op} {i : Nat} {p : Procedure}
    {ops : List Op} {d n : Nat} {code : CheckedProcedures}

private theorem inherited {x y : Nat} {before : List Nat}
    (rule : (!xs.contains y || xs.contains x) = true)
    (need : i ∈ xs) (added : i ∈ inheritFrom before x y) :
    ∃ j ∈ xs, j ∈ before := by
  simp only [inheritFrom] at added
  split at added
  · rename_i hit
    have eq := List.mem_singleton.mp added
    have mem : y ∈ xs := eq ▸ need
    exact ⟨x,by simpa [mem] using rule,List.contains_iff_mem.mp hit⟩
  contradiction

private theorem origin {before : List Nat} (pass : accepts xs op)
    (need : i ∈ xs) (new : i ∈ added before op) :
    ∃ j ∈ xs, j ∈ before := by
  have other (h : ¬(added [] op).any xs.contains = true) (eq : added before op = added [] op) :
      ∃ j ∈ xs, j ∈ before := by
    rw [eq] at new
    exact False.elim (h (List.any_eq_true.mpr ⟨i,new,List.contains_iff_mem.mpr need⟩))
  cases op
  case' mem ins _ => cases ins
  case' elements elem _ => cases elem
  all_goals
    first
    | exact inherited pass need new
    | exact other (fun yes => by simp only [accepts,yes] at pass; contradiction) rfl

theorem trace (walk : Walk code.items d (Access.Verified code n (d+1)) a f ops g)
    (all : ∀ op ∈ ops, accepts xs op) (hole : ∃ i ∈ xs, i ∈ g.vacant) :
    ∃ i ∈ xs, i ∈ f.vacant := by
  induction walk with
  | nil => exact hole
  | clock _ clk _ ih =>
    unfold tick at clk
    split at clk
    · contradiction
    cases clk; exact ih all hole
  | test _ cond _ ih =>
    unfold popCond at cond
    obtain ⟨⟨_,r⟩,read,eq⟩ := bind_ok cond
    cases eq
    rw [popInt_shape read] at ih
    exact ih all hole
  | @one _ stepOp _ _ _ bound route ran _ ih =>
    obtain ⟨i,need,gap⟩ := ih (fun o m => all o (.tail _ m)) hole
    rcases (completed bound route ran).changes.vacant gap with old|new
    · exact ⟨_,need,old⟩
    exact origin (all _ (.head _)) need new

def HasHole (f : Frame) (need : Needs) :=
  ∀ xs, need = some xs → ∃ i ∈ xs, i ∈ f.vacant

variable {need : Needs}

private theorem clean_target {x y label} (ok : step code.items d f (.mem (.move x y) label) = .ok g) :
    y ∉ f.vacant := by
  intro old
  have hit := List.contains_iff_mem.mpr old
  simp only [step,executeOp,Run.memory,hit,↓reduceIte] at ok
  contradiction

private theorem pull (done : Completed code.items d (Access.Verified code n (d+1)) f g op)
    (ok : step code.items d f op = .ok g) (after : HasHole g need) :
    HasHole f (prior op need) := by
  intro ids pass
  cases need with
  | none => contradiction
  | some targets =>
    obtain ⟨i,hit,mem⟩ := after _ rfl
    have change := done.changes.vacant mem
    have ordinary (eq : added f.vacant op = added [] op)
        (prev : (if (added [] op).any targets.contains then none else some targets) = some ids) :
        ∃ j ∈ ids, j ∈ f.vacant := by
      split at prev
      · contradiction
      rename_i absent
      cases prev
      refine ⟨i,hit,change.resolve_right ?_⟩
      intro new
      exact absent (List.any_eq_true.mpr ⟨_,eq ▸ new,List.contains_iff_mem.mpr hit⟩)
    cases op
    case' mem k _ => cases k
    case' elements e _ => cases e
    case move x y =>
      change (if targets.contains y then some (x :: targets.filter (· != y)) else some targets) =
        some ids at pass
      by_cases eq : i = y
      · subst i
        have new := change.resolve_left (clean_target ok)
        simp [added,moved,inheritFrom] at new
        simp [hit] at pass
        exact ⟨x,by simp [←pass],new⟩
      have old := change.resolve_right (by simp [added,moved,inheritFrom,eq])
      split at pass <;> cases pass <;> exact ⟨i,by simp [hit,eq],old⟩
    case duplicate x y _ _ _ =>
      change (if targets.contains y then some (x :: targets) else some targets) = some ids at pass
      rcases change with old|new
      · split at pass <;> cases pass <;> exact ⟨i,by simp [hit],old⟩
      simp only [added,inheritFrom] at new
      split at new
      · rename_i src
        cases List.mem_singleton.mp new
        rw [ite_eq_left (List.contains_iff_mem.mpr hit)] at pass
        cases pass
        exact ⟨x,by simp,List.contains_iff_mem.mp src⟩
      contradiction
    all_goals exact ordinary rfl pass

theorem back_block (walk : Walk code.items d (Access.Verified code n (d+1)) a f ops g)
    (after : HasHole g need) : HasHole f (ops.foldr prior need) := by
  induction walk with
  | nil => exact after
  | clock _ clk _ ih =>
    unfold tick at clk
    split at clk
    · contradiction
    cases clk; exact ih after
  | test _ cond _ ih =>
    unfold popCond at cond
    obtain ⟨⟨_,_⟩,read,eq⟩ := bind_ok cond
    cases eq
    rw [popInt_shape read] at ih
    exact ih after
  | one bound route ran _ ih => exact pull (completed bound route ran) ran (ih after)

end Accord.Activation
