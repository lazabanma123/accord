import Accord.Proof.Origin
import Accord.Proof.TreeCleanup

/-! 整槽读写和字节操作只能产生标量、定长标量数组或由标量构成的记录。
    释放子树可移除闭包，不会加入新的闭包。 -/
namespace Accord.Run.Origin.Sourced
open Physical
variable {ps : Array Procedure} {f g : Frame}

theorem memory {i label} (h : Sourced ps f) (ok : Run.memory f i label = .ok g) :
    Sourced ps g := by
  cases i <;> simp only [Run.memory,pure_bind] at ok
  all_goals
    repeat' first
    | contradiction
    | (cases ok; first | exact h.same rfl rfl rfl rfl |
        exact ⟨h.stack.cons .scalar,h.vars,h.result,h.trees⟩)
    | (obtain ⟨⟨_,r⟩,pop,k⟩ := bind_ok ok; clear ok
       have h := h.integer pop
       try dsimp only at k
       revert k; intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; clear ok; revert k; intro ok)
    | split at ok

theorem children {id label} (h : Sourced ps f) (ok : releaseChildren f id label = .ok g) :
    Sourced ps g := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  rw [eq] at ok
  split at ok
  · cases ok
    refine ⟨h.stack,h.vars,h.result,?_⟩
    dsimp only
    split <;> first | exact h.trees | exact h.trees.erase _
  · contradiction

theorem duplicate {src x label msg} (h : Sourced ps f)
    (ok : Run.duplicate f src x label msg = .ok g) : Sourced ps g := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok; exact h.same rfl rfl rfl rfl
  obtain ⟨_,read,create⟩ := bind_ok ok
  exact (h.memory read).memory create

theorem storage {op} (h : Sourced ps f) (ok : storageOp f op = .ok g) : Sourced ps g := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    exact h.same rfl rfl rfl rfl
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  have h := (h.popped one).2
  clear ok
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; first
       | exact h.pushed .fixed
       | exact ⟨h.stack.cons .scalar,h.vars,h.result,h.trees⟩
       | exact ⟨((h.stack.cons .scalar).cons .scalar).cons .scalar,h.vars,h.result,h.trees⟩)
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | have h := h.integer step; try dsimp only at k
         revert k; intro rest
       | have h := (h.popped step).2; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; exact h.pushed .scalar)
    | split at rest
  obtain ⟨⟨_,items⟩,loop,k⟩ := bind_ok rest
  cases k
  apply h.pushed
  apply Known.record
  have all := fold_ok (fun p : Int × List Value => Values ps p.2)
    (by intro _ mem; simp at mem) loop (by
      rintro ⟨_,_⟩ _ p hp t hit
      cases hit; exact hp.cons .scalar)
  simpa [Values] using all

end Accord.Run.Origin.Sourced
