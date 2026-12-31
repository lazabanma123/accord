import Accord.Proof.Origin
import Accord.Proof.TreeCleanup
import Accord.Proof.SlotPath

/-! 整槽读写和字节操作只能产生标量、定长标量数组或由标量构成的记录。
    释放子树可移除闭包，不会加入新的闭包。 -/
namespace Accord.Run.Origin.Sourced
open Physical
variable {ps : Policy} {f g : Frame}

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

private theorem viaSlot {xs i k part} (good : Parts ps xs) (hop : SlotHop f xs i k part) :
    Safe ps part := by
  obtain ⟨n,item,_,_,_,atIndex,field⟩ := hop
  have h := good item (Array.mem_of_getElem? atIndex)
  cases k with
  | none => cases field; exact h
  | some j =>
    cases h with
    | owned all => exact all part (List.mem_of_getElem? field)
    | _ => contradiction

private theorem viaPath {xs path part} (good : Parts ps xs) (reach : Reaches f xs path part) :
    Safe ps part := by
  induction reach with
  | last hop => exact viaSlot good hop
  | descend hop _ step =>
    cases viaSlot good hop with
    | owned all => exact step (by simpa [Parts] using all)

private theorem storedValue {xs path v} (good : Parts ps xs)
    (hit : inspectPath f xs path = some (.value v)) : Known ps v := by
  cases viaPath good (inspect_reaches hit) with
  | value h => exact h

theorem storage {op} (h : Sourced ps f) (ok : storageOp f op = .ok g) : Sourced ps g := by
  have trees := h.trees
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
       | exact h.pushed (storedValue (trees (by assumption)) (by assumption))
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
  have all := fold_ok (fun p : Int × List Value => ∀ v ∈ p.2, ∃ j, v = Value.scalar j)
    (by simp) loop (by
      rintro ⟨_,_⟩ _ p hp t hit
      cases hit
      intro x mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨_,rfl⟩
      exact hp _ h)
  refine .record ?_ (Policy.numbers (by simpa using all))
  intro v mem
  obtain ⟨k,rfl⟩ := all v (by simpa using mem)
  exact .scalar

end Accord.Run.Origin.Sourced
