import Accord.Proof.InputSteps

/-! 已存入当前帧的返回值必须穿过后续清理和子调用。
    仅检查 result.isSome 无法保证其中仍为同一个值。 -/
namespace Accord.Run.Entry.Operand
open Physical

variable {ps : Array Procedure} {d : Nat} {a f g : Frame} {op : Op}

private theorem waited {id} (ok : waitTask f id = .ok g) : g.result = f.result := by
  unfold waitTask at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; rfl

private theorem local_result {run : Evaluator} (bound : Tracked a f) (plain : ordinary op)
    (ok : executeOp ps d run f op = .ok g) (notret : op ≠ .ret) : g.result = f.result := by
  cases op
  case invoke | apply | ret => contradiction
  case' text k => cases k
  case' floating _ k => cases k
  case' mem i _ => cases i
  all_goals try simp only [executeOp,bind_pure] at ok
  case elements => exact (elements ok).result
  case «seal» => exact (packed ok).result
  case openCell => exact (unpacked ok).result
  case read | write | create | move | fresh | acquire =>
    exact (bound.memory_shape ok trivial).2.2.2.result
  case free label id =>
    obtain ⟨_,first,mem⟩ := bind_ok ok
    obtain ⟨start,ready,_⟩ := bound.children_exact first
    rw [(start.memory_shape mem ready).2.2.2.result]
    obtain ⟨_,eq⟩ := releaseChildren_exact f id label
    rw [eq] at first
    split at first <;> first | contradiction | cases first; rfl
  case duplicate =>
    unfold Run.duplicate at ok
    split at ok
    · cases ok; rfl
    obtain ⟨_,read,made⟩ := bind_ok ok
    obtain ⟨start,_,_,seen⟩ := bound.memory_shape read trivial
    exact (start.memory_shape made trivial).2.2.2.result.trans seen.result
  case launch =>
    unfold launch at ok
    obtain ⟨_,_,rest⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok rest
    split at eq <;> first | contradiction | cases eq; rfl
  case' storage => simp only [storageOp] at ok
  all_goals
    repeat' first
    | contradiction
    | (cases ok; rfl)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; have h := waited wait; cases eq; exact h)
    | (obtain ⟨⟨z,rr⟩,pop,k⟩ := bind_ok ok; clear ok
       first
       | rw [popInt_shape pop] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape pop] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape pop] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; rfl)
    | split at ok

private theorem popped {caller n name args} (loaded : Route.Loaded f caller n name args) :
    caller.result = f.result := by
  obtain ⟨_,_,_,values,fn,_⟩ := loaded
  rw [pop_shape fn,popArgs_shape values]

theorem result_kept {sub : ChildProof} (bound : Tracked a f) (r : Route ps d sub f op)
    (ok : Acceptance.step ps d f op = .ok g) (notret : op ≠ .ret) : g.result = f.result := by
  unfold Acceptance.step at ok
  cases r with
  | basic plain => exact local_result bound plain ok notret
  | refused err reject => rw [reject] at ok; contradiction
  | partialApp name args caller loaded save =>
    rw [save] at ok
    cases ok
    have h := popped loaded
    exact h
  | apply pick room load empty called proof handoff =>
    obtain ⟨_,_,loaded,_⟩ := load
    rw [called] at ok
    obtain ⟨_,_,back⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok back
    cases eq
    have h := popped loaded
    exact h
  | invoke pick room modes entered mix called proof handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨_,left,rfl,_⟩ := handoff done g ran res
    have h := (leave_values left).2.1
    rw [(enter_mixed entered).1] at h
    exact h

end Accord.Run.Entry.Operand
