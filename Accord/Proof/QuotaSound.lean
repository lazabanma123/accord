import Accord.Proof.QuotaCalls
import Accord.Proof.SafetyPath

/-! 从成功单步组合到所有真实前缀，按解释器的调用深度处理递归。
    主过程完成后恢复额度，不需要假设 interpret 的最后一项检查通过。 -/
namespace Accord.Run.Safety
open Acceptance Entry Physical Quota

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {ops : List Op}

private theorem path_balance (entered : Entered program trace fuel limit d p root)
    (children : Restores program trace fuel limit (d+1))
    (path : History program.code.items d (Before program.code.items d p.code root) f ops g) :
    Balance f g := by
  induction path with
  | nil => exact .refl _
  | clock clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock; exact (Balance.same rfl rfl rfl rfl).trans ih
  | test test _ ih =>
    obtain ⟨⟨_,_⟩,read,result⟩ := bind_ok test
    cases result
    rw [popInt_shape read] at ih
    exact (Balance.same rfl rfl rfl rfl).trans ih
  | one here ok _ ih => exact (entered.step_balance children here ok).trans ih

theorem restores (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat)
    (d : Nat) : Restores program trace fuel limit d := by
  suffices ∀ n, 129 ≤ n + d → Restores program trace fuel limit d from this 129 (by omega)
  intro n
  induction n generalizing d with
  | zero =>
    intro deep q start done entered _
    have := entered.checked.depth
    omega
  | succ n ih =>
    intro bound q start done entered ok
    have obs := entered.observed
    rw [ok] at obs
    obtain ⟨last,_,_,_,_,exitEq,checked,_⟩ := obs
    have first := path_balance entered (ih (d+1) (by omega)) checked.history
    rw [exitEq]
    exact first.trans (.same rfl rfl rfl rfl)

/-- 也涵盖中断之前已完成的指令。中断后不再假设自动析构。 -/
theorem Entered.conserved (entered : Entered program trace fuel limit d p root)
    (path : History program.code.items d (Before program.code.items d p.code root) f ops g) :
    Balance f g := path_balance entered (restores ..) path

theorem main_quota (pick : program.code.items.find? (·.name == "main") = some p)
    (ran : executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok g) :
    g.exec.remaining = limit := by
  have clean := main_empty (program := program) pick ran
  have eq := restores program trace fuel limit 1 (.main pick) ran
  exact eq.empty rfl (fun _ => rfl) rfl (clean.names 0) clean.data clean.trees

end Accord.Run.Safety
