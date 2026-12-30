import Accord.Proof.ExitLocal
import Accord.Proof.AccessSound

/-! 独立程序的入口由封装可执行程序时的检查给出。对主体的成功执行，
    先排除资源残留，再看解释器是否因结果、控制流或分配预算报错。 -/
namespace Accord.Run.Entry
open Acceptance

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {f : Frame} {err : String}

theorem main_empty (pick : program.code.items.find? (·.name == "main") = some p)
    (ran : executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok f) :
    EmptyStore f := by
  obtain ⟨q,chosen,standalone⟩ := program.entry
  rw [pick] at chosen; cases chosen
  have proof := Access.main_verified (trace := trace) (fuel := fuel) (limit := limit)
    (grants := program.grants) (code := program.code) pick
  exact empty_store proof ran (fun _ => rfl) rfl
    (ExitPorts.standalone_counts standalone (fun _ => rfl) proof ran)

inductive FinalFault (f : Frame) (limit : Option Nat) : String → Prop
  | control {e} (fault : ControlFault f e) : FinalFault f limit e
  | kind {v} (finished : finish f = .ok v) (other : ∀ x, v ≠ .scalar x) :
      FinalFault f limit "入口未返回整数"
  | budget {x} (finished : finish f = .ok (.scalar x)) (wrong : f.exec.remaining ≠ limit) :
      FinalFault f limit "LEAK: 分配预算未恢复"

private theorem bound {α β : Type} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

theorem after_main (pick : program.code.items.find? (·.name == "main") = some p)
    (ran : executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok f)
    (failed : program.run trace fuel limit = .error err) : EmptyStore f ∧ FinalFault f limit err := by
  have clear := main_empty (program := program) pick ran
  refine ⟨clear,?_⟩
  unfold Executable.run interpret at failed
  rw [program.authorized,pick] at failed
  dsimp only at failed
  unfold initial at ran
  simp only [ran,bound] at failed
  cases exit : finish f with
  | error e =>
    rw [exit] at failed; cases failed
    exact .control (finish_fault clear exit)
  | ok v =>
    simp only [exit,bound] at failed
    cases v
    case scalar x =>
      dsimp only at failed
      split at failed
      · rename_i notEq
        cases failed
        exact .budget exit (by simpa using notEq)
      contradiction
    all_goals cases failed; exact .kind exit (by intro x eq; contradiction)

end Accord.Run.Entry
