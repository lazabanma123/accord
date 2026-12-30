import Accord.Proof.ExitLocal
import Accord.Proof.ControlFlow
import Accord.Proof.AccessSound

/-! 独立程序的入口由封装可执行程序时的检查给出。对主体的成功执行，
    排除资源残留和控制流错误，剩余结果类型与分配预算两个条件。 -/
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

theorem main_finished (pick : program.code.items.find? (·.name == "main") = some p)
    (ran : executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok f) :
    EmptyStore f ∧ ∃ v, finish f = .ok v := by
  have clear := main_empty (program := program) pick ran
  obtain ⟨ret,stack,has⟩ := ReturnControl.end_state (bundle := program.code)
    (Array.mem_of_find?_eq_some pick) initial_tracked rfl ran
  obtain ⟨v,value⟩ := Option.isSome_iff_exists.mp has
  exact ⟨clear,v,finish_empty clear ret value stack⟩

inductive FinalFault (f : Frame) (limit : Option Nat) : String → Prop
  | kind {v} (finished : finish f = .ok v) (other : ∀ x, v ≠ .scalar x) :
      FinalFault f limit "入口未返回整数"
  | budget {x} (finished : finish f = .ok (.scalar x)) (wrong : f.exec.remaining ≠ limit) :
      FinalFault f limit "LEAK: 分配预算未恢复"

private theorem bound {α β : Type} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

theorem after_main (pick : program.code.items.find? (·.name == "main") = some p)
    (ran : executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok f)
    (failed : program.run trace fuel limit = .error err) : EmptyStore f ∧ FinalFault f limit err := by
  obtain ⟨clear,v,exit⟩ := main_finished (program := program) pick ran
  refine ⟨clear,?_⟩
  unfold Executable.run interpret at failed
  rw [program.authorized,pick] at failed
  dsimp only at failed
  unfold initial at ran
  simp only [ran,bound] at failed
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
