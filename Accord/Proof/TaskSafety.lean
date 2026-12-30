import Accord.Proof.TaskSafetyStep

/-! 实际步前的等待冲突排除。递归只用解释器已有深度界；
    不假定已到达的下一步成功，也不假定整个程序会正常返回。 -/
namespace Accord.TaskSafety
open Run Acceptance

variable {table : Table} {code : CheckedProcedures} {p : Procedure} {f g : Frame}
    {P : Outside} {d n budget : Nat} {op : Op}

theorem from_check {ps} (pass : check ps) : Valid (infer ps) ps :=
  Array.all_eq_true_iff_forall_mem.mp pass

theorem delivered (pass : Valid table code.items) (eq : budget + d = 129)
    (v : Access.Verified code n d p f) (input : Fits P p.modes (table.entry p.name p.modes) f)
    (ok : executeCode code.items d p.code f = .ok g) (depth : d ≤ 128) :
    Fits P p.modes (report table p).total g := by
  induction budget generalizing n d p f g P with
  | zero => omega
  | succ budget ih =>
    cases n with
    | zero => rw [Access.Verified] at v; contradiction
    | succ n =>
      have offer : Offers table code d := by
        intro q a b ext child init ran
        by_cases room : d < 128
        · exact ih (by omega) child init ran (by omega)
        rw [show 128 - d = 0 by omega,Access.Verified] at child
        contradiction
      have proof := v.entry.1
      rw [Origin.Verified] at proof
      have actual := (procedure_sound (code := code) v.member proof.2.1 depth).1
      rw [show 129 - d = budget+1 by omega,Sound,ok] at actual
      obtain ⟨_,_,last,_,_,_,_,exit,path,_⟩ := actual
      have out := trailed (steps pass offer v depth) input (provisions pass v.member).1 path
      rw [exit]
      exact out.same rfl rfl rfl rfl

theorem before (pass : check code.items) (depth : d ≤ 128)
    (v : Access.Verified code (n+1) d p f) (input : Ready (infer code.items) p f)
    (here : Before code.items d p.code f op g) :
    Allowed (infer code.items) g op := by
  have valid := from_check pass
  have offer : Offers (infer code.items) code d := by
    intro q a b ext child init ran
    by_cases room : d < 128
    · exact delivered valid (budget := 128-d) (by omega) child init ran (by omega)
    rw [show 128 - d = 0 by omega,Access.Verified] at child
    contradiction
  obtain ⟨P,start⟩ := input
  exact allowed_before (steps valid offer v depth) start (provisions valid v.member).1 here

end Accord.TaskSafety
