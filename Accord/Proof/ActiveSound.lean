import Accord.Proof.ActiveBefore
import Accord.Proof.ControlFlow

/-! 子调用可以递归。以同一次解释的剩余调用深度归纳核对摘要，
    不需要无环调用图，也不假设主体一定执行完。 -/
namespace Accord.Active
open Run Acceptance

variable {table : Table} {p : Procedure} {code : CheckedProcedures}
    {f g : Frame} {d n : Nat} {op : Op}

-- 在父操作上只需知道子过程已获独立的执行证明。
private theorem children (eq : n + (d+1) = 129) :
    Route.Children code.items d (Sound code n (d+1)) := by
  intro q member room start tracked
  have bound := procedure_sound (code := code) (depth := d+1) member tracked (by omega)
  rw [show 129 - (d+1) = n by omega] at bound
  exact bound

theorem delivered (pass : Valid table code.items) (eq : n+d = 129)
    (checked : Sound code n d p f) (inputs : Fits (table.start p.name) f)
    (empty : f.stack = []) (ok : executeCode code.items d p.code f = .ok g) :
    Offered table p.name g ∧ g.vacant ⊆ (report table p).exits := by
  induction n generalizing d p f g with
  | zero => rw [Sound] at checked; contradiction
  | succ n ih =>
    have offer : Offers table code.items d (Sound code n (d+1)) :=
      fun _ _ _ proof inputs empty ok => (ih (by omega) proof inputs empty ok).1
    rw [Sound,ok] at checked
    obtain ⟨member,start,last,_,_,_,_,exit,path,_⟩ := checked
    have good := (provisions pass member).2
    have out := trace (children (by omega)) offer start path (inputs.starts _) good
    have returned := (ReturnControl.end_state member start empty ok).1
    rw [returned] at out
    obtain ⟨⟨row,mem,evidence⟩,bound⟩ := out
    refine ⟨⟨row,mem,Encodes.restrict evidence ?_ ?_ ?_⟩,?_⟩
    all_goals rw [exit] <;> first | rfl | exact List.Subset.refl _ | exact bound | intro; rfl

theorem before (pass : Valid table code.items) (depth : d ≤ 128) (member : p ∈ code.items)
    (start : Tracked f f) (inputs : Fits (table.start p.name) f)
    (site : Before code.items d p.code f op g) : Allowed table g op := by
  have offer : Offers table code.items d (Sound code (128-d) (d+1)) :=
    fun _ _ _ proof input empty ran => (delivered pass (by omega) proof input empty ran).1
  exact allowed_before (children (by omega)) offer start site (inputs.starts _)
    (provisions pass member).2

end Accord.Active
