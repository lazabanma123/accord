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

private theorem send_back (pass : Valid table code.items) (proof : Sound code n d p f)
    (out : (Offered table p.name g ∧ g.vacant ⊆ (report table p).exits) ∧ StoredShape.Trees table.bound g) :
    (Offered table p.name g ∧ Returned table p.name p.modes.length g) ∧ StoredShape.Trees table.bound g := by
  cases n <;> rw [Sound] at proof
  · contradiction
  exact ⟨⟨out.1.1,accounted pass proof.1 out.1.2⟩,out.2⟩

theorem delivered (pass : Valid table code.items) (eq : n+d = 129)
    (checked : Sound code n d p f) (inputs : Bound table (table.start p.name) f)
    (empty : f.stack = []) (ok : executeCode code.items d p.code f = .ok g) :
    (Offered table p.name g ∧ g.vacant ⊆ (report table p).exits) ∧ StoredShape.Trees table.bound g := by
  induction n generalizing d p f g with
  | zero => rw [Sound] at checked; contradiction
  | succ n ih =>
    have offer : Offers table code.items d (Sound code n (d+1)) :=
      fun _ _ _ proof inputs empty ok => send_back pass proof (ih (by omega) proof inputs empty ok)
    rw [Sound,ok] at checked
    obtain ⟨member,start,last,_,_,_,_,exit,path,_⟩ := checked
    have good := (provisions pass member).2
    have out := (trace (children (by omega)) offer start path (inputs.starts _) good).1
    have returned := (ReturnControl.end_state member start empty ok).1
    rw [returned] at out
    obtain ⟨⟨⟨row,mem,evidence⟩,bound⟩,trees⟩ := out
    refine ⟨⟨⟨row,mem,Encodes.restrict evidence ?_ ?_ ?_⟩,?_⟩,trees.of_eq (by rw [exit])⟩
    all_goals rw [exit] <;> first | rfl | exact List.Subset.refl _ | exact bound | intro; rfl

theorem before (pass : Valid table code.items) (depth : d ≤ 128) (member : p ∈ code.items)
    (start : Tracked f f) (inputs : Bound table (table.start p.name) f)
    (site : Before code.items d p.code f op g) :
    Allowed table g op ∧ Listed (report table p).unresolved g op := by
  have offer : Offers table code.items d (Sound code (128-d) (d+1)) :=
    fun _ _ _ proof input empty ran => send_back pass proof (delivered pass (by omega) proof input empty ran)
  exact allowed_before (children (by omega)) offer start site (inputs.starts _)
    (provisions pass member).2 (List.Subset.refl _)

end Accord.Active
