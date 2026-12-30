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
    (checked : Sound code n d p f) (inputs : f.vacant ⊆ table.inputs p.name)
    (empty : f.stack = []) (ok : executeCode code.items d p.code f = .ok g) :
    Offered table p.name g := by
  induction n generalizing d p f g with
  | zero => rw [Sound] at checked; contradiction
  | succ n ih =>
    have offer : Offers table code.items d (Sound code n (d+1)) :=
      fun _ _ _ proof => ih (by omega) proof
    rw [Sound,ok] at checked
    obtain ⟨member,start,last,_,_,_,_,exit,path,_⟩ := checked
    have good := (provisions pass member).2.2
    have initial := blank inputs
    have out := trace (children (by omega)) offer start path (initial.starts _) good
    have returned := (ReturnControl.end_state member start empty ok).1
    rw [returned] at out
    obtain ⟨row,mem,evidence⟩ := (out : Offered table p.name last)
    refine ⟨row,mem,Encodes.restrict evidence ?_ ?_ ?_⟩
    all_goals rw [exit] <;> first | rfl | exact List.Subset.refl _ | intro; rfl

theorem before (pass : Valid table code.items) (depth : d ≤ 128) (member : p ∈ code.items)
    (start : Tracked f f) (inputs : f.vacant ⊆ table.inputs p.name)
    (site : Before code.items d p.code f op g) : Allowed table g op := by
  have offer : Offers table code.items d (Sound code (128-d) (d+1)) :=
    fun _ _ _ proof => delivered pass (by omega) proof
  exact allowed_before (children (by omega)) offer start site ((blank inputs).starts _)
    (provisions pass member).2.2

end Accord.Active
