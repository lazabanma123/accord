import Accord.Proof.BeforeWalk
import Accord.Proof.ActiveBefore
import Accord.Proof.ControlFlow

/-! 子调用可以递归。以同一次解释的剩余调用深度归纳核对摘要，
    不需要无环调用图，也不假设主体一定执行完。 -/
namespace Accord.Active
open Run Acceptance

variable {table : Table} {p : Procedure} {code : CheckedProcedures}
    {f g : Frame} {d n budget : Nat} {op : Op}

-- 在父操作上只需知道子过程已获独立的执行证明。
private theorem children (eq : n + (d+1) = 129) :
    Route.Children code.items d (Sound code n (d+1)) := by
  intro q member room start tracked
  have bound := procedure_sound (code := code) (depth := d+1) member tracked (by omega)
  rw [show 129 - (d+1) = n by omega] at bound
  exact bound

private theorem send_back (pass : Valid table code.items) (proof : Access.Verified code n d p f)
    (out : (Offered table p.name g ∧ g.vacant ⊆ (report table p).exits) ∧ StoredShape.Trees table.bound g table.rule ∧ Evidence (report table p) g) :
    (Offered table p.name g ∧ Returned table p.name p.modes.length g) ∧ StoredShape.Trees table.bound g table.rule ∧ Reply table p g :=
  ⟨⟨out.1.1,accounted pass proof.member out.1.2⟩,out.2.1,reply pass proof.member out.2.2⟩

private theorem guard_at (v : Access.Verified code (n+1) d p f) (depth : d ≤ 128)
    (offer : Offers table code.items d (Access.Verified code (128-d) (d+1))) :
    Guard table code.items d p.code f := by
  intro op here site s root g fit packed pass bound ok
  have clean : Unbound here op := by
    cases op <;> try trivial
    case invoke t args target fields slots =>
      intro x fresh
      obtain ⟨hit,absent⟩ := Bool.and_eq_true_iff.mp fresh
      apply Before.new_target v depth site ok (List.mem_append_right _ (List.contains_iff_mem.mp hit))
      intro m
      have present : args.any (fun | (.taken,y) => y == x | _ => false) :=
        List.any_eq_true.mpr ⟨_,m,by simp⟩
      have impossible : (!true) = true := (congrArg Bool.not present).symm.trans absent
      contradiction
  exact transition clean (Run.Before.site v depth site).2.2.2 Entry.child_returns offer fit packed pass bound (Run.Before.route v depth site) ok

theorem delivered (pass : Valid table code.items) (eq : budget+d = 129)
    (checked : Access.Verified code n d p f) (inputs : Bound table (table.start p.name) f)
    (empty : f.stack = []) (ok : executeCode code.items d p.code f = .ok g) (depth : d ≤ 128) :
    (Offered table p.name g ∧ g.vacant ⊆ (report table p).exits) ∧ StoredShape.Trees table.bound g table.rule ∧ Evidence (report table p) g := by
  induction budget generalizing n d p f g with
  | zero => omega
  | succ budget ih =>
    cases n with
    | zero => rw [Access.Verified] at checked; contradiction
    | succ n =>
      have offer : Offers table code.items d (Access.Verified code (128-d) (d+1)) := by
        intro q a b proof input stack ran
        by_cases room : d < 128
        · exact send_back pass proof (ih (by omega) proof input stack ran (by omega))
        rw [show 128-d = 0 by omega,Access.Verified] at proof
        contradiction
      have origin := checked.entry.1
      rw [Origin.Verified] at origin
      have sound := (procedure_sound (depth := d) checked.member origin.2.1 depth).1
      rw [show 129-d = budget+1 by omega,Sound,ok] at sound
      obtain ⟨member,start,last,_,_,_,_,exit,path,_⟩ := sound
      have good := (provisions pass member).2
      rw [inputs.report_here] at good ⊢
      have out := (trace (children (n := budget) (by omega)) start path (inputs.starts _) good
        (guard_at checked depth offer)).1
      have returned := (ReturnControl.end_state member start empty ok).1
      rw [returned] at out
      obtain ⟨⟨⟨row,mem,evidence⟩,bound⟩,trees,c,seen,known,sub⟩ := out
      refine ⟨⟨⟨row,mem,Encodes.restrict evidence ?_ ?_ ?_⟩,?_⟩,trees.of_eq (by rw [exit]),c,seen,?_,?_⟩
      all_goals rw [exit] <;> first | rfl | exact List.Subset.refl _ | exact bound | exact sub | exact known | intro; rfl

theorem before (pass : Valid table code.items) (depth : d ≤ 128)
    (checked : Access.Verified code n d p f) (inputs : Bound table (table.start p.name) f)
    (site : Before code.items d p.code f op g) :
    Allowed table g op ∧ Listed (report table p).unresolved g op := by
  cases n with
  | zero => rw [Access.Verified] at checked; contradiction
  | succ n =>
    have offer : Offers table code.items d (Access.Verified code (128-d) (d+1)) := by
      intro q a b proof input empty ran
      by_cases room : d < 128
      · exact send_back pass proof (delivered pass (budget := 128-d) (by omega) proof input empty ran (by omega))
      rw [show 128-d = 0 by omega,Access.Verified] at proof
      contradiction
    have origin := checked.entry.1
    rw [Origin.Verified] at origin
    have good := (provisions pass checked.member).2
    rw [inputs.report_here] at good ⊢
    exact allowed_before (children (n := 128-d) (by omega)) origin.2.1 site (inputs.starts _)
      good (guard_at checked depth offer) (List.Subset.refl _)

end Accord.Active
