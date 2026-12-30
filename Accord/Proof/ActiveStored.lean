import Accord.Proof.ActiveLocal
import Accord.Proof.StoredStable
import Accord.Proof.AggregateSafetyTransfer

/-! 同一张静态表限制写入树中的未激活位置。
    树按实际帧继承。开箱和取元素只能暴露允许未激活的列。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry Run.StoredShape Acceptance

variable {table : Table} {s : State} {f g root : Frame} {op : Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof}

def Bound (table : Table) (s : State) (f : Frame) :=
  Fits s f ∧ Trees table.bound f

theorem Bound.clock (h : Bound table s f) (clk : tick f = .ok g) : Bound table s g :=
  ⟨h.1.clock clk,h.2.clock clk⟩

private theorem append_safe {e label}
    (fit : Fits s f) (safe : packs table s (.elements e label)) :
    ElementInputs table.bound f e := by
  cases e <;> try trivial
  case append _ x t =>
    refine ⟨by simpa using (show table.bound.isNone || table.bound == some 0 from (Bool.and_eq_true_iff.mp safe).1),?_⟩
    intro protects heap gap
    simp [packs,protects,heap,fit.possible gap] at safe
  all_goals simpa [packs,ElementInputs] using safe

private theorem expose {e label} (out : ElementOutputs table.bound f g e) :
    g.vacant ⊆ f.vacant ++ extracted table (.elements e label) := by
  cases e <;> simp only [ElementOutputs,extracted,List.append_nil] at out ⊢ <;> try exact out
  split at out
  · rename_i h
    simp only [h,↓reduceIte]
    intro i m
    simpa [or_comm] using (out m)
  · rename_i h
    simpa [h] using out

def StoredStep (table : Table) (f g : Frame) : Op → Prop
  | .invoke .. => True
  | op@(.openCell ..) | op@(.elements ..) =>
    Trees table.bound g ∧ g.vacant ⊆ f.vacant ++ extracted table op
  | _ => Trees table.bound g

theorem stored_step (h : Bound table s f) (safe : packs table s op)
    (bound : Tracked root f) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : StoredStep table f g op := by
  cases op <;> try exact h.2.basic (run := executeCode ps (d+1)) rfl rfl ok
  case invoke => trivial
  case «seal» box fields =>
    simp only [step,executeOp,bind_pure] at ok
    apply h.2.sealed _ (AggregateSafety.sealed ok)
    intro i m gap
    simp [packs] at safe
    exact safe i m (h.1.possible gap)
  case openCell =>
    simp only [step,executeOp,bind_pure] at ok
    exact h.2.opened (AggregateSafety.opened bound ok)
  case elements =>
    simp only [step,executeOp,bind_pure] at ok
    obtain ⟨t,v⟩ := h.2.elements (append_safe h.1 safe) (BufferProof.effect bound ok)
    exact ⟨t,expose (table := table) v⟩
  case apply =>
    unfold step at ok
    cases route with
    | basic no => contradiction
    | refused err reject => rw [reject] at ok; contradiction
    | partialApp name args caller loaded save =>
      rw [save] at ok
      cases ok
      obtain ⟨_,_,_,bound,clos,_⟩ := loaded
      rw [pop_shape clos,popArgs_shape bound]
      exact h.2.of_eq rfl
    | apply pick room load empty called proof handoff =>
      rw [called] at ok
      obtain ⟨done,ran,res⟩ := bind_ok ok
      exact h.2.of_eq (handoff done g ran res).2.trees

theorem fit_extract (h : Fits s f) (regularStep : Fits (regular s op) g)
    (ch : Changes f g (FrameInputs.touched op) (Activation.added f.vacant op))
    (sub : g.vacant ⊆ f.vacant ++ extracted table op)
    (forgot : ∀ ls, forward ls s.top op = keep (FrameInputs.touched op) ls) :
    Fits {regular s op with holes := extracted table op ++ s.holes} g := by
  obtain ⟨c,mem,facts,old⟩ := h.cases
  refine ⟨regularStep.certain,⟨_,List.mem_map.mpr ⟨c,mem,rfl⟩,?_,?_⟩,
    regularStep.stack,regularStep.exportRow,regularStep.reads⟩
  · change Knows g (forward c.facts _ _)
    rw [forgot]
    exact facts.keep ch
  intro i m
  rcases List.mem_append.mp (sub m) with prev|current
  · exact List.mem_append.mpr ((List.mem_append.mp (old prev)).imp
      (fun x => List.mem_append_right _ x) (fun x => List.mem_append_right _ x))
  exact List.mem_append_left _ (List.mem_append_left _ current)

end Accord.Active
