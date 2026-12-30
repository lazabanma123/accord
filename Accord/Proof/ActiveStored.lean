import Accord.Proof.ActiveLocal
import Accord.Proof.StoredStable
import Accord.Proof.StoredTag

/-! 同一张静态表限制写入树中的未激活位置。
    树按实际帧继承。开箱和取元素只能暴露允许未激活的列。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry Run.StoredShape Acceptance

variable {table : Table} {s : State} {f g root : Frame} {op : Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof}

def Bound (table : Table) (s : State) (f : Frame) :=
  Fits s f ∧ Trees table.bound f table.tag

theorem Bound.clock (h : Bound table s f) (clk : tick f = .ok g) : Bound table s g :=
  ⟨h.1.clock clk,h.2.clock clk⟩

private theorem append_safe {e label}
    (fit : Fits s f) (safe : packWidth table s (.elements e label)) :
    ElementInputs table.bound f e := by
  cases e <;> try trivial
  case append _ x t =>
    refine ⟨by simpa using (show table.bound.isNone || table.bound == some 0 from (Bool.and_eq_true_iff.mp safe).1),?_⟩
    intro protects heap gap
    simp [packWidth,protects,heap,fit.possible gap] at safe
  all_goals simpa [packWidth,ElementInputs] using safe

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

private theorem sealTag {b n fields} (fit : Fits s f) (ok : tagInput b n s fields) :
    TagInput b n f fields := by
  rintro ⟨i,mem,gap⟩
  obtain ⟨c,used,known,bound⟩ := fit.cases
  have yes := List.all_eq_true.mp ok c used
  have active : (ResultPorts.owners fields).any (s.holes ++ c.holes).contains = true :=
    List.any_eq_true.mpr ⟨i,mem,List.contains_iff_mem.mpr (bound gap)⟩
  rw [active] at yes
  cases pick : tagRegion b fields with
  | nil => simp [pick] at yes
  | cons field rest =>
    obtain ⟨x,ty⟩ := field
    simp [pick] at yes
    refine ⟨_,_,_,rfl,yes.1,?_⟩
    exact yes.2.elim (fun v => fit.certain v) (fun v => known v)

private theorem elementTag {b n e label} (fit : Fits s f) (ok : tagSafe b n s (.elements e label)) :
    TagElements f e := by
  cases e <;> first | trivial | contradiction | skip
  intro owned gap
  simp [tagSafe,owned,fit.possible gap] at ok

def StoredStep (table : Table) (f g : Frame) : Op → Prop
  | .invoke .. => True
  | op@(.openCell _ fs _) =>
    Trees table.bound g table.tag ∧ g.vacant ⊆ f.vacant ++ extracted table op ∧
      ∀ n, table.tag = some n → TagOutput table.bound n f g fs
  | op@(.elements ..) =>
    Trees table.bound g table.tag ∧ g.vacant ⊆ f.vacant ++ extracted table op
  | _ => Trees table.bound g table.tag

theorem stored_step (h : Bound table s f) (safe : packs table s op)
    (bound : Tracked root f) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : StoredStep table f g op := by
  obtain ⟨widthOk,tagOk⟩ := Bool.and_eq_true_iff.mp safe
  cases op <;> try exact h.2.basic (run := executeCode ps (d+1)) rfl rfl ok
  case invoke => trivial
  case «seal» box fields =>
    simp only [step,executeOp,bind_pure] at ok
    have tr := AggregateSafety.sealed ok
    have out := h.2.base.sealed (fields := fields) (box := box) (g := g) (by
      intro i m gap
      simp [packWidth] at widthOk
      exact widthOk i m (h.1.possible gap)) tr
    change Trees table.bound g table.tag
    cases tag : table.tag
    · exact out
    have before := h.2
    rw [tag] at before tagOk
    exact out.withTags (before.tags.sealed (sealTag h.1 tagOk) tr)
  case openCell box fields slots =>
    simp only [step,executeOp,bind_pure] at ok
    have tr := AggregateSafety.opened bound ok
    obtain ⟨out,gaps⟩ := h.2.base.opened tr
    refine ⟨?_,gaps,?_⟩
    · cases tag : table.tag
      · exact out
      have before := h.2
      rw [tag] at before
      exact out.withTags (before.tags.opened tr).1
    · intro n tag
      have before := h.2
      rw [tag] at before
      exact (before.tags.opened tr).2
  case elements =>
    simp only [step,executeOp,bind_pure] at ok
    have tr := BufferProof.effect bound ok
    obtain ⟨out,v⟩ := h.2.base.elements (append_safe h.1 widthOk) tr
    refine ⟨?_,expose (table := table) v⟩
    cases tag : table.tag
    · exact out
    have before := h.2
    rw [tag] at before tagOk
    exact out.withTags (before.tags.elements (append_safe h.1 widthOk) (elementTag h.1 tagOk) tr)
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
