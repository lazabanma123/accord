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
  Fits s f ∧ Trees table.bound f table.rule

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

private theorem expose {e label} (out : ElementOutputs table.bound f g e)
    (transfer : BufferProof.Effect f g e) (ok : elements f e label = .ok g)
    (safe : table.rule = some .barrier → g.vacant ⊆ f.vacant) :
    g.vacant ⊆ f.vacant ++ extracted table (.elements e label) := by
  by_cases b : table.rule = some .barrier
  · exact fun _ m => List.mem_append_left _ (safe b m)
  cases e <;> simp only [ElementOutputs,extracted,b,ne_eq,List.append_nil, bne_iff_ne,not_false_eq_true,
    Bool.and_eq_true,and_true] at out ⊢ <;> try exact out
  by_cases loan : label.loan
  · rw [BufferProof.loan_take loan transfer ok]
    exact fun _ mem => List.mem_append_left _ mem
  simp only [loan,Bool.not_false,true_and]
  split at out
  · rename_i h
    simp only [h]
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

private theorem sealRule {b n fields x} (fit : Fits s f) (ok : tagSafe b n s (.seal x fields)) :
    SealInput b f fields n := by
  cases n with
  | marker k => exact sealTag fit ok
  | barrier =>
    rintro ⟨i,name,gap⟩
    have someGap : (ResultPorts.owners fields).any s.possible.contains :=
      List.any_eq_true.mpr ⟨i,name,List.contains_iff_mem.mpr (fit.possible gap)⟩
    simp only [tagSafe,endSafe,someGap,Bool.not_true,Bool.false_or,Option.any_eq_true] at ok
    obtain ⟨⟨id,ty⟩,last,plain⟩ := ok
    obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨pre,id,ty,eq,by simpa using plain⟩

private theorem elementTag {b n e label} (fit : Fits s f) (ok : tagSafe b n s (.elements e label))
    (ran : elements f e label = .ok g) : TagElements b n f g e := by
  cases e <;> first | trivial | contradiction | skip
  case append =>
    intro owned gap
    simp [tagSafe,owned,fit.possible gap] at ok
  case take =>
    rintro rfl
    simpa [tagSafe] using ok
  case swapLast =>
    cases n with
    | barrier => simp [tagSafe] at ok
    | marker n =>
      simp [tagSafe] at ok
      obtain ⟨loan,rfl⟩ := ok
      intro j live head
      simp only [Rule.valid,tagRegion,width] at head ⊢
      exact BufferProof.loan_swap loan ran live head

def StoredStep (table : Table) (f g : Frame) : Op → Prop
  | .invoke .. => True
  | op@(.openCell _ fs _) =>
    Trees table.bound g table.rule ∧ g.vacant ⊆ f.vacant ++ extracted table op ∧
      ∀ n, table.tag = some n → TagOutput table.bound n f g fs
  | op@(.elements ..) =>
    Trees table.bound g table.rule ∧ g.vacant ⊆ f.vacant ++ extracted table op
  | _ => Trees table.bound g table.rule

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
    change Trees table.bound g table.rule
    cases tag : table.rule
    · exact out
    have before := h.2
    rw [tag] at before tagOk
    exact out.withTags (before.tags.sealed (sealRule (x := box) h.1 tagOk) tr)
  case openCell box fields slots =>
    simp only [step,executeOp,bind_pure] at ok
    have tr := AggregateSafety.opened bound ok
    obtain ⟨out,gaps⟩ := h.2.base.opened tr
    refine ⟨?_,gaps,?_⟩
    · cases tag : table.rule
      · exact out
      have before := h.2
      rw [tag] at before
      exact out.withTags (before.tags.opened tr).1
    · intro n tag
      have marker : table.rule = some (.marker n) := by
        cases eq : table.rule with
        | none => simp [Table.tag,eq] at tag
        | some r =>
          cases r <;> simp [Table.tag,eq,Rule.tag] at tag
          rw [tag]
      have before := h.2
      rw [marker] at before
      exact (before.tags.opened tr).2 n rfl
  case elements =>
    simp only [StoredStep]
    simp only [step,executeOp,bind_pure] at ok
    have tr := BufferProof.effect bound ok
    obtain ⟨out,v⟩ := h.2.base.elements (append_safe h.1 widthOk) tr
    cases tag : table.rule
    · exact ⟨out,expose (table := table) v tr ok (by simp [tag])⟩
    have before := h.2
    rw [tag] at before tagOk
    obtain ⟨tags,live⟩ := before.tags.elements (append_safe h.1 widthOk) (elementTag h.1 tagOk ok) tr
    exact ⟨out.withTags tags,expose (table := table) v tr ok fun eq => live (Option.some.inj (tag.symm.trans eq))⟩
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
