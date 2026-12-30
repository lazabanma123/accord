import Accord.Proof.ActiveStack

/-! 从解释器原有的操作结论取得写集和可能新增的空列。
    普通指令不能凭空改变既有的返回行。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry FrameInputs Acceptance Activation

variable {s : State} {root f g : Frame} {op : Op} {ps : Array Procedure}
    {d : Nat} {sub : ChildProof} {xs ys : List Nat}

private theorem inherit_mono (x y : Nat) (sub : xs ⊆ ys) :
    inheritFrom xs x y ⊆ inheritFrom ys x y := by
  simp only [inheritFrom,List.contains_iff_mem]
  split
  · rename_i h
    simp [sub h]
  simp

theorem added_mono (op : Op) (inc : xs ⊆ ys) :
    added xs op ⊆ added ys op := by
  cases op
  case' mem i _ => cases i
  case' elements e _ => cases e
  all_goals first | exact List.Subset.refl _ | exact inherit_mono _ _ inc

private theorem fresh_row (h : Fits s f) {fields : Fields}
    (ok : step ps d f (.gather fields) = .ok g) :
    Exports g (rowsAfter s (.gather fields)) := by
  simp only [step,executeOp] at ok
  cases ok
  obtain ⟨c,hit,known,sub⟩ := h.cases
  have allKnown : Knows f (s.facts ++ c.facts) := fun _ _ m =>
    (List.mem_append.mp m).elim (fun w => h.certain w) (fun w => known w)
  refine ⟨_,List.mem_map.mpr ⟨c,hit,rfl⟩,?_⟩
  simp only [Encodes,Option.getD_some]
  exact (encode (s := s) (c := c) allKnown sub fields).restrict (fun _ => rfl) (List.Subset.refl _)

theorem advance_row (h : Fits s f) (bound : Tracked root f)
    (post : Returns ps d sub) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : Exports g (rowsAfter s op) := by
  by_cases field : ∃ fields, op = .gather fields
  · obtain ⟨_,rfl⟩ := field; exact fresh_row h ok
  have eq : rowsAfter s op =
      if retain op && (touched op).isEmpty && (added s.possible op).isEmpty then s.exports else [none] := by
    cases op <;> first | rfl | simp at field
  rw [eq]
  split
  · rename_i valid
    simp only [Bool.and_eq_true,List.isEmpty_iff] at valid
    obtain ⟨⟨plain,untouched⟩,clean⟩ := valid
    have same : bundleAfter f op = f.bundle := by cases op <;> first | rfl | contradiction
    have state := completed bound route ok
    have change := state.changes
    rw [untouched] at change
    refine Exports.restrict h.exportRow (fun k => change.stable (by simp)) ?_ ((state.ifPost post).bundle.trans same)
    intro x mem
    exact (change.vacant mem).resolve_right (fun bad =>
      List.not_mem_nil (clean ▸ added_mono op h.possible bad))
  exact .unknown

private theorem distribute (op : Op) (xs ys : List Nat) :
    added (xs ++ ys) op ⊆ added xs op ++ relay ys op := by
  cases op
  case' mem i _ => cases i
  case' elements e _ => cases e
  all_goals
    try exact fun _ m => List.mem_append_left _ m
  all_goals
    intro i m
    simp only [added,relay,moved,inheritFrom,List.contains_iff_mem,List.mem_append] at *
    grind

theorem regular_step (h : Fits s f) (bound : Tracked root f) (post : Returns ps d sub)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) :
    Fits (regular s op) g := by
  obtain ⟨c,hit,known,sub⟩ := h.cases
  have effect := (completed bound route ok).changes
  refine ⟨advance_facts h ok effect,?_,advance_mark h.stack ok,advance_row h bound post route ok,updated_reads h.reads ok⟩
  refine ⟨_,List.mem_map.mpr ⟨c,hit,rfl⟩,copied known h.stack ok effect,?_⟩
  intro i m
  rcases effect.vacant m with old|new
  · rcases List.mem_append.mp (sub old) with head|tail
    · exact List.mem_append_left _ (List.mem_append_right _ head)
    exact List.mem_append_right _ (List.mem_append_right _ tail)
  rcases List.mem_append.mp (distribute op s.holes c.holes (added_mono op sub new)) with head|tail
  · exact List.mem_append_left _ (List.mem_append_left _ head)
  exact List.mem_append_right _ (List.mem_append_left _ tail)

end Accord.Active
