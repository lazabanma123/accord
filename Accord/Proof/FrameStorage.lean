import Accord.Proof.FrameMemory

/-! 容器中的对象不占当前帧的独立物理槽。移入撤去原槽，
    取出才重新安装。同时保持每棵子树都附着在活槽上。 -/
namespace Accord.Run.Tracked
open SHITalgebra Physical
variable {a f g : Frame}

private def AtSlot (a f : Frame) (s : Nat) : Prop := Tracked a f ∧ (f.heap.data s).isSome

private theorem field {slot root id part} (h : AtSlot a f slot)
    (ok : sealField f slot root id = .ok (part,g)) : AtSlot a g slot := by
  unfold sealField at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  rename_i data _ _
  cases rest
  refine ⟨h.1.retireSlot (x := id) (s := s) (by simp [data]) rfl rfl rfl rfl ?_ rfl rfl,?_⟩
  · intro i; simp [Std.HashMap.getElem?_erase]
  · have ne : slot ≠ s := by rintro rfl; simp_all
    simpa [put,ne] using h.2

private theorem packRoot {root fields} (h : Tracked a f) (ok : sealCell f root fields = .ok g) :
    ∃ s, liveSlot f root = .ok s ∧ AtSlot a g s := by
  unfold sealCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  refine ⟨s,src,?_⟩
  suffices hb : AtSlot a b s from
    ⟨hb.1.changeTrees (hb.1.attached.insert hb.2 parts) rfl rfl rfl rfl rfl,hb.2⟩
  refine fold_ok (fun z : Frame × Array Stored => AtSlot a z.1 s)
    ⟨h,(live_ok src).2⟩ fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · cases one; exact hb
    · contradiction
  split at one
  · cases one; exact ⟨hb.1.same rfl rfl rfl rfl rfl rfl,hb.2⟩
  obtain ⟨⟨_,u⟩,part,eq⟩ := bind_ok one
  cases eq
  exact field hb part

theorem packCell {root fields} (h : Tracked a f) (ok : sealCell f root fields = .ok g) :
    Tracked a g := by
  obtain ⟨_,_,hb⟩ := packRoot h ok
  exact hb.1

private theorem unpackRoot {root fields} (h : Tracked a f) (ok : openCell f root fields = .ok g) :
    ∃ s, liveSlot f root = .ok s ∧ AtSlot a g s := by
  unfold openCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  refine ⟨s,src,?_⟩
  refine fold_ok (fun z : Frame × Subarray Stored => AtSlot a z.1 s)
    ⟨h.changeTrees (h.attached.erase s) rfl rfl rfl rfl rfl,(live_ok src).2⟩ fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  repeat' first | contradiction | split at one
  all_goals
    cases one
    first | exact hb | exact ⟨hb.1.same rfl rfl rfl rfl rfl rfl,hb.2⟩ | skip
  all_goals
    rename_i step _
    have free := (first_free b (hb.1.data _ (Nat.le_refl _))).1
    simp [Heap.step,free] at step
    cases step
    refine ⟨hb.1.install (x := id) (s := freeSlot b) rfl rfl rfl ?_ rfl rfl rfl,?_⟩
    · intro i ne
      first | rfl | simp [ForInStep.value,Std.HashMap.getElem?_insert,Ne.symm ne]
    · have alive := hb.2
      have ne : s ≠ freeSlot b := by
        rintro rfl
        simp [free] at alive
      simpa [ForInStep.value,put,ne] using alive

theorem unpackCell {root fields} (h : Tracked a f) (ok : openCell f root fields = .ok g) :
    Tracked a g := by
  obtain ⟨_,_,hb⟩ := unpackRoot h ok
  exact hb.1

theorem elements {op l} (h : Tracked a f) (ok : Run.elements f op l = .ok g) :
    Tracked a g := by
  unfold Run.elements at ok
  split at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,src,rest⟩ := bind_ok ok
  have alive := (live_ok src).2
  clear ok
  cases op <;> dsimp only at rest
  all_goals repeat' first
    | contradiction
    | (cases rest; exact h.same rfl rfl rfl rfl rfl rfl)
    | (cases rest; exact h.changeTrees (h.attached.insert alive _) rfl rfl rfl rfl rfl)
    | split at rest
  all_goals
    obtain ⟨b,one,eq⟩ := bind_ok rest
    try dsimp only at eq
    repeat' first | contradiction | split at eq
    all_goals try
      cases eq
      exact h.changeTrees ((h.attached.erase s).insert (live_ok one).2 _) rfl rfl rfl rfl rfl
  · obtain ⟨i,atRoot,hb⟩ := packRoot (f := {f with trees := f.trees.erase s})
      (h.changeTrees (h.attached.erase s) rfl rfl rfl rfl rfl) one
    have : i = s := Except.ok.inj (atRoot.symm.trans src)
    subst i
    cases bs : b.trees[s]? with
    | none => rw [bs] at eq; contradiction
    | some xs =>
      rw [bs] at eq
      obtain ⟨_|⟨x,_|tail⟩⟩ := xs
      · contradiction
      · cases eq; exact hb.1.changeTrees (hb.1.attached.insert hb.2 _) rfl rfl rfl rfl rfl
      · contradiction
  all_goals
    obtain ⟨i,atRoot,hb⟩ := unpackRoot (f := {f with trees := f.trees.insert s _})
      (h.changeTrees (h.attached.insert alive _) rfl rfl rfl rfl rfl) one
    have : i = s := Except.ok.inj (atRoot.symm.trans src)
    subst i
    cases eq
    first
    | exact hb.1.same rfl rfl rfl rfl rfl rfl
    | exact hb.1.changeTrees (hb.1.attached.insert hb.2 _) rfl rfl rfl rfl rfl

theorem storage_access {op} (h : Tracked a f) (ok : storageOp f op = .ok g) :
    Tracked a g ∧ NameBalance.Steps f g [] ∧
      (∀ ⦃ms⦄, Access.Valid ms f → Access.Keeps ms f g) := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl,fun _ hv => hv.same rfl rfl rfl rfl⟩
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  clear ok
  rw [pop_shape one] at rest
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl,fun _ hv => hv.same rfl rfl rfl rfl⟩)
    | split at rest
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | rw [popInt_shape step] at k; dsimp only at k; revert k; intro rest
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl,fun _ hv => hv.same rfl rfl rfl rfl⟩)

theorem storage_exact {op} (h : Tracked a f) (ok : storageOp f op = .ok g) :
    Tracked a g ∧ NameBalance.Steps f g [] :=
  let k := h.storage_access ok
  ⟨k.1,k.2.1⟩

theorem storage {op} (h : Tracked a f) (ok : storageOp f op = .ok g) :
    Tracked a g := (h.storage_exact ok).1

end Accord.Run.Tracked
