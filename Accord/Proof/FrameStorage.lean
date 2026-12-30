import Accord.Proof.FrameMemory

/-! 容器中的对象不占当前帧的独立物理槽。移入撤去原槽，
    取出才重新安装。这里只追踪扫描范围、宿主和腾空历史。 -/
namespace Accord.Run.Tracked
open SHITalgebra Physical
variable {a f g : Frame}

theorem field {slot root id part} (h : Tracked a f)
    (ok : sealField f slot root id = .ok (part,g)) : Tracked a g := by
  unfold sealField at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  rename_i data _ _
  cases rest
  exact h.retireSlot (x := id) (s := s) (by simp [data]) rfl rfl rfl rfl rfl rfl

theorem packCell {root fields} (h : Tracked a f) (ok : sealCell f root fields = .ok g) :
    Tracked a g := by
  unfold sealCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  suffices tracked : Tracked a b from tracked.same rfl rfl rfl rfl rfl
  refine fold_ok (fun z : Frame × Array Stored => Tracked a z.1) h fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · cases one; exact hb
    · contradiction
  split at one
  · cases one; exact hb.same rfl rfl rfl rfl rfl
  obtain ⟨⟨_,u⟩,part,eq⟩ := bind_ok one
  cases eq
  exact hb.field part

theorem unpackCell {root fields} (h : Tracked a f) (ok : openCell f root fields = .ok g) :
    Tracked a g := by
  unfold openCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  refine fold_ok (fun z : Frame × Subarray Stored => Tracked a z.1)
    (h.same rfl rfl rfl rfl rfl) fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  repeat' first | contradiction | split at one
  all_goals
    cases one
    first | exact hb | exact hb.same rfl rfl rfl rfl rfl | skip
  all_goals
    rename_i step _
    simp [Heap.step,(first_free b (hb.data _ (Nat.le_refl _))).1] at step
    cases step
    exact hb.install (x := id) (s := freeSlot b) rfl rfl rfl rfl rfl rfl

theorem elements {op l} (h : Tracked a f) (ok : Run.elements f op l = .ok g) :
    Tracked a g := by
  unfold Run.elements at ok
  split at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,_,rest⟩ := bind_ok ok
  clear ok
  cases op <;> dsimp only at rest
  all_goals repeat' first | contradiction | (cases rest; exact h.same rfl rfl rfl rfl rfl) | split at rest

  all_goals
    obtain ⟨b,one,eq⟩ := bind_ok rest
    try dsimp only at eq
    repeat' first | contradiction | split at eq
    all_goals try (cases eq; exact h.same rfl rfl rfl rfl rfl)
  · have hb : Tracked a b := by
      refine packCell ?_ one
      exact h.same rfl rfl rfl rfl rfl
    cases bs : b.trees[s]? with
    | none => rw [bs] at eq; contradiction
    | some xs =>
      rw [bs] at eq
      obtain ⟨_|⟨x,_|tail⟩⟩ := xs
      · contradiction
      · cases eq; exact hb.same rfl rfl rfl rfl rfl
      · contradiction
  all_goals
    have hb : Tracked a b := by
      refine unpackCell ?_ one
      exact h.same rfl rfl rfl rfl rfl
    cases eq; exact hb.same rfl rfl rfl rfl rfl

theorem storage {op} (h : Tracked a f) (ok : storageOp f op = .ok g) :
    Tracked a g := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    exact h.same rfl rfl rfl rfl rfl
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  clear ok
  rw [pop_shape one] at rest
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; exact h.same rfl rfl rfl rfl rfl)
    | split at rest
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | rw [popInt_shape step] at k; dsimp only at k; revert k; intro rest
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; exact h.same rfl rfl rfl rfl rfl)

end Accord.Run.Tracked
