import Accord.Proof.FrameMemory

/-! 拆装字段时临时表可以改变。只要根和移出的字段都可写，
    不属于它们的受保护槽就在每次折叠前后保持不变。 -/
namespace Accord.Run.Access
open SHITalgebra Physical Lower

variable {ms : List Passing} {a f g r : Frame} {x s : Nat}

/-- 装箱和缓冲区更新在搬运之后改写原根的表项。根的权限在搬运前已检查。 -/
theorem Keeps.edit (k : Keeps ms f g) (w : canWrite ms x) (src : f.env x = some s)
    (env : r.env = g.env) (heap : r.heap = g.heap) (bundle : r.bundle = g.bundle)
    (trees : ∀ i, i ≠ s → r.trees[i]? = g.trees[i]?) : Keeps ms f r := by
  refine ⟨⟨?_,?_,bundle ▸ k.valid.outputs⟩,?_,?_⟩
  · rw [env,heap]; exact k.valid.live
  · rw [env]; exact k.valid.unique
  · rw [env]; exact k.binding
  · intro i p
    obtain ⟨z,c⟩ := k.stable p
    exact ⟨⟨by rw [heap]; exact z.live,by rw [env]; exact z.readonly⟩,
      c.trans ⟨by rw [heap],by rw [heap],trees i (p.ne w src)⟩⟩

theorem writableField {xs : List (Nat × Ty)} {ty} (all : (ResultPorts.owners xs).all (canWrite ms))
    (hit : (x,ty) ∈ xs) (resource : ty.resource) : canWrite ms x :=
  List.all_eq_true.mp all x (List.mem_filterMap.mpr ⟨(x,ty),hit,by simp [resource]⟩)

namespace Valid

theorem children {label} (h : Valid ms f) (w : canWrite ms x)
    (ok : releaseChildren f x label = .ok g) : Keeps ms f g := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f x label
  rw [eq] at ok
  split at ok
  · cases ok
    refine h.untouched rfl h.outputs (fun _ l => l) ?_
    intro i p
    refine ⟨rfl,rfl,?_⟩
    dsimp only
    split
    · rename_i name _
      simp [Std.HashMap.getElem?_erase,Ne.symm (p.ne w name)]
    · rfl
  · contradiction

theorem duplicate {src fromLabel label} (h : Valid ms f) (bound : Tracked a f)
    (w : canWrite ms x) (ok : Run.duplicate f src x fromLabel label = .ok g) :
    Keeps ms f g := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok; exact h.same rfl rfl rfl rfl
  obtain ⟨r,read,create⟩ := bind_ok ok
  obtain ⟨hr,_,step⟩ := bound.memory_access read trivial
  have first := step h trivial
  exact first.trans ((hr.memory_access create trivial).2.2 first.valid w)

private theorem field {slot root part} (h : Valid ms f) (w : canWrite ms x)
    (ok : sealField f slot root x = .ok (part,g)) : Keeps ms f g := by
  unfold sealField at ok
  obtain ⟨s,source,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  cases rest
  exact h.retire w (live_ok source).1 rfl rfl (fun i ne => by simp [put,ne]) rfl
    (fun i ne => by simp [Std.HashMap.getElem?_erase,Ne.symm ne])

theorem packed {root fields} (h : Valid ms f) (w : canWrite ms root)
    (all : (ResultPorts.owners fields).all (canWrite ms))
    (ok : sealCell f root fields = .ok g) : Keeps ms f g := by
  unfold sealCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,_⟩,fold,eq⟩ := bind_ok rest
  cases eq
  suffices hb : Keeps ms f b from hb.edit w (live_ok src).1 rfl rfl rfl
    (fun i ne => by simp [Std.HashMap.getElem?_insert,Ne.symm ne])
  refine fold_ok (fun z : Frame × Array Stored => Keeps ms f z.1)
    (h.same rfl rfl rfl rfl) fold ?_
  rintro ⟨id,ty⟩ mem ⟨b,parts⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · cases one; exact hb
    · contradiction
  rename_i owns
  split at one
  · cases one; exact hb.trans (hb.valid.same rfl rfl rfl rfl)
  obtain ⟨⟨_,_⟩,part,eq⟩ := bind_ok one
  cases eq
  exact hb.trans (hb.valid.field (writableField all mem (by simpa using owns)) part)

theorem unpack {root fields} (h : Valid ms f) (w : canWrite ms root)
    (all : (ResultPorts.owners fields).all (canWrite ms))
    (ok : openCell f root fields = .ok g) : Keeps ms f g := by
  unfold openCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  obtain ⟨⟨b,_⟩,fold,eq⟩ := bind_ok rest
  cases eq
  refine fold_ok (fun z : Frame × Subarray Stored => Keeps ms f z.1) ?_ fold ?_
  · exact h.edit w (live_ok src).1 rfl rfl rfl
      (fun i ne => by simp [Std.HashMap.getElem?_erase,Ne.symm ne])
  rintro ⟨id,ty⟩ mem ⟨b,parts⟩ hb t one
  dsimp only at one
  repeat' first | contradiction | split at one
  all_goals
    cases one
    first | exact hb.trans (hb.valid.same rfl rfl rfl rfl) | skip
  all_goals
    rename_i step _
    cases free : b.heap.data (freeSlot b) <;> simp [Heap.step,free] at step
    cases step
    have write := writableField all mem (by grind)
    refine hb.trans (hb.valid.install (x := id) (s := freeSlot b) write free rfl rfl rfl rfl ?_)
    intro i ne
    first | rfl | simp [ForInStep.value,Std.HashMap.getElem?_insert,Ne.symm ne]

private theorem oneField {ty : Ty} (h : ty.resource = false ∨ canWrite ms x = true) :
    (ResultPorts.owners [(x,ty)]).all (canWrite ms) := by
  rcases h with none | w
  · simp [ResultPorts.owners,none]
  · cases test : ty.resource <;> simp [ResultPorts.owners,test,w]

theorem elements {op l} (h : Valid ms f) (access : respects ms [] (.elements op l))
    (ok : Run.elements f op l = .ok g) : Keeps ms f g := by
  unfold Run.elements at ok
  split at ok
  rename_i block offset what
  split at ok
  all_goals try contradiction
  obtain ⟨i,src,rest⟩ := bind_ok ok
  have atBlock := (live_ok src).1
  clear ok
  cases op <;> dsimp only at rest what <;> cases what <;> simp [respects] at access
  case relocate.refl =>
    split at rest
    all_goals try contradiction
    obtain ⟨t,dst,eq⟩ := bind_ok rest
    repeat' first | contradiction | split at eq
    cases eq
    refine h.untouched rfl h.outputs (fun _ l => l) ?_
    intro j p
    refine ⟨rfl,rfl,?_⟩
    simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,
      Ne.symm (p.ne access.1 atBlock),Ne.symm (p.ne access.2 (live_ok dst).1)]
  case get.refl =>
    repeat' first | contradiction | split at rest
    cases rest; exact h.same rfl rfl rfl rfl
  case set.refl | swapLast.refl =>
    repeat' first | contradiction | split at rest
    cases rest
    exact h.edit access atBlock rfl rfl rfl
      (fun _ ne => by simp [Std.HashMap.getElem?_insert,Ne.symm ne])
  case append.refl =>
    repeat' first | contradiction | split at rest
    obtain ⟨b,one,eq⟩ := bind_ok rest
    have start := h.edit (g := {f with trees := f.trees.erase i}) access.1 atBlock rfl rfl rfl
      (fun _ ne => by simp [Std.HashMap.getElem?_erase,Ne.symm ne])
    have hb := start.trans (start.valid.packed access.1 (oneField access.2) one)
    cases bs : b.trees[i]? with
    | none => rw [bs] at eq; contradiction
    | some xs =>
      rw [bs] at eq
      obtain ⟨_|⟨_,_|_⟩⟩ := xs
      · contradiction
      · cases eq
        exact hb.edit access.1 atBlock rfl rfl rfl
          (fun _ ne => by simp [Std.HashMap.getElem?_insert,Ne.symm ne])
      · contradiction
  case take.refl =>
    repeat' first | contradiction | split at rest
    all_goals
      rename_i part _ _ _
      obtain ⟨b,one,eq⟩ := bind_ok rest
      have start := h.edit (g := {f with trees := f.trees.insert i #[part]}) access.1 atBlock rfl rfl rfl
        (fun _ ne => by simp [Std.HashMap.getElem?_insert,Ne.symm ne])
      have hb := start.trans (start.valid.unpack access.1 (oneField access.2) one)
      cases eq
      exact hb.edit access.1 atBlock rfl rfl rfl
        (fun _ ne => by first | rfl | simp [Std.HashMap.getElem?_insert,Ne.symm ne])

end Valid
end Accord.Run.Access
