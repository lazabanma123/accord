import Accord.Proof.Origin

/-! 闭包经过拥有字段和缓冲区，来源条件随实际保存的值一起传递。
    只跟踪构造位置，不要求容器区分标量和函数类型。 -/
namespace Accord.Run.Origin
open Physical
variable {ps : Array Procedure} {f g : Frame} {xs : Array Stored} {v : Stored}

theorem Parts.pop (h : Parts ps xs) : Parts ps xs.pop := by
  intro x m
  obtain ⟨i,atI⟩ := Array.mem_iff_getElem?.mp m
  rw [Array.getElem?_pop] at atI
  split at atI
  · exact h _ (Array.mem_of_getElem? atI)
  · contradiction

theorem Parts.last (h : Parts ps xs) (endAt : xs.back? = some v) : Safe ps v := by
  obtain ⟨ys,rfl⟩ := Array.back?_eq_some_iff.mp endAt
  exact h _ (by simp)

theorem Parts.swapped (h : Parts ps xs) (i j : Nat) : Parts ps (xs.swapIfInBounds i j) := by
  intro x mem
  obtain ⟨k,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [Array.getElem_swapIfInBounds]
  split
  · exact h _ (Array.mem_of_getElem rfl)
  split <;> exact h _ (Array.mem_of_getElem rfl)

theorem Parts.set (h : Parts ps xs) {i} (bound : i < xs.size) (one : Safe ps v) :
    Parts ps (xs.set i v bound) := by
  intro x mem
  obtain ⟨k,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [Array.getElem_set]
  split
  · exact one
  · exact h _ (Array.mem_of_getElem rfl)

private theorem advance {a b : Subarray Stored} (h : Parts ps a.array)
    (eq : Std.Stream.next? a = some (v,b)) : Safe ps v ∧ Parts ps b.array := by
  simp only [Std.Stream.next?] at eq
  split at eq
  · cases eq; exact ⟨h _ (Array.mem_of_getElem rfl),h⟩
  · contradiction

namespace Sourced

private theorem field {slot root id} (h : Sourced ps f)
    (ok : sealField f slot root id = .ok (v,g)) : Sourced ps g ∧ Safe ps v := by
  unfold sealField at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  cases rest
  exact ⟨⟨h.stack,h.vars,h.result,h.trees.erase s⟩,
    .owned (fun x mem => h.trees.fetch s x (by simpa using mem))⟩

theorem packed {root fields} (h : Sourced ps f) (ok : sealCell f root fields = .ok g) :
    Sourced ps g := by
  unfold sealCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  suffices hb : Sourced ps b ∧ Parts ps parts from
    ⟨hb.1.stack,hb.1.vars,hb.1.result,hb.1.trees.insert s hb.2⟩
  refine fold_ok (fun z : Frame × Array Stored => Sourced ps z.1 ∧ Parts ps z.2)
    ⟨h,by intro _ mem; simp at mem⟩ fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · rename_i val atI
      cases one
      exact ⟨hb.1,hb.2.push (.value (hb.1.vars atI))⟩
    · contradiction
  split at one
  · cases one; exact ⟨hb.1.same rfl rfl rfl rfl,hb.2.push .vacant⟩
  obtain ⟨⟨_,_⟩,part,eq⟩ := bind_ok one
  cases eq
  obtain ⟨kept,safe⟩ := field hb.1 part
  exact ⟨kept,hb.2.push safe⟩

theorem unpack {root fields} (h : Sourced ps f) (ok : openCell f root fields = .ok g) :
    Sourced ps g := by
  unfold openCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  case h_2 => contradiction
  rename_i arr atS
  split at rest
  all_goals try contradiction
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  suffices hb : Sourced ps b ∧ Parts ps parts.array from hb.1
  refine fold_ok (fun z : Frame × Subarray Stored => Sourced ps z.1 ∧ Parts ps z.2.array)
    ?_ fold ?_
  · refine ⟨⟨h.stack,h.vars,h.result,h.trees.erase s⟩,?_⟩
    change Parts ps arr.toSubarray.array
    simpa [Array.toSubarray,Subarray.array] using h.trees atS
  rintro ⟨id,ty⟩ _ ⟨b,xs⟩ hb t one
  dsimp only at one
  split at one
  · cases one; exact hb
  rename_i part tail step
  obtain ⟨valid,more⟩ := advance hb.2 step
  cases valid <;> try dsimp only at one
  all_goals repeat' first | contradiction | split at one
  all_goals
    cases one
    first
    | exact ⟨hb.1.same rfl rfl rfl rfl,more⟩
    | exact ⟨⟨hb.1.stack,hb.1.vars.insert (by assumption),hb.1.result,hb.1.trees⟩,more⟩
    | refine ⟨⟨hb.1.stack,hb.1.vars,hb.1.result,hb.1.trees.insert _ ?_⟩,more⟩
      intro x mem
      simp only [List.mem_toArray] at mem
      exact (by assumption : ∀ x ∈ _, Safe ps x) x mem

theorem elements {op l} (h : Sourced ps f) (ok : Run.elements f op l = .ok g) :
    Sourced ps g := by
  unfold Run.elements at ok
  split at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,_,rest⟩ := bind_ok ok
  have xs := h.trees.fetch s
  clear ok
  cases op <;> dsimp only at rest
  case relocate =>
    repeat' first | contradiction | split at rest
    all_goals obtain ⟨t,_,eq⟩ := bind_ok rest
    all_goals repeat' first | contradiction | split at eq
    cases eq
    exact ⟨h.stack,h.vars,h.result,(h.trees.erase s).insert t xs⟩
  case swapLast =>
    repeat' first | contradiction | split at rest
    cases rest
    exact ⟨h.stack,h.vars,h.result,h.trees.insert s (xs.swapped _ _)⟩
  case set =>
    repeat' first | contradiction | split at rest
    rename_i v hit
    cases rest
    exact ⟨h.stack,h.vars,h.result,h.trees.insert s (xs.set _ (.value (h.vars hit)))⟩
  case get =>
    repeat' first | contradiction | split at rest
    rename_i v hit
    cases rest
    have good := xs _ (Array.mem_of_getElem? hit)
    cases good with
    | value hv => exact ⟨h.stack,h.vars.insert hv,h.result,h.trees⟩
  case append =>
    repeat' first | contradiction | split at rest
    obtain ⟨b,one,eq⟩ := bind_ok rest
    have hb := packed (f := {f with trees := f.trees.erase s})
      ⟨h.stack,h.vars,h.result,h.trees.erase s⟩ one
    cases bs : b.trees[s]? with
    | none => rw [bs] at eq; contradiction
    | some arr =>
      rw [bs] at eq
      obtain ⟨_|⟨x,_|tail⟩⟩ := arr
      · contradiction
      · cases eq
        exact ⟨hb.stack,hb.vars,hb.result,hb.trees.insert s (xs.push (hb.trees bs x (by simp)))⟩
      · contradiction
  case take =>
    repeat' first | contradiction | split at rest
    all_goals
      rename_i part hit _
      obtain ⟨b,one,eq⟩ := bind_ok rest
      have hb := unpack (f := {f with trees := f.trees.insert s #[part]})
        ⟨h.stack,h.vars,h.result,h.trees.insert s (by simpa [Parts] using xs.last hit)⟩ one
      cases eq
      first | exact hb.same rfl rfl rfl rfl
            | exact ⟨hb.stack,hb.vars,hb.result,hb.trees.insert s xs.pop⟩

end Sourced
end Accord.Run.Origin
