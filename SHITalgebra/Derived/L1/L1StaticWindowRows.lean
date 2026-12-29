import SHITalgebra.Derived.L1.L1StaticWindow

/-! 追踪取末元产生的那一行。清理临时前缀时，它仍保留创建时的元素契约。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece)
open E.Capability (Key)

variable {l : RecGrow.Layout} {p : Policy} {w v i j : World} {xs ys : List Instr}
  {q r : Piece} {s : Slot}

-- 忽略两轮检查之间插入的授权请求，只记录实际的表变换。
def Rows (p : Policy) (l : RecGrow.Layout) (w : World) : List Instr → World → Prop
  | [], v => v = w
  | op :: rest, v => ∃ u k, (elementAction l.box l.base op).run p w = some (u,k) ∧ Rows p l u rest v

private theorem inferred_step {op : Instr} {k : Option Key} {js : Candidates}
    (h : Tracks .infer [i] ((elementAction l.box l.base op).emit k) js r) :
    ∃ j z, js = [j] ∧ (elementAction l.box l.base op).run .infer i = some (j,z) := by
  suffices base : ∀ {u}, Tracks .infer [i] (.block [op]) js u →
      ∃ j z, js = [j] ∧ (elementAction l.box l.base op).run .infer i = some (j,z) by
    have plain : (elementAction l.box l.base op).emit none = Piece.block [op] := by cases op <;> rfl
    cases k with
    | none => rw [plain] at h; exact base h
    | some key =>
      obtain ⟨_,_,_,a,b,_⟩ := tracks_seq.mp h
      have req : Tracks .infer [i] (.stmt (.invoke key)) [i] ((Action.request key).emit none) :=
        ⟨.atom (.request key),rfl,single rfl⟩
      cases (a.unique req).1
      exact base (by rw [← plain]; exact b)
  rintro u ⟨_,parsed,hit⟩
  cases parsed
  change walk .infer [i] (.atom (.op op)) = _ at hit
  cases ran : (Action.op op).run .infer i with
  | none => simp [walk,across,ran] at hit
  | some res =>
    obtain ⟨j,z⟩ := res
    cases (single ran).symm.trans hit
    exact ⟨j,z,rfl,by cases op <;> exact ran⟩

theorem rows_of_walk (first : walk p [w] (elementOps l.box l.base xs) = some ([v],q))
    (second : Tracks .infer [i] q [j] r) : Rows p l w xs v ∧ Rows .infer l i xs j := by
  induction xs generalizing w i q r with
  | nil =>
    have id : walk p [w] (.atom .skip) = some ([w],Action.skip.emit none) := single rfl
    cases id.symm.trans first
    have nxt : Tracks .infer [i] (Action.skip.emit none) [i] (Action.skip.emit none) :=
      ⟨.atom .skip,rfl,single rfl⟩
    cases (second.unique nxt).1
    exact ⟨rfl,rfl⟩
  | cons op xs ih =>
    rw [elementOps,walk] at first
    obtain ⟨⟨_,_⟩,a,more⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨⟨_,_⟩,b,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases hit : (elementAction l.box l.base op).run p w with
    | none => simp [walk,across,hit] at a
    | some z =>
      obtain ⟨u,k⟩ := z
      cases (single hit).symm.trans a
      obtain ⟨_,_,_,h,next,_⟩ := tracks_seq.mp second
      obtain ⟨m,_,rfl,step⟩ := inferred_step h
      obtain ⟨left,right⟩ := ih b next
      exact ⟨⟨_,_,hit,left⟩,⟨_,_,step,right⟩⟩

private theorem Rows.suffix (h : Rows p l w (xs ++ ys) v) : ∃ u, Rows p l u ys v := by
  induction xs generalizing w with
  | nil => exact ⟨_,h⟩
  | cons op xs ih =>
    obtain ⟨_,_,_,rest⟩ := h
    exact ih rest

private theorem Rows.frees {ns : List Name} {head : Row}
    (h : Rows p l (head :: w) (ns.map Instr.free) v)
    (safe : head.owner ∉ ns) (unique : ∀ z ∈ w, z.slot ≠ head.slot) :
    ∃ tail, v = head :: tail ∧ ∀ z ∈ tail, z.slot ≠ head.slot := by
  induction ns generalizing w with
  | nil => exact ⟨w,h,unique⟩
  | cons n ns ih =>
    obtain ⟨_,_,hit,rest⟩ := h
    obtain ⟨_,_,rfl,_⟩ := (free_iff (p := p)).mp hit
    simp only [List.mem_cons,not_or] at safe
    rw [List.filter_cons_of_pos (by simp [safe.1])] at rest
    exact ih rest safe.2 fun z m => unique z (List.mem_filter.mp m).1

private theorem renamed {x y : Name} (h : ∀ z ∈ w, z.slot ≠ s) :
    ∀ z ∈ w.map (rename x y), z.slot ≠ s := by
  intro z m
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  unfold rename; split <;> exact h a mem

-- 成功臂最后一次创建在保留槽 s，随后的两次移动和局部清理不能换掉它。
theorem Rows.taken {vs : List Nat} {value : Nat} {info : Info}
    (h : Rows p l w (TakeLast.code (UnifiedContainer.take l s) (.last vs value)) v)
    (low : l.box < l.base) (key : p.elementInfo l.box l.base l.box s = some info) :
    ∃ tail, v = ⟨l.box,s,info,info.layout⟩ :: tail ∧ ∀ z ∈ tail, z.slot ≠ s := by
  rw [TakeLast.code,List.map_append,List.append_assoc] at h
  obtain ⟨u,rest⟩ := h.suffix
  obtain ⟨_,_,hit,rest⟩ := rest
  change register u l.box s (p.elementInfo l.box l.base l.box s) = _ at hit
  rw [key] at hit
  obtain ⟨_,gate,rest'⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,eq,rest'⟩ := Option.bind_eq_some_iff.mp rest'
  cases eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest'
  cases eq
  have unique : ∀ z ∈ u, z.slot ≠ s := by
    intro z m eq
    have clash : u.any (fun a => a.slot == s) = true :=
      List.any_eq_true.mpr ⟨z,m,by simp [eq]⟩
    simp [guard,clash] at gate
  obtain ⟨_,_,one,rest⟩ := rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp one
  cases eq
  obtain ⟨_,_,two,rest⟩ := rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp two
  cases eq
  let top := l.base + vs.length
  change Rows p l (((⟨l.box,s,info,info.layout⟩ :: u).map (rename l.box top)).map
    (rename top l.box)) ((Dynamic.names l.base vs.length).map Instr.free) v at rest
  rw [List.map_cons,List.map_cons] at rest
  have shift (x y : Name) :
      rename x y ⟨x,s,info,info.layout⟩ = ⟨y,s,info,info.layout⟩ := by simp [rename]
  rw [shift,shift] at rest
  apply rest.frees _ (renamed (renamed unique))
  simp [Dynamic.names]
  exact fun x _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le low (Nat.le_add_right _ x))

end SHITalgebra.L1.Metadata.Static.Physical
