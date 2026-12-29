import SHITalgebra.Derived.Storage.ParentRows
import SHITalgebra.Core.Storage.Partition

/-! 无在途借用、只含普通字节的消费式二分实验。分配槽在所有段退出前禁止复用。
逐地址投影只用于证明。每个投影各有一张名字表，槽号表示该字节来自哪一次分配。 -/
namespace SHITalgebra.Owner.OwnedParts
open Storage (Block)
open Storage.Partition (left right)

structure Part where
  origin : Slot
  block : Block
  deriving DecidableEq, Repr

abbrev Parts := Name → Option Part

def cut (e : Parts) (x l r : Name) (k : Nat) : Option Parts := do
  let p ← e x
  guard (e l = none ∧ e r = none ∧ l ≠ r ∧ 0 < k ∧ k < p.block.size)
  return put (put (put e x none) l (some ⟨p.origin, left p.block k⟩))
    r (some ⟨p.origin, right p.block k⟩)

def merge (e : Parts) (l r x : Name) : Option Parts := do
  let a ← e l
  let b ← e r
  guard (e x = none ∧ l ≠ r ∧ a.origin = b.origin ∧ a.block.backing = b.block.backing ∧
    a.block.base + a.block.size = b.block.base ∧ 0 < a.block.size ∧ 0 < b.block.size)
  return put (put (put e l none) r none) x
    (some ⟨a.origin, {a.block with size := a.block.size + b.block.size}⟩)

-- 消耗一个段的名字。这里不撤销底层存储。
def dropPart (e : Parts) (x : Name) : Option Parts := do
  let _ ← e x
  return put e x none

def byteEnv (e : Parts) (i : Nat) : Env := fun x => do
  let p ← e x
  if p.block.base ≤ i ∧ i < p.block.base + p.block.size then some p.origin else none

variable {e f : Parts} {x l r : Name} {k i : Nat} {p : Part}

private theorem cut_eq (src : e x = some p) :
    cut e x l r k = some f ↔
    e l = none ∧ e r = none ∧ l ≠ r ∧ 0 < k ∧ k < p.block.size ∧
      put (put (put e x none) l (some ⟨p.origin, left p.block k⟩))
        r (some ⟨p.origin, right p.block k⟩) = f := by
  simp [cut, src, guard, failure, Option.bind_eq_some_iff, and_assoc]

theorem cut_merge (pass : cut e x l r k = some f) : merge f l r x = some e := by
  cases src : e x with
  | none => simp [cut, src] at pass
  | some a =>
    obtain ⟨hl, hr, ne, pos, fit, rfl⟩ := (cut_eq src).mp pass
    have xl : x ≠ l := by grind
    have xr : x ≠ r := by grind
    simp [merge, put, ne, xl, xr, left, right, pos, Nat.sub_pos_of_lt fit,
      Nat.add_sub_of_le (Nat.le_of_lt fit), guard]
    funext z
    simp only [put]
    rcases a with ⟨_,⟨_,_,_⟩⟩
    grind

theorem merge_cut (pass : merge e l r x = some f) :
    ∃ k, cut f x l r k = some e := by
  cases hl : e l with
  | none => simp [merge, hl] at pass
  | some a =>
    cases hr : e r with
    | none => simp [merge, hl, hr] at pass
    | some b =>
      simp [merge, hl, hr, guard, failure, Option.bind_eq_some_iff] at pass
      obtain ⟨⟨hx, ne, slot, same, adj, pa, pb⟩, rfl⟩ := pass
      have lx : l ≠ x := by grind
      have rx : r ≠ x := by grind
      refine ⟨a.block.size, ?_⟩
      simp [cut, put, ne, lx, rx, left, right, pa, Nat.pos_of_ne_zero pb, guard]
      funext z
      simp only [put]
      rcases a with ⟨_,⟨_,_,_⟩⟩
      rcases b with ⟨_,⟨_,_,_⟩⟩
      grind

-- 每个地址上只需要一次原有 Move 或无操作，且不产生槽位指令。
def Moves (before after : Env) (x y : Name) : Prop :=
  resolve before (.move x y) = some (after, [])

private theorem Moves.spec {a b : Env} (h : Moves a b x l) :
    (∃ s, a x = some s) ∧ a l = none ∧ transfer a x l = b := by
  unfold Moves at h
  obtain ⟨⟨s, src⟩, dst⟩ := (move_iff a x l).mp (by simp [h])
  exact ⟨⟨s,src⟩,dst,by simpa [resolve, src, dst] using h⟩

theorem Moves.reverse {a b : Env} (h : Moves a b x l) : Moves b a l x := by
  obtain ⟨⟨s,src⟩,dst,rfl⟩ := h.spec
  have ne : x ≠ l := by grind
  simp [Moves, resolve, transfer, swap, src, dst, Ne.symm ne]
  funext z
  simp only [transfer, swap]
  grind

theorem cut_byte (src : e x = some p) (pass : cut e x l r k = some f) (i : Nat) :
    if p.block.base ≤ i ∧ i < p.block.base + p.block.size then
      Moves (byteEnv e i) (byteEnv f i) x (if i < p.block.base + k then l else r)
    else byteEnv e i = byteEnv f i := by
  obtain ⟨hl, hr, ne, pos, fit, rfl⟩ := (cut_eq src).mp pass
  have xl : x ≠ l := by grind
  have xr : x ≠ r := by grind
  split
  · rename_i inside
    split <;> simp [Moves, resolve, byteEnv, src, hl, hr, inside] <;>
      funext z <;>
      by_cases zx : z = x <;> by_cases zl : z = l <;> by_cases zr : z = r <;>
        simp [transfer, swap, byteEnv, put, zx, zl, zr, hl, hr, left, right] <;> grind
  · funext z
    by_cases zx : z = x <;> by_cases zl : z = l <;> by_cases zr : z = r <;>
      simp [byteEnv, put, zx, zl, zr, src, hl, hr, left, right] <;> grind

theorem merge_byte (pass : merge e l r x = some f) (i : Nat) :
    byteEnv e i = byteEnv f i ∨
    Moves (byteEnv e i) (byteEnv f i) l x ∨ Moves (byteEnv e i) (byteEnv f i) r x := by
  obtain ⟨n, back⟩ := merge_cut pass
  cases src : f x with
  | none => simp [cut, src] at back
  | some a =>
    have h := cut_byte src back i
    split at h
    · split at h
      · exact .inr (.inl h.reverse)
      · exact .inr (.inr h.reverse)
    · exact .inl h.symm

theorem Moves.own {a b : Env} {t : Table} (h : Moves a b x l) (ok : OwnOK a t) :
    OwnOK b t := by
  exact h.spec.2.2 ▸ ok.transfer x l

theorem cut_own {t : Table} (pass : cut e x l r k = some f)
    (ok : OwnOK (byteEnv e i) t) : OwnOK (byteEnv f i) t := by
  cases src : e x with
  | none => simp [cut, src] at pass
  | some a =>
    have h := cut_byte src pass i
    split at h
    · exact h.own ok
    · exact h ▸ ok

theorem merge_own {t : Table} (pass : merge e l r x = some f)
    (ok : OwnOK (byteEnv e i) t) : OwnOK (byteEnv f i) t := by
  rcases merge_byte pass i with eq | h | h
  · exact eq ▸ ok
  · exact h.own ok
  · exact h.own ok

theorem drop_byte (src : e x = some p) (pass : dropPart e x = some f) (i : Nat) :
    if p.block.base ≤ i ∧ i < p.block.base + p.block.size then
      resolve (byteEnv e i) (.free x) = some (byteEnv f i, [.use (.slot p.origin) .free])
    else byteEnv e i = byteEnv f i := by
  simp [dropPart, src] at pass
  subst f
  split
  · rename_i inside
    simp [resolve, byteEnv, src, inside]
    funext z
    by_cases eq : z = x <;> simp [put, byteEnv, eq]
  · rename_i outside
    funext z
    by_cases eq : z = x <;> simp [put, byteEnv, eq, src, outside]

-- 分配仍被哪些段占用，与名字是否曾经代表整块无关。
def Held (e : Parts) (s : Slot) : Prop := ∃ x p, e x = some p ∧ p.origin = s

theorem cut_held (pass : cut e x l r k = some f) (s : Slot) : Held f s ↔ Held e s := by
  cases src : e x with
  | none => simp [cut, src] at pass
  | some a =>
    obtain ⟨hl, hr, ne, _, _, rfl⟩ := (cut_eq src).mp pass
    constructor
    · rintro ⟨z,b,h,hb⟩
      simp only [put] at h
      by_cases hit : z = l ∨ z = r
      · exact ⟨x,a,src,by grind⟩
      · exact ⟨z,b,by grind,hb⟩
    · rintro ⟨z,b,h,hb⟩
      by_cases hit : z = x
      · exact ⟨r,⟨a.origin,right a.block k⟩,by simp [put],by grind⟩
      · exact ⟨z,b,by simp only [put]; grind,hb⟩

theorem merge_held (pass : merge e l r x = some f) (s : Slot) : Held f s ↔ Held e s := by
  obtain ⟨_, back⟩ := merge_cut pass
  exact (cut_held back s).symm

theorem drop_held (pass : dropPart e x = some f) (s : Slot) :
    Held f s ↔ ∃ y p, y ≠ x ∧ e y = some p ∧ p.origin = s := by
  cases src : e x with
  | none => simp [dropPart, src] at pass
  | some a =>
    simp [dropPart, src] at pass
    subst f
    simp [Held, put, and_assoc]

-- 名字清单由所在作用域提供，可以包含已腾空的名字。禁止以不完整清单推断可释放。
def Covers (ns : List Name) (e : Parts) : Prop :=
  ∀ ⦃x p⦄, e x = some p → x ∈ ns

def remaining (ns : List Name) (e : Parts) (s : Slot) :=
  ParentRows.children ns (fun x => (e x).map Part.origin) s

variable {ns : List Name} {s : Slot} {t u : Table}

theorem Covers.cut {e f : Parts} (all : Covers ns e)
    (pass : OwnedParts.cut e x l r k = some f) : Covers (l :: r :: ns) f := by
  cases src : e x with
  | none => simp [OwnedParts.cut, src] at pass
  | some a =>
    obtain ⟨_, _, _, _, _, rfl⟩ := (cut_eq src).mp pass
    intro z b hz
    simp only [put] at hz
    simp only [List.mem_cons]
    by_cases hit : z = l ∨ z = r
    · grind
    · exact .inr (.inr (all (show e z = some b by grind)))

theorem Covers.merge {e f : Parts} (all : Covers ns e)
    (pass : OwnedParts.merge e l r x = some f) : Covers (x :: ns) f := by
  obtain ⟨_, back⟩ := merge_cut pass
  cases src : f x with
  | none => simp [OwnedParts.cut, src] at back
  | some a =>
    obtain ⟨hl, hr, _, _, _, rfl⟩ := (cut_eq src).mp back
    intro z b hz
    by_cases zx : z = x
    · simp [zx]
    · apply List.mem_cons_of_mem
      exact all (p := b) (by simp only [put]; grind)

theorem Covers.drop {e f : Parts} (all : Covers ns e)
    (pass : dropPart e x = some f) : Covers ns f := by
  cases src : e x with
  | none => simp [dropPart, src] at pass
  | some a =>
    simp [dropPart, src] at pass
    subst f
    intro z b hz
    simp [put] at hz
    exact all hz.2

theorem remaining_iff (all : Covers ns e) :
    remaining ns e s = [] ↔ ¬ Held e s := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [remaining, ParentRows.children, List.mem_filter, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro h ⟨z,b,hb,eq⟩
    exact h z ⟨all hb,b,hb,eq⟩
  · rintro h z ⟨_,b,hb,eq⟩
    exact h ⟨z,b,hb,eq⟩

-- t 只描述底层分配槽。空段清单只消除这一类依赖，调用方仍须有权回收。
def release (_ : Covers ns e) (t : Table) (s : Slot) : Option Table :=
  if remaining ns e s = [] then t.step (.use (.slot s) .free) else none

theorem release_iff (all : Covers ns e) :
    (release all t s).isSome = true ↔ t.live s = true ∧ ¬ Held e s := by
  rw [← remaining_iff all]
  simp [release, Table.step, Table.lookup]
  grind

theorem no_repeat (all : Covers ns e) (pass : release all t s = some u) : release all u s = none := by
  unfold release at *
  split at pass
  · simp [Table.step, Table.lookup] at pass
    obtain ⟨_, rfl⟩ := pass
    simp [Table.step, Table.lookup, Table.applyAt, put]
  · contradiction

-- 与第 19 节比对。若依赖图中该分配的全部直接子槽正好表示尚存的段，
-- 两种表示对整块清理给出相同判定，子槽编号不必等于段名。
theorem parent_agrees {h : Creation.History} {full : Table} (ok : h.OK full)
    (all : Covers ns e) (live : t.live s = full.live s)
    (tracks : Held e s ↔ ∃ c, (c,s) ∈ h.links) :
    (release all t s).isSome = (Bundle.release h.links full (.use (.slot s) .free)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [release_iff all, ParentRows.release_iff ok, live, tracks]
  simp [List.eq_nil_iff_forall_not_mem, ParentRows.child_iff ok]

-- 整块撤销会令仍占据其中至少一个字节的段失效。
theorem revoke_breaks_part {m : Storage.Memory} {whole : Block}
    (valid : p.block.valid m) (inside : Storage.Partition.Inside p.block whole)
    (pos : 0 < p.block.size) : ¬ p.block.valid (Storage.revoke m whole) := by
  rw [Storage.revoke_iff valid]
  intro disjoint
  have bad := disjoint 0 pos
  unfold Storage.Partition.Inside at inside
  omega

end SHITalgebra.Owner.OwnedParts
