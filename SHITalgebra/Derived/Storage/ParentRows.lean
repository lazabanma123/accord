import SHITalgebra.Core.Storage.Creation
import SHITalgebra.Core.E.DepPartial

/-! 当前实例的直接分配来源与汇合后的候选来源。依赖方向是子槽到父槽。
计数按不同的活子槽计算，不按借用名或原始边的出现次数计算。 -/
namespace SHITalgebra.Owner.ParentRows
open Creation (History)
open Bundle (Links)
open E.Dep.Flow

def parent (h : History) (c : Slot) : Option Slot := h.links.lookup c

-- 实现只需枚举当前活槽。输入列表的顺序不参与父槽判定。
def children (slots : List Slot) (via : Slot → Option Slot) (p : Slot) :=
  slots.filter fun c => via c == some p

def edges (slots : List Slot) (via : Slot → Option Slot) : Links :=
  slots.filterMap fun c => (via c).map fun p => (c,p)

variable {h : History} {t : Table} {c p : Slot}

theorem parent_iff (ok : h.OK t) : parent h c = some p ↔ (c,p) ∈ h.links := by
  have found {q : Slot} (eq : parent h c = some q) : (c,q) ∈ h.links := by
    obtain ⟨_,_,links,_⟩ := List.lookup_eq_some_iff.mp eq
    simp [links]
  refine ⟨found, fun edge => ?_⟩
  cases e : parent h c with
  | none => exact absurd (List.lookup_eq_none_iff.mp e (c,p) edge) (by simp)
  | some q => exact congrArg some (ok.unique (found e) edge)

theorem child_iff (ok : h.OK t) :
    c ∈ children h.created (parent h) p ↔ (c,p) ∈ h.links := by
  simp only [children, List.mem_filter, beq_iff_eq, parent_iff ok, ok.cover]
  exact ⟨And.right, fun e => ⟨ok.child e, e⟩⟩

theorem distinct_children (ok : h.OK t) (p : Slot) :
    (children h.created (parent h) p).Nodup := List.Pairwise.filter _ ok.once

theorem edges_iff (ok : h.OK t) :
    (c,p) ∈ edges h.created (parent h) ↔ (c,p) ∈ h.links := by
  simp [edges, List.mem_filterMap, Option.map_eq_some_iff, parent_iff ok, ok.cover]
  exact fun e => ok.child e

-- 当前有效的单路径记录中，释放一个活槽通过依赖检查恰好需要零个直接孩子。
theorem release_iff (ok : h.OK t) :
    (Bundle.release h.links t (.use (.slot p) .free)).isSome = true ↔
      t.live p = true ∧ (children h.created (parent h) p).length = 0 := by
  cases live : t.live p with
  | false => simp [Bundle.release, Table.step, Table.lookup, live]
  | true =>
    simp [Bundle.release, Table.step, Table.lookup, live, Bundle.valid_iff,
      List.length_eq_zero_iff]
    constructor
    · intro valid
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c mem
      have edge := (child_iff ok).mp mem
      have bad := valid edge (by simp [Table.applyAt, put, ok.distinct edge, ok.child edge])
      simp [Table.applyAt, put] at bad
    · intro none c q edge alive
      have ne : q ≠ p := by
        rintro rfl
        exact List.not_mem_nil ((none ▸ (child_iff ok).mpr edge) : c ∈ ([] : List Slot))
      simp [Table.applyAt, put, ne, ok.valid edge (ok.child edge)]

-- 整条祖先关系及合法的释放顺序都可以从直接父槽恢复。
private theorem lift_path {d e : Links} {a b : Slot}
    (sub : ∀ {c p}, (c,p) ∈ d → (c,p) ∈ e) (path : Bundle.Needs d a b) :
    Bundle.Needs e a b := by
  induction path with
  | self => exact .self
  | parent _ edge ih => exact .parent ih (sub edge)

theorem needs_iff (ok : h.OK t) :
    Bundle.Needs (edges h.created (parent h)) c p ↔ Bundle.Needs h.links c p :=
  ⟨lift_path (fun e => (edges_iff ok).mp e), lift_path (fun e => (edges_iff ok).mpr e)⟩

theorem legal_iff (ok : h.OK t) (order : List Slot) :
    Partial.Legal (edges h.created (parent h)) order ↔ Partial.Legal h.links order := by
  simp only [Partial.Legal, edges_iff ok]

theorem schedule_iff (ok : h.OK t) (pool : List Slot) :
    (Partial.schedule (edges h.created (parent h)) pool).isSome = true ↔
      (Partial.schedule h.links pool).isSome = true := by
  simp only [Partial.schedule_iff, legal_iff ok]

-- 汇合只做静态清理约束的并集。不能据此选择运行时实际调用的分配器。
def parents (d : Links) (c : Slot) :=
  (d.filterMap fun edge => if edge.1 = c then some edge.2 else none).eraseDups

theorem parents_iff {d : Links} : p ∈ parents d c ↔ (c,p) ∈ d := by
  simp [parents, List.mem_filterMap, Prod.exists]

theorem join_iff (l r : E.Dep.Renew.Cursor) :
    p ∈ parents (join l r).links c ↔ p ∈ parents l.links c ∨ p ∈ parents r.links c := by
  simp only [parents_iff, links_iff]

theorem ready_join (l r : E.Dep.Renew.Cursor) (pool : List Slot) (p : Slot) :
    Partial.ready (join l r).links pool p = true ↔
      Partial.ready l.links pool p = true ∧ Partial.ready r.links pool p = true := by
  simp only [Partial.ready_iff, links_iff]
  grind

-- 一个子槽在两臂分别依赖不同父槽时，单个 Option 无法逐边保留两个约束。
theorem two_parents {l r : E.Dep.Renew.Cursor} {q : Slot}
    (left : (c,p) ∈ l.links) (right : (c,q) ∈ r.links) (diff : p ≠ q) :
    ¬ ∃ via : Slot → Option Slot, ∀ z, via c = some z ↔ (c,z) ∈ (join l r).links := by
  rintro ⟨via, exactEdges⟩
  have a := (exactEdges p).mpr (links_iff.mpr (.inl left))
  have b := (exactEdges q).mpr (links_iff.mpr (.inr right))
  exact diff (Option.some.inj (a.symm.trans b))

end SHITalgebra.Owner.ParentRows
