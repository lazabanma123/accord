import Accord.Frontend.LoanPaths
import Accord.Proof.TypeEquality

/-! 借用出口的局部性质。直接检查前端实际调用的来源判定、路径登记和结果列构造。
    完整执行仍经过资源检查，安全入口见 Accord.Proof.Soundness。 -/
namespace Accord.LoanPaths

private theorem sameStep (a b : Step) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [instBEqStep.beq,BEq.beq]
  exact Ty.beq_iff _ _

private theorem sameIntent {a b : Intent} (eq : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

local instance : LawfulBEq Step where
  rfl := (sameStep _ _).mpr rfl
  eq_of_beq := (sameStep _ _).mp

/-- 一次投影只接受同权限的显式宿主，且每个动态槽位都恰有一个下标。 -/
theorem accepted {src : Origin} {mode : Intent} {p : Path}
    (ok : src.accept mode = some p) :
    src = .first mode p ∧ slots p.steps = p.indices.size := by
  cases src with
  | other => contradiction
  | first m path =>
    simp only [Origin.accept] at ok
    split at ok
    · rename_i yes
      obtain ⟨same,count⟩ := Bool.and_eq_true_iff.mp yes
      cases sameIntent same
      cases ok
      exact ⟨rfl,eq_of_beq count⟩
    contradiction

/-- 外层再转交时不能从其他参数、局部副本或不同权限恢复来源。
    外层的字段和索引必须在内层的路径之前。 -/
theorem forward {src : Origin} {via mode : Intent} {p tail : Path}
    (ok : (src.extend via tail).accept mode = some p) :
    ∃ base, src = .first mode base ∧ via = mode ∧ p = base.join tail ∧
      slots p.steps = p.indices.size := by
  obtain ⟨h,count⟩ := accepted ok
  cases src with
  | other => contradiction
  | first m base =>
    simp only [Origin.extend] at h
    split at h
    · rename_i same
      cases sameIntent same
      cases h
      exact ⟨base,rfl,rfl,rfl,count⟩
    contradiction

/-- 登记分支后选回同一条静态路径。后续出口继续登记也不改变已有编号。 -/
theorem register_preserves (table : Array (Array Step)) (steps : Array Step) :
    let r := register table steps
    r.2[r.1]? = some steps ∧ ∀ i, i < table.size → r.2[i]? = table[i]? := by
  dsimp only
  unfold register
  split
  · rename_i found
    obtain ⟨h,e,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨(Array.getElem?_eq_some_iff.mpr ⟨h,eq_of_beq e⟩),fun _ _ => rfl⟩
  · exact ⟨Array.getElem?_push_size,fun _ h => by rw [Array.getElem?_push_lt h,Array.getElem?_eq_getElem h]⟩

/-- 补到所有分支共用的宽度后，分支号和每个有效下标仍取自对应的返回点。
    不会用占位零替代下标，也没有传递宿主的列。 -/
theorem columns_roundtrip (p : Path) (site : Token) (tag width : Nat)
    (fits : p.indices.size ≤ width) :
    let xs := pad site width (p.columns site tag)
    xs.size = width + 1 ∧ xs[0]? = some (.num site tag) ∧
      ∀ i, (h : i < p.indices.size) → xs[i+1]? = some (.var p.indices[i]) := by
  dsimp only [Path.columns,pad]
  constructor
  · simp; omega
  constructor
  · rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp)]
    rfl
  · intro i h
    rw [Array.getElem?_append_left (by simp; omega),Array.getElem?_append_right (by simp)]
    simp [Array.getElem?_map, Array.getElem?_eq_getElem h]

end Accord.LoanPaths
