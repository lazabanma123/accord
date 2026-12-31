import Accord.Interpreter.Runtime

/-! 成功的槽位观察逐层落在已构造的前缀中。中间层必须有子树，
    每次下标读取都取自同一帧，返回普通载荷不会移交树中的所有权。 -/
namespace Accord.Run

def SlotHop (f : Frame) (xs : Array Stored) (i : Nat) (k : Option Nat) (part : Stored) : Prop :=
  ∃ n item, f.vars[i]? = some (.scalar n) ∧ 0 ≤ n ∧ n.toNat < xs.size ∧
    xs[n.toNat]? = some item ∧ item.project? k = some part

inductive Reaches (f : Frame) : Array Stored → SlotPath → Stored → Prop where
  | last : SlotHop f xs i k part → Reaches f xs [(i,k)] part
  | descend : SlotHop f xs i k (.owned n children) → Reaches f children.toArray rest part →
      Reaches f xs ((i,k) :: rest) part

theorem inspect_reaches {f xs path part} (hit : inspectPath f xs path = some part) :
    Reaches f xs path part := by
  induction path generalizing xs with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨i,k⟩ := pair
    rw [inspectPath] at hit
    split at hit
    · rename_i n hn
      split at hit
      · rename_i nonneg
        split at hit
        · rename_i item atIndex
          have bound := (Array.getElem?_eq_some_iff.mp atIndex).choose
          split at hit
          · rename_i empty
            have eq : rest = [] := by simpa using empty
            subst rest
            exact .last ⟨n,item,hn,nonneg,bound,atIndex,hit⟩
          split at hit
          · rename_i data children field
            exact .descend ⟨n,item,hn,nonneg,bound,atIndex,field⟩ (ih hit)
          contradiction
        contradiction
      contradiction
    contradiction

/-- 解释器在独占期间只保留交换后的前缀。原壳交还时不论借出的是首格、
尾格还是中间格，恢复的数组都等于原数组对这一格的单次更新。 -/
theorem slot_roundtrip {xs : Array Stored} {i : Nat} (h : i < xs.size) (item : Stored) :
    let saved := xs.swapIfInBounds i (xs.size - 1)
    let restored := saved.pop.push item
    saved.back? = some xs[i] ∧
      restored.swapIfInBounds i (restored.size - 1) = xs.set i item := by
  have last : xs.size - 1 < xs.size := by omega
  have count : xs.size - 1 + 1 = xs.size := by omega
  dsimp only
  constructor
  · simp [Array.back?_eq_getElem?,Array.swapIfInBounds,h,last]
  apply Array.ext
  · simp [count]
  intro k hk h'
  rw [Array.getElem_set,Array.getElem_swapIfInBounds]
  simp only [Array.size_swapIfInBounds,Array.size_pop,Array.size_push,count] at hk
  by_cases eq : i = k
  · subst k
    simp [Array.getElem_push,Array.size_swapIfInBounds,count,last]
  by_cases tail : k = xs.size - 1
  · subst k
    have below : i < xs.size - 1 := by omega
    simp [Array.getElem_push,Array.getElem_pop,h,last,
      below,eq,Ne.symm eq,count]
  have below : k < xs.size - 1 := by omega
  simp [Array.getElem_push,Array.getElem_pop,h,last,
    below,eq,Ne.symm eq,tail,count]

end Accord.Run
