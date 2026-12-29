module

import Mathlib.Data.Set.Basic

/-! 在证明内部使用集合，对外保留 E 的列表授权条件。 -/
namespace SHITalgebra.Coverage

private def keys {α : Type} (xs : List α) : Set α := {x | x ∈ xs}

public theorem covers_append {α : Type} (left right host : List α) :
    (∀ k ∈ left ++ right, k ∈ host) ↔
      (∀ k ∈ left, k ∈ host) ∧ (∀ k ∈ right, k ∈ host) := by
  have union : keys (left ++ right) = keys left ∪ keys right := by
    apply Set.ext
    intro k
    exact List.mem_append
  change keys (left ++ right) ⊆ keys host ↔ keys left ⊆ keys host ∧ keys right ⊆ keys host
  rw [union, Set.union_subset_iff]

end SHITalgebra.Coverage
