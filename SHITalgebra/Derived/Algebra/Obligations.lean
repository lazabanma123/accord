module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Lattice

/-! 依赖按包含排序，分配资格按反向包含排序。列表顺序和重复项不影响比较。 -/
public section
namespace SHITalgebra

abbrev Obligations (α : Type) := Set (α × α) × (Set α)ᵒᵈ

namespace Obligations
variable {α : Type} {d l r : List (α × α)} {a b c : List α}

def ofLists (edges : List (α × α)) (providers : List α) : Obligations α :=
  ({e | e ∈ edges}, OrderDual.toDual {p | p ∈ providers})

theorem le_iff : ofLists l b ≤ ofLists r c ↔
    (∀ e ∈ l, e ∈ r) ∧ (∀ x ∈ c, x ∈ b) := by
  constructor
  · exact fun h => ⟨fun _ he => h.1 he,fun _ hx => h.2 hx⟩
  · exact fun h => ⟨fun {_} he => h.1 _ he,fun {_} hx => h.2 _ hx⟩

theorem sup_iff : ofLists d a = ofLists l b ⊔ ofLists r c ↔
    (∀ e, e ∈ d ↔ e ∈ l ∨ e ∈ r) ∧ (∀ x, x ∈ a ↔ x ∈ b ∧ x ∈ c) := by
  constructor
  · intro h
    exact ⟨fun e => Set.ext_iff.mp (congrArg Prod.fst h) e,
      fun x => Set.ext_iff.mp (congrArg (fun z : Obligations α => OrderDual.ofDual z.2) h) x⟩
  · rintro ⟨edges,providers⟩
    exact Prod.ext (Set.ext edges) (OrderDual.ofDual.injective (Set.ext providers))

end Obligations
end SHITalgebra
