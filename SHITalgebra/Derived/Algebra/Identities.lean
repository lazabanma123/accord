module

public import Mathlib.Algebra.GroupWithZero.Defs

/-! 一侧能复原时，两个顺序的复合都幂等。无需假设另一侧也能复原。 -/
namespace SHITalgebra.Owner.Algebra

public theorem idem_pair {M : Type*} [Semigroup M] {f g : M} (h : f * g * f = f) :
    (f * g) * (f * g) = f * g ∧ (g * f) * (g * f) = g * f := by
  constructor
  · rw [← mul_assoc, h]
  · rw [← mul_assoc, mul_assoc g, mul_assoc g, h]

end SHITalgebra.Owner.Algebra
