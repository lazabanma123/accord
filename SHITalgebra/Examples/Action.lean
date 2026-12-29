import SHITalgebra.Derived.Algebra.Action

namespace SHITalgebra.Owner.Algebra
open Observation

-- 直接在原检查器上重放。合法的往返仍会拒绝错误入口。
example : denote [.move 1 2, .move 2 1] ≠ 1 := by
  rw [← denote_nil]
  intro eq
  have h := (denote_eq_iff _ _).mp eq empty {} empty_ok [] (by decide)
  exact Bool.noConfusion h

example : reset 1 8 * reset 1 9 ≠ reset 1 9 * reset 1 8 :=
  mt (reset_commute_iff 1 8 9).mp (by decide)

end SHITalgebra.Owner.Algebra
