/-! 有符号 i64 除法和取余的整数语义。两种操作都要拒绝最小值与 -1 的组合。 -/
namespace Accord.C11.SignedDiv

def magnitudeOp (x y : Int) (rem : Bool) : Int :=
  let size := if rem then x.natAbs % y.natAbs else x.natAbs / y.natAbs
  let neg := if rem then decide (x < 0) else decide (x < 0) != decide (y < 0)
  if neg then -(size : Int) else size

theorem magnitude_eq (x y : Int) (rem : Bool) :
    magnitudeOp x y rem = if rem then x.tmod y else x.tdiv y := by
  cases rem <;> cases x <;> cases y <;>
    simp [magnitudeOp, Int.tdiv, Int.tmod, Int.natAbs] <;> omega

def reference (x y : Int) (rem : Bool) : Except String Int :=
  if y.natAbs = 0 then .error "DIV_ZERO"
  else if x < 0 ∧ y < 0 ∧ x.natAbs = 2 ^ 63 ∧ y.natAbs = 1 then .error "OVERFLOW"
  else .ok (magnitudeOp x y rem)

def signed (x y : Int) (rem : Bool) : Except String Int :=
  if y = 0 then .error "DIV_ZERO"
  else if x = -(2 ^ 63) ∧ y = -1 then .error "OVERFLOW"
  else .ok (if rem then x.tmod y else x.tdiv y)

theorem signed_eq (x y : Int) (rem : Bool) : signed x y rem = reference x y rem := by
  have same : (x < 0 ∧ y < 0 ∧ x.natAbs = 2 ^ 63 ∧ y.natAbs = 1) ↔
      (x = -(2 ^ 63) ∧ y = -1) := by omega
  simp [signed, reference, same, magnitude_eq]

end Accord.C11.SignedDiv
