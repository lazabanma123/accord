import Accord.Frontend.Surface

/-! 让参数列和返回列直接复用解释器的类型判等。 -/
namespace Accord

private theorem kinds (x y : IntKind) : (x == y) = true ↔ x = y := by
  cases x <;> cases y <;> constructor <;> intro h <;> first | rfl | contradiction

theorem Ty.beq_iff (x y : Ty) : (x == y) = true ↔ x = y := by
  change x.same y = true ↔ x = y
  induction x using Ty.rec (motive_2 := fun xs => ∀ ys, Ty.sameList xs ys = true ↔ xs = ys)
      generalizing y with
  | nil ys => cases ys <;> simp [Ty.sameList]
  | cons a as ha has ys =>
    cases ys <;> simp [Ty.sameList,ha,has]
  | _ => cases y <;> simp_all [Ty.same,kinds]

local instance : LawfulBEq Ty where
  rfl := (Ty.beq_iff _ _).mpr rfl
  eq_of_beq := (Ty.beq_iff _ _).mp

theorem Ty.beq_list_iff (xs ys : List Ty) : (xs == ys) = true ↔ xs = ys := beq_iff_eq

end Accord
