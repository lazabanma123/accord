import Accord.IR.Plan

/-! C11 发射前的闭区间运算。端点使用数学整数，运算后再与目标类型的值域比较。 -/
namespace Accord.C11.Interval

def singleton (n : Int) : IntRange := ⟨n, n⟩

def fits (x target : IntRange) : Bool := target.lo ≤ x.lo && x.hi ≤ target.hi

def join (a b : IntRange) : IntRange := ⟨min a.lo b.lo, max a.hi b.hi⟩

private def product (a b : IntRange) : IntRange :=
  let row := fun x => join (singleton (x * b.lo)) (singleton (x * b.hi))
  join (row a.lo) (row a.hi)

-- C 向零截断。商不变时余数随被除数单调增加，跨商时要保留负余数。
private def remainder (a : IntRange) (d : Int) : IntRange :=
  if a.lo.tdiv d = a.hi.tdiv d then ⟨a.lo.tmod d, a.hi.tmod d⟩
  else ⟨max (min a.lo 0) (1 - d), min (max a.hi 0) (d - 1)⟩

def bounds : Binary → IntRange → IntRange → Option IntRange
  | .add, a, b => some ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .sub, a, b => some ⟨a.lo - b.hi, a.hi - b.lo⟩
  | .mul, a, b => some (product a b)
  | .mod, a, b => if b.lo = b.hi ∧ 0 < b.lo then some (remainder a b.lo) else none
  | _, _, _ => none

variable {x y : Int} {a b result target : IntRange}

theorem singleton_iff : (singleton x).fits y = true ↔ y = x := by
  simp [IntRange.fits]
  simp only [singleton]
  omega

theorem fits_sound (sub : fits a target = true) (hx : a.fits x = true) :
    target.fits x = true := by
  simp [fits, IntRange.fits] at *
  omega

theorem join_sound (hx : a.fits x = true ∨ b.fits x = true) : (join a b).fits x = true := by
  simp [IntRange.fits] at *
  simp only [join]
  omega

private theorem scale {lo hi z : Int} (left : lo ≤ z) (right : z ≤ hi) (t : Int) :
    min (lo * t) (hi * t) ≤ z * t ∧ z * t ≤ max (lo * t) (hi * t) := by
  by_cases pos : 0 ≤ t
  · have := Int.mul_le_mul_of_nonneg_right left pos
    have := Int.mul_le_mul_of_nonneg_right right pos
    omega
  · have := Int.mul_le_mul_of_nonpos_right left (show t ≤ 0 by omega)
    have := Int.mul_le_mul_of_nonpos_right right (show t ≤ 0 by omega)
    omega

private theorem product_sound (hx : a.fits x = true) (hy : b.fits y = true) :
    (product a b).fits (x * y) = true := by
  simp [IntRange.fits, product, join, singleton] at *
  have mid := scale hx.1 hx.2 y
  have lo := scale hy.1 hy.2 a.lo
  have hi := scale hy.1 hy.2 a.hi
  simp only [Int.mul_comm _ a.lo, Int.mul_comm _ a.hi] at lo hi
  omega

private theorem remainder_sound {d : Int} (hx : a.fits x = true) (pos : 0 < d) :
    (remainder a d).fits (x.tmod d) = true := by
  simp [IntRange.fits] at hx ⊢
  unfold remainder
  split
  · rename_i same
    have mid : x.tdiv d = a.hi.tdiv d := by
      have := Int.tdiv_le_tdiv pos hx.1
      have := Int.tdiv_le_tdiv pos hx.2
      omega
    have lo := Int.tmod_add_tdiv_mul a.lo d
    have hi := Int.tmod_add_tdiv_mul a.hi d
    have center := Int.tmod_add_tdiv_mul x d
    rw [same] at lo
    rw [mid] at center
    simp only
    omega
  · have upper := Int.tmod_lt_of_pos x pos
    have lower := Int.tmod_lt_of_pos (-x) pos
    rw [Int.neg_tmod] at lower
    have small := Nat.mod_le x.natAbs d.natAbs
    rw [← Int.natAbs_tmod] at small
    simp only
    by_cases sign : 0 ≤ x
    · have := Int.tmod_nonneg d sign
      omega
    · have := Int.tmod_nonneg d (show 0 ≤ -x by omega)
      rw [Int.neg_tmod] at this
      omega

theorem bounds_sound {op : Binary} (bound : bounds op a b = some result)
    (hx : a.fits x = true) (hy : b.fits y = true) :
    match op with
    | .add => result.fits (x + y) = true
    | .sub => result.fits (x - y) = true
    | .mul => result.fits (x * y) = true
    | .mod => 0 < y ∧ result.fits (x.tmod y) = true
    | _ => False := by
  cases op <;> simp [bounds] at bound
  · subst result
    simp [IntRange.fits] at *
    omega
  · subst result
    simp [IntRange.fits] at *
    omega
  · subst result
    exact product_sound hx hy
  · obtain ⟨⟨same, pos⟩, rfl⟩ := bound
    simp [IntRange.fits] at hy
    have eq : y = b.lo := by omega
    subst y
    exact ⟨pos, remainder_sound hx pos⟩

theorem checked_add_safe (bound : bounds .add a b = some result) (ok : fits result target = true)
    (hx : a.fits x = true) (hy : b.fits y = true) : target.checked_add x y = some (x + y) := by
  have safe := fits_sound ok (x := x + y) (bounds_sound bound hx hy)
  simp [IntRange.fits] at safe
  rw [IntRange.checked_add_spec, ite_eq_left safe]

end Accord.C11.Interval
