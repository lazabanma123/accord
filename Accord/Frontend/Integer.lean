import Std

/-! 顺序解释器的整数计算。Int 保存数学值，只有显式转换和运算才选择溢出行为。 -/
namespace Accord

inductive IntKind where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | usize
  deriving BEq, Inhabited, Repr

instance : ToString IntKind where
  toString
    | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
    | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
    | .usize => "usize"

def IntKind.parse (name : String) : Option IntKind :=
  [.i8,.i16,.i32,.i64,.u8,.u16,.u32,.u64,.usize].find? fun k => toString k == name

inductive WordSize where
  | bits16 | bits32 | bits64
  deriving Inhabited

structure IntTarget where
  defaultInt : IntKind := .i32
  wordSize : WordSize := if System.Platform.numBits == 32 then .bits32 else .bits64
  deriving Inhabited

structure IntRange where
  lo : Int
  hi : Int
  deriving Inhabited

def IntTarget.range (target : IntTarget) (kind : IntKind) : IntRange :=
  let signed := fun (n : Nat) => IntRange.mk (-(2 ^ (n - 1))) (2 ^ (n - 1) - 1)
  let unsigned := fun (n : Nat) => IntRange.mk 0 (2 ^ n - 1)
  match kind with
  | .i8 => signed 8 | .i16 => signed 16 | .i32 => signed 32 | .i64 => signed 64
  | .u8 => unsigned 8 | .u16 => unsigned 16 | .u32 => unsigned 32 | .u64 => unsigned 64
  | .usize => unsigned (match target.wordSize with
    | .bits16 => 16 | .bits32 => 32 | .bits64 => 64)

structure Overflow where
  value : Int
  overflow : Bool
  deriving BEq, Repr

namespace IntRange

def fits (r : IntRange) (x : Int) : Bool := r.lo ≤ x && x ≤ r.hi

def as_overflow (r : IntRange) (x : Int) : Overflow :=
  if r.fits x then ⟨x,false⟩
  else ⟨r.lo + (x - r.lo) % (r.hi - r.lo + 1),true⟩

def add_overflow (r : IntRange) (x y : Int) : Overflow := r.as_overflow (x + y)

def wrapping_add (r : IntRange) (x y : Int) : Int := (r.add_overflow x y).value

def checked_add (r : IntRange) (x y : Int) : Option Int :=
  let sum := r.add_overflow x y
  if sum.overflow then none else some sum.value

-- 两个输入都在值域内时，下溢要求 x < 0，上溢要求 x > 0。
def saturating_add (r : IntRange) (x y : Int) : Int :=
  let sum := r.add_overflow x y
  if sum.overflow then (if x < 0 then r.lo else r.hi) else sum.value

theorem as_overflow_exact (r : IntRange) (x : Int) :
    (r.as_overflow x).overflow = false ↔ r.lo ≤ x ∧ x ≤ r.hi := by
  simp [as_overflow, fits]
  split <;> simp_all

theorem converted_in_range (r : IntRange) (x : Int) (valid : r.lo ≤ r.hi) :
    r.fits (r.as_overflow x).value = true := by
  have pos : 0 < r.hi - r.lo + 1 := by omega
  have low := Int.emod_nonneg (x - r.lo) (show r.hi - r.lo + 1 ≠ 0 by omega)
  have high := Int.emod_lt_of_pos (x - r.lo) pos
  simp [as_overflow, fits]
  split <;> simp <;> omega

theorem as_overflow_value (r : IntRange) (x : Int) :
    (r.as_overflow x).value = r.lo + (x - r.lo) % (r.hi - r.lo + 1) := by
  simp [as_overflow, fits]
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
    omega
  · rfl

theorem checked_add_spec (r : IntRange) (x y : Int) :
    r.checked_add x y = if r.lo ≤ x + y ∧ x + y ≤ r.hi then some (x + y) else none := by
  simp [checked_add, add_overflow, as_overflow, fits]
  split <;> simp_all

theorem saturating_add_spec (r : IntRange) (x y : Int)
    (hy : r.fits y = true) :
    r.saturating_add x y = max r.lo (min (x + y) r.hi) := by
  simp [saturating_add, add_overflow, as_overflow, fits] at *
  split <;> simp
  · omega
  · split <;> omega

end IntRange
end Accord
