import Init.Data.BitVec.Bitblast

/-! C11 的 AC_ADD 有符号 64 位路径。输入已规范化，neg 就是 bits.msb。
    none 表示 OVERFLOW，成功时同时观察返回的 bits 和 neg。 -/
namespace Accord.C11.CheckedAdd

abbrev Word := BitVec 64

-- 转成 int64_t 之前，负数先按无符号位取反。
def operand (x : Word) : Nat := if x.msb then (~~~x).toNat else x.toNat

theorem cast_fits (x : Word) : operand x < 2 ^ 63 := by
  simp only [operand, BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_not]
  split <;> omega

def decode (x : Word) : Int := if x.msb then -1 - (operand x : Int) else operand x

theorem decode_eq (x : Word) : decode x = x.toInt := by
  have := x.isLt
  rw [BitVec.toInt_eq_msb_cond]
  unfold decode operand
  split <;> simp [*, BitVec.toNat_not] <;> omega

-- -1 - INT64_MAX 恰好落在 INT64_MIN，解码本身不会发生有符号溢出。
theorem decode_fits (x : Word) : -(2 ^ 63) ≤ decode x ∧ decode x < 2 ^ 63 := by
  rw [decode_eq]
  exact ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

-- 原路径先做无符号加法，再判断同号输入的和是否变号。
def reference (x y : Word) : Option (Word × Bool) :=
  let bits := x + y
  if x.msb == y.msb && x.msb != bits.msb then none else some (bits, bits.msb)

-- __builtin_add_overflow 按数学和是否超出 int64_t 范围报告溢出。
def builtin (x y : Word) : Option (Word × Bool) :=
  let sum := decode x + decode y
  if sum ≥ 2 ^ 63 ∨ sum < -(2 ^ 63) then none
  else some (BitVec.ofInt 64 sum, decide (sum < 0))

theorem overflow_eq (x y : Word) :
    (x.msb == y.msb && x.msb != (x + y).msb) = x.saddOverflow y := by
  rw [BitVec.saddOverflow_eq]
  cases x.msb <;> cases (x + y).msb <;> rfl

theorem builtin_eq (x y : Word) : builtin x y = reference x y := by
  simp only [builtin, reference, decode_eq, overflow_eq]
  have flag : x.saddOverflow y = true ↔ x.toInt + y.toInt ≥ 2 ^ 63 ∨
      x.toInt + y.toInt < -(2 ^ 63) := by simp [BitVec.saddOverflow]
  simp only [← flag]
  split
  · rfl
  · rename_i ok
    rw [← BitVec.toInt_add_of_not_saddOverflow ok, BitVec.ofInt_toInt]
    cases h : (x + y).msb with
    | true => rw [decide_eq_true (BitVec.toInt_neg_of_msb_true h)]
    | false => rw [decide_eq_false (Int.not_lt.mpr (BitVec.toInt_nonneg_of_msb_false h))]

end Accord.C11.CheckedAdd
