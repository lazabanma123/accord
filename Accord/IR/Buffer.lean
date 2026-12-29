import SHITalgebra.Core.Storage.Storage

/-! 字节块上连续元素的寻址。len 是已构造前缀，stride 包含元素所需的填充。
    基址对齐由分配器保证。检查器使用目标机宽度，模型地址使用 Nat。 -/
namespace Accord.Buffer
open SHITalgebra.Storage

def fits (bytes stride len : Nat) : Bool :=
  0 < stride && len * stride ≤ bytes

def cell (b : Block) (stride i : Nat) : Block :=
  {b with base := b.base + i * stride, size := stride}

theorem fits_iff {bytes stride len : Nat} (positive : 0 < stride) :
    fits bytes stride len = true ↔ len ≤ bytes / stride := by
  simp [fits, positive, Nat.le_div_iff_mul_le positive]

theorem covered {b : Block} {m : Memory} {stride len i : Nat}
    (alive : b.valid m) (room : fits b.size stride len = true) (init : i < len) :
    (cell b stride i).valid m := by
  have h : len * stride ≤ b.size := by simp [fits] at room; exact room.2
  have bound := Nat.le_trans (Nat.mul_le_mul_right stride (show i+1 ≤ len from init)) h
  rw [Nat.succ_mul] at bound
  intro j hj
  change j < stride at hj
  change m (b.base + i * stride + j) = some b.backing
  rw [Nat.add_assoc]
  exact alive _ (by omega)

theorem disjoint (b : Block) (stride : Nat) {i j : Nat} (lt : i < j) :
    Disjoint (cell b stride i) (cell b stride j) := by
  have bound := Nat.mul_le_mul_right stride (show i+1 ≤ j from lt)
  rw [Nat.succ_mul] at bound
  simp only [Disjoint, cell]
  omega

theorem aligned (b : Block) (stride i alignment : Nat) (base : b.base % alignment = 0)
    (step : stride % alignment = 0) :
    (cell b stride i).base % alignment = 0 := by
  change (b.base + i * stride) % alignment = 0
  rw [Nat.add_mod, Nat.mul_mod, base, step, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]

end Accord.Buffer
