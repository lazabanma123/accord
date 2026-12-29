/-! 编译期 f64 绝对值上界。Bound b 表示有限且 |x| ≤ b/4。
    none 表示不知道，不能由此消去 NaN 规范化或转换检查。
    仅跟踪数值范围，不改写运算顺序、位模式和有符号零。 -/
namespace Accord.C11.FloatRange

abbrev Bound := Nat

-- 用 2^-1074 做整数单位，一个 1/4 等于 quantum 个单位。
def quantum : Nat := 1 <<< 1072

-- 忽略符号位。非规格化数直接用尾数，规格化数含隐式前导位。
def magnitude (bits : Nat) : Option Nat :=
  let e := bits / 2^52 % 2048
  let m := bits % 2^52
  if bits ≥ 2^64 || e = 2047 then none
  else if e = 0 then some m
  else some ((2^52 + m) * 2^(e-1))

-- 保留不超过 53 位的端点。大界向上取 4096 的倍数，因 2^65 / 4096 = 2^53，端点仍可精确表示。
private def widen (q : Bound) : Bound :=
  if q ≤ 2^53 then q else ((q + 4095) / 4096) * 4096
private def bound? (q : Bound) : Option Bound :=
  if q ≤ 2^65 then some (widen q) else none

def literal (bits : Nat) : Option Bound := do
  let m ← magnitude bits
  bound? ((m + quantum - 1) / quantum)

-- 输入为 i64 绝对值上限 k ≤ 2^63。未知时传 2^63。
def ofInt (absMax : Nat) : Bound := widen (absMax * 4)

def add (a b : Bound) : Option Bound := bound? (a + b)
def mul (a b : Bound) : Option Bound := bound? ((a * b + 3) / 4)

-- 采用对称区间，严格排除 +2^63，同时放弃 -2^63 这一合法端点。
def fitsI64 (b : Bound) : Bool := b < 2^65
def truncMax (b : Bound) : Nat := b / 4

private theorem quantum_pos : 0 < quantum := by decide

def Exact (b : Bound) := b ≤ 2^53 ∨ ∃ k ≤ 2^53, b = k * 4096

private theorem ceil_sound {m q k : Nat} (hq : 0 < q) (h : (m+q-1)/q ≤ k) : m ≤ k*q := by
  have hdiv := (Nat.div_le_iff_le_mul hq).mp h
  omega

private theorem widen_sound {q : Bound} (h : q ≤ 2^65) :
    Exact (widen q) ∧ q ≤ widen q := by
  unfold widen
  split
  · exact ⟨.inl (by assumption), Nat.le_refl _⟩
  · have bound : (q + 4095) / 4096 ≤ 2^53 := by
      rw [Nat.div_le_iff_le_mul (by decide)]
      exact Nat.add_le_add_right h 4095
    exact ⟨.inr ⟨_, bound, rfl⟩, ceil_sound (by decide : 0 < 4096) (Nat.le_refl _)⟩

private theorem bound_sound {q b : Bound} (h : bound? q = some b) :
    Exact b ∧ q ≤ b := by
  unfold bound? at h
  split at h
  · cases h
    exact widen_sound (by assumption)
  · contradiction

-- x 是精确值，单位为 2^-1074。符号任选，指数全 1 的位串无法建立此关系。
def Represents (bits : Nat) (x : Int) := magnitude bits = some x.natAbs
def Bounded (x : Int) (b : Bound) := x.natAbs ≤ b * quantum

theorem literal_sound {bits b : Nat} {x : Int} (rep : Represents bits x)
    (h : literal bits = some b) : Bounded x b := by
  obtain ⟨m, he, hr⟩ := Option.bind_eq_some_iff.mp h
  have hx : m = x.natAbs := Option.some.inj (he.symm.trans rep)
  unfold Bounded
  rw [← hx]
  exact ceil_sound quantum_pos (bound_sound hr).2

def Covers (bits : Nat) (b : Bound) := ∃ x, Represents bits x ∧ Bounded x b

theorem literal_covers {bits b : Nat} (h : literal bits = some b) : Covers bits b := by
  obtain ⟨m, he, _⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨↑m, he, literal_sound he h⟩

theorem Covers.bounded {bits b : Nat} {x : Int} (h : Covers bits b) (rep : Represents bits x) :
    Bounded x b := by
  obtain ⟨y, hy, hbound⟩ := h
  have same : x.natAbs = y.natAbs := Option.some.inj ((Eq.symm rep).trans hy)
  unfold Bounded
  rw [same]
  exact hbound

-- 假设平台舍入不会把区间内的值送到恰能表示的有限端点之外。
-- n/d 按 2^-1074 单位计，d 为正。这个假设不规定区间内选择哪一个值。
def Rounded (n : Int) (d bits : Nat) :=
  ∀ b, Exact b → 0 < d → n.natAbs ≤ b * quantum * d →
    Covers bits b

theorem ofInt_sound {i : Int} {k bits : Nat} (hi : i.natAbs ≤ k) (hk : k ≤ 2^63)
    (hr : Rounded (i * ↑(4 * quantum)) 1 bits) : Covers bits (ofInt k) := by
  have h := widen_sound (q := k * 4) (Nat.mul_le_mul_right 4 hk)
  apply hr _ h.1 (by decide)
  rw [Int.natAbs_mul, Nat.mul_one]
  change i.natAbs * (4 * quantum) ≤ widen (k * 4) * quantum
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right 4 hi) h.2)

-- 加法与减法使用相同的绝对值上界。
theorem add_sound {x y : Int} {a b c bits : Nat} (hx : Bounded x a) (hy : Bounded y b)
    (h : add a b = some c) {sub : Bool}
    (hr : Rounded (if sub then x - y else x + y) 1 bits) : Covers bits c := by
  have hc := bound_sound h
  apply hr _ hc.1 (by decide)
  rw [Nat.mul_one]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ hc.2)
  rw [Nat.add_mul]
  refine Nat.le_trans ?_ (Nat.add_le_add hx hy)
  split
  · exact Int.natAbs_sub_le x y
  · exact Int.natAbs_add_le x y

theorem mul_sound {x y : Int} {a b c bits : Nat} (hx : Bounded x a) (hy : Bounded y b)
    (h : mul a b = some c) (hr : Rounded (x * y) (4 * quantum) bits) : Covers bits c := by
  have hc := bound_sound h
  apply hr _ hc.1 (Nat.mul_pos (by decide) quantum_pos)
  rw [Int.natAbs_mul]
  refine Nat.le_trans (Nat.mul_le_mul hx hy) ?_
  rw [Nat.mul_mul_mul_comm a, Nat.mul_mul_mul_comm c]
  have hq := (Nat.div_le_iff_le_mul (by decide : 0 < 4)).mp hc.2
  exact Nat.mul_le_mul_right _ (by omega)

theorem fitsI64_sound {x : Int} {b : Bound} (hx : Bounded x b) (ok : fitsI64 b = true) :
    -(2^63 * ↑(4 * quantum)) ≤ x ∧ x < 2^63 * ↑(4 * quantum) := by
  have hb : b < 2^65 := of_decide_eq_true ok
  have ht := Nat.lt_of_le_of_lt hx (Nat.mul_lt_mul_of_pos_right hb quantum_pos)
  omega

theorem truncMax_sound {x : Int} {b : Bound} (hx : Bounded x b) :
    x.natAbs / (4 * quantum) ≤ truncMax b := by
  have h := Nat.div_le_div_right (c := 4 * quantum) hx
  rwa [Nat.mul_div_mul_right _ _ quantum_pos] at h

def checkedI64 (x : Int) : Option Int :=
  let scale : Int := ↑(4 * quantum)
  if -(2^63 * scale) ≤ x ∧ x < 2^63 * scale then some (x.tdiv scale) else none

theorem checkedI64_eq {x : Int} {b : Bound} (hx : Bounded x b) (ok : fitsI64 b = true) :
    checkedI64 x = some (x.tdiv ↑(4 * quantum)) := ite_eq_left (fitsI64_sound hx ok)

theorem finite {bits b : Nat} (h : Covers bits b) : bits / 2^52 % 2048 ≠ 2047 := by
  obtain ⟨x, rep, _⟩ := h
  intro bad
  simp [Represents, magnitude, bad] at rep

def canonical (bits : Nat) : Nat :=
  if bits / 2^52 % 2048 = 2047 ∧ bits % 2^52 ≠ 0 then 0x7ff8000000000000 else bits

theorem canonical_eq {bits b : Nat} (h : Covers bits b) : canonical bits = bits := by
  simp [canonical, finite h]

-- 保留负零。最小非规格化数向上取一个单位，不可当作零。
#guard literal 0 == some 0 && literal 0x8000000000000000 == some 0
#guard literal 1 == some 1
#guard literal 0x3fd0000000000000 == some 1 && literal 0x3fe0000000000000 == some 2
#guard literal 0x4010000000000000 == some 16
#guard literal 0x7ff0000000000000 == none && literal 0x7ff8000000000001 == none
#guard literal 0x7fefffffffffffff == none && literal 0x10000000000000000 == none
#guard literal 0x43e0000000000000 == some (2^65) && !fitsI64 (2^65)
#guard !fitsI64 (ofInt (2^63-1)) && (mul (ofInt (2^63)) 16).isNone
#guard mul (ofInt (2^63)) 2 == some (2^64) && fitsI64 (2^64)
#guard mul 1 1 == some 1 && add 0 1 == some 1

end Accord.C11.FloatRange
