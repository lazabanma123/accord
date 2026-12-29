import Accord.Optimization.C11DenseLayout

/-! 密集向量的循环入口守卫。下标、循环上界和逻辑长度取非负值。
守卫只决定是否可省去逐项检查，未通过时沿用原访问路径。 -/
namespace Accord.C11.Bound
open DenseLayout

structure View where
  header : Option Header
  stride : Nat
  alignment : Nat
  logicalLen : Nat
  write : Bool
  rc : Bool

def eligible (v : View) (limit : Nat) : Bool :=
  -- 入口为整段循环作一次选择。即便当前访问是读，也一律给 Rc 保留回退路径。
  limit ≤ v.logicalLen && !v.rc &&
    match prepare v.header v.stride v.alignment with
    | .ready n _ => limit ≤ n
    | _ => false

-- 不只检查起始偏移，整个元素都在声明的字节范围内。
theorem eligible_access {v : View} {limit i : Nat} (ok : eligible v limit = true) (lt : i < limit) :
    i < v.logicalLen ∧ (v.write && v.rc) = false ∧
    original v.header v.stride v.alignment ⟨i, false⟩ = .ok (i * v.stride) ∧
    ∃ h, v.header = some h ∧ i < h.length ∧ 0 < v.stride ∧
      i * v.stride + v.stride ≤ h.bytes := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  obtain ⟨⟨logical, writable⟩, ready⟩ := ok
  refine ⟨Nat.lt_of_lt_of_le lt logical, by simp [writable], ?_⟩
  rw [← lookup_eq]
  cases p : v.header with
  | none => simp [p, prepare] at ready
  | some h =>
    unfold prepare at ready ⊢
    rw [p] at ready
    simp only at ready ⊢
    split
    · rename_i zero
      simp [zero] at ready
    · rename_i nz
      split
      · rename_i valid
        simp [nz, valid] at ready
        simp at valid
        have hi := Nat.lt_of_lt_of_le lt ready
        have pos : 0 < v.stride := Nat.pos_of_ne_zero nz
        refine ⟨by simp [Decision.lookup, hi], h, rfl, hi, pos, ?_⟩
        rw [← Nat.succ_mul, ← Nat.le_div_iff_mul_le pos]
        exact Nat.le_trans hi valid.1.2
      · rename_i bad
        simp [nz, bad] at ready
        grind

variable {α : Type}

-- none 表示 vec.get / vec.set 逻辑越界，尚未访问资源。写入的 Rc 防线排在载荷之后。
private def checked (v : View) (i : Nat) (payload : Nat → Except String α)
    (offset : Except String Nat) : Except String (Option α) := do
  if i ≥ v.logicalLen then return none
  if v.header.isNone then throw "RESOURCE"
  let result ← payload (← offset)
  if v.write && v.rc then throw "RESOURCE"
  return some result

def reference (v : View) (i : Nat) (payload : Nat → Except String α) :=
  checked v i payload (original v.header v.stride v.alignment ⟨i, false⟩)

def fallback (v : View) (i : Nat) (payload : Nat → Except String α) :=
  checked v i payload ((prepare v.header v.stride v.alignment).lookup ⟨i, false⟩)

theorem fallback_eq (v : View) (i : Nat) (payload : Nat → Except String α) :
    fallback v i payload = reference v i payload := by
  rw [fallback, lookup_eq, reference]

-- 快路由循环条件提供 i < limit，入口守卫不重复检查当前下标。
def dispatch (v : View) (limit i : Nat) (payload : Nat → Except String α) :=
  if eligible v limit then (payload (i * v.stride)).map some else fallback v i payload

theorem not_eligible_eq {v : View} {limit : Nat} (miss : eligible v limit = false)
    (i : Nat) (payload : Nat → Except String α) :
    dispatch v limit i payload = reference v i payload := by
  simp [dispatch, miss, fallback_eq]

theorem dispatch_eq (v : View) {limit i : Nat} (lt : i < limit) (payload : Nat → Except String α) :
    dispatch v limit i payload = reference v i payload := by
  unfold dispatch
  split
  · rename_i ok
    obtain ⟨logical, writable, addr, h, present, _⟩ := eligible_access ok lt
    rw [reference, addr]
    simp [checked, Nat.not_le_of_lt logical, present, writable]
    rfl
  · exact fallback_eq ..

end Accord.C11.Bound
