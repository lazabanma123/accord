/-! 同一无符号元素最多增加 n 次，每次加固定的 delta。
hi 是类型的最大值。入口判定失败只选择原来的逐步检查，不提前报错。 -/
namespace Accord.C11.Growth

-- 先排除除零和乘积越界。整个向量只需计算一次阈值。
def threshold (hi n delta : Nat) : Option Nat :=
  if delta = 0 then some hi
  else if n ≤ hi / delta then some (hi - n * delta)
  else none

def covers (hi n delta x : Nat) : Bool :=
  (threshold hi n delta).any (fun limit => x ≤ limit)

variable {hi n delta x : Nat}

theorem threshold_iff {limit : Nat} :
    threshold hi n delta = some limit ↔ n * delta ≤ hi ∧ limit = hi - n * delta := by
  by_cases zero : delta = 0
  · simp [threshold, zero, eq_comm]
  · simp [threshold, zero, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero), eq_comm]

theorem covers_iff : covers hi n delta x = true ↔ x + n * delta ≤ hi := by
  simp only [covers, Option.any_eq_true, threshold_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨limit, ⟨_, rfl⟩, _⟩
    omega
  · intro ok
    exact ⟨_, ⟨by omega, rfl⟩, by omega⟩

-- 对应 AC_ADD 的无符号路径。窄类型截断到 hi + 1 的余数，快路省去进位检查。
def step (hi delta : Nat) (fast : Bool) (x : Nat) : Option Nat :=
  let sum := (x + delta) % (hi + 1)
  if !fast && sum < x then none else some sum

private theorem fits (ok : x + delta ≤ hi) (fast : Bool) :
    step hi delta fast x = some (x + delta) := by
  simp [step, Nat.mod_eq_of_lt (show x + delta < hi + 1 by omega)]

-- 两个输入均已按同一无符号位宽规范化，回绕至多一次。
theorem checked_eq (hx : x ≤ hi) (hd : delta ≤ hi) :
    step hi delta false x = if x + delta ≤ hi then some (x + delta) else none := by
  split
  · rename_i ok
    exact fits ok false
  · have wrapped : (x + delta) % (hi + 1) = x + delta - (hi + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [step, wrapped, show x + delta - (hi + 1) < x by omega]

theorem step_eq (ok : covers hi n delta x = true) {i : Nat} (lt : i < n) (fast : Bool) :
    x + i * delta + delta ≤ hi ∧
    step hi delta fast (x + i * delta) = some (x + i * delta + delta) := by
  have total := covers_iff.mp ok
  have bound := Nat.mul_le_mul_right delta (show i + 1 ≤ n from lt)
  rw [Nat.succ_mul] at bound
  exact ⟨by omega, fits (by omega) fast⟩

-- false 表示本轮跳过该元素。error 保留发生 OVERFLOW 前已写回的值。
def run (hi delta : Nat) (fast : Bool) : List Bool → Nat → Except Nat Nat
  | [], x => .ok x
  | false :: rest, x => run hi delta fast rest x
  | true :: rest, x =>
    match step hi delta fast x with
    | none => .error x
    | some y => run hi delta fast rest y

theorem run_covered (ok : covers hi n delta x = true) {updates : List Bool}
    (atMost : updates.count true ≤ n) (fast : Bool) :
    run hi delta fast updates x = .ok (x + updates.count true * delta) := by
  have limit : x + updates.count true * delta ≤ hi :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right delta atMost) x) (covers_iff.mp ok)
  clear atMost ok
  induction updates generalizing x with
  | nil => simp [run]
  | cons update rest ih =>
    cases update
    · simp [run] at limit ⊢
      exact ih limit
    · rw [List.count_cons_self, Nat.succ_mul] at limit ⊢
      rw [run, fits (by omega : x + delta ≤ hi)]
      simp only
      rw [ih (by omega)]
      congr 1
      omega

theorem dispatch_eq {updates : List Bool} (atMost : updates.count true ≤ n) :
    run hi delta (covers hi n delta x) updates x = run hi delta false updates x := by
  cases ok : covers hi n delta x with
  | false => rfl
  | true => rw [run_covered ok atMost, run_covered ok atMost]

def coversAll (hi n delta : Nat) (xs : List Nat) : Bool :=
  (threshold hi n delta).any fun limit => xs.all (fun value => value ≤ limit)

-- 整个向量共用同一个选择。别的元素导致回退时，本元素也保留逐步检查。
theorem all_dispatch_eq {xs : List Nat} {updates : List Bool}
    (mem : x ∈ xs) (atMost : updates.count true ≤ n) :
    run hi delta (coversAll hi n delta xs) updates x = run hi delta false updates x := by
  cases ok : coversAll hi n delta xs with
  | false => rfl
  | true =>
    obtain ⟨limit, found, all⟩ := (Option.any_eq_true ..).mp ok
    have safe : covers hi n delta x = true :=
      (Option.any_eq_true ..).mpr ⟨limit, found, List.all_eq_true.mp all x mem⟩
    rw [← safe, dispatch_eq atMost]

-- 允许从任意非负 pass 开始，也允许在任意轮前提前退出。
inductive Rounds (limit : Nat) : Nat → Nat → Prop where
  | stop (pass) : Rounds limit pass 0
  | next {pass k} : pass < limit → Rounds limit (pass + 1) k → Rounds limit pass (k + 1)

theorem rounds_le {start k : Nat} (path : Rounds n start k) : k ≤ n - start ∧ k ≤ n := by
  induction path <;> omega

theorem loop_dispatch_eq {xs : List Nat} {updates : List Bool} {start : Nat}
    (mem : x ∈ xs) (path : Rounds n start updates.length) :
    run hi delta (coversAll hi n delta xs) updates x = run hi delta false updates x :=
  all_dispatch_eq mem (Nat.le_trans List.count_le_length (rounds_le path).2)

-- 发射器使用的常量与证明绑定，避免另行计算 C 的比较上界。
structure Budget where
  high : Nat
  rounds : Nat
  amount : Nat
  ceiling : Nat
  valid : threshold high rounds amount = some ceiling

def budget? (high rounds amount : Nat) : Option Budget :=
  match h : threshold high rounds amount with
  | none => none
  | some top => some ⟨high, rounds, amount, top, h⟩

theorem Budget.guard_eq (b : Budget) {xs : List Nat} {updates : List Bool} {start : Nat}
    (mem : x ∈ xs) (path : Rounds b.rounds start updates.length) :
    run b.high b.amount (xs.all (fun v => v ≤ b.ceiling)) updates x =
      run b.high b.amount false updates x := by
  simpa only [coversAll, b.valid, Option.any] using
    loop_dispatch_eq (hi := b.high) (delta := b.amount) mem path

end Accord.C11.Growth
