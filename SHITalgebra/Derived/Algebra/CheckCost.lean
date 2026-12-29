import SHITalgebra.Core.E.Program

/-! 整槽直线块中 Owner.lower 的名字查询。每经过一层 put 或 transfer 计一次，
空环境计零。空间只计当前名字环境保留的更新层。 -/
namespace SHITalgebra.E.CheckCost
open Owner

inductive History where
  | start
  | set (h : History) (x : Name) (s : Option Slot)
  | move (h : History) (x y : Name)

def History.depth : History → Nat
  | .start => 0
  | .set h .. | .move h .. => h.depth + 1

def History.lookup : History → Name → Option Slot × Nat
  | .start, _ => (none, 0)
  | .set h x s, z =>
    if z = x then (s, 1)
    else
      let (r, k) := h.lookup z
      (r, k + 1)
  | .move h x y, z =>
    let (r, k) := h.lookup (swap x y z)
    (r, k + 1)

def History.env (h : History) : Env := fun x => (h.lookup x).1

theorem History.lookup_le (h : History) (z : Name) : (h.lookup z).2 ≤ h.depth := by
  induction h generalizing z with
  | start => exact Nat.le_refl _
  | set h x s ih =>
    simp only [lookup, depth]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih z)
  | move h x y ih => exact Nat.succ_le_succ (ih (swap x y z))

-- 先查来源。来源不存在时不能计入第二次查询。
def step (h : History) : Instr → Option (History × List Op) × Nat
  | .create x s n =>
    let (r, k) := h.lookup x
    (if r = none then some (.set h x (some s), [.create s n]) else none, k)
  | .move x y =>
    let (r, k) := h.lookup x
    if r = none then (none, k)
    else
      let (t, j) := h.lookup y
      (if t = none then some (.move h x y, []) else none, k + j)
  | .read x =>
    let (r, k) := h.lookup x
    (r.map fun s => (h, [.use (.slot s) .read]), k)
  | .write x n =>
    let (r, k) := h.lookup x
    (r.map fun s => (h, [.use (.slot s) (.write n)]), k)
  | .free x =>
    let (r, k) := h.lookup x
    (r.map fun s => (.set h x none, [.use (.slot s) .free]), k)

def erase (r : Option (History × List Op)) : Option (Env × List Op) :=
  r.map fun (h, ops) => (h.env, ops)

theorem erase_step (h : History) (i : Instr) : erase (step h i).1 = resolve h.env i := by
  have set (x : Name) (s : Option Slot) : (h.set x s).env = put h.env x s := by
    funext z
    by_cases eq : z = x <;> simp [History.env, History.lookup, put, eq]
  have move (x y : Name) : (h.move x y).env = transfer h.env x y := by rfl
  cases i with
  | move x y =>
    cases a : (h.lookup x).1 <;> cases b : (h.lookup y).1 <;>
      simp [erase, step, resolve, move, show h.env x = _ from a, show h.env y = _ from b, a, b]
  | create x _ _ | read x | write x _ | free x =>
    cases a : (h.lookup x).1 <;>
      simp [erase, step, resolve, set, show h.env x = _ from a, a]

structure Report where
  result : Option (History × List Op)
  visits : Nat
  peak : Nat

def Report.prepend (ops : List Op) (k : Nat) (r : Report) : Report :=
  ⟨r.result.map (fun (h, tail) => (h, ops ++ tail)), k + r.visits, r.peak⟩

-- 只有成功更新才增加深度，且从不弹出历史。停止时的深度就是峰值。
def lower (h : History) : List Instr → Report
  | [] => ⟨some (h, []), 0, h.depth⟩
  | i :: xs =>
    match step h i with
    | (none, k) => ⟨none, k, h.depth⟩
    | (some (g, ops), k) => (lower g xs).prepend ops k

theorem erase_lower (h : History) (xs : List Instr) :
    erase (lower h xs).result = Owner.lower h.env xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons i xs ih =>
    rw [lower, Owner.lower, ← erase_step]
    rcases s : step h i with ⟨_|⟨g,ops⟩, k⟩
    · rfl
    · simp only [erase, Report.prepend, Option.map_some, bind, Option.bind]
      rw [← ih]
      cases (lower g xs).result <;> rfl

-- 将计数结果接回原有活槽检查和出口比较，计数范围不包含这两个阶段。
private def evaluate (xs : List Instr) : Option (Env × Table) := do
  let (e, ops) ← erase (lower .start xs).result
  let t ← execute Table.step {} ops
  return (e, t)

def check (xs : List Instr) : Option Plan := do
  let (e, _) ← evaluate xs
  if (names (.block xs)).all (fun x => empty x == e x) then some (.block xs) else none

theorem check_eq (xs : List Instr) : check xs = Program.check (.block xs) := by
  unfold check evaluate
  rw [erase_lower]
  change (do
    let (e, _) ← evalWith Table.step Frame.start.env Frame.start.table xs
    if (names (.block xs)).all (fun x => empty x == e x) then some (Plan.block xs) else none) = _
  unfold Program.check
  rw [build]
  unfold Frame.advance
  split <;> rename_i ran <;> rw (occs := .pos [1]) [ran] <;> rfl

private theorem step_le (h : History) (i : Instr) : (step h i).2 ≤ 2 * h.depth := by
  cases i with
  | move x y =>
    have := h.lookup_le x
    have := h.lookup_le y
    simp only [step]
    split <;> simp only <;> omega
  | create x _ _ | read x | write x _ | free x =>
    have := h.lookup_le x
    simp only [step]
    omega

private theorem depth_step {h g : History} {i : Instr} {ops : List Op}
    (ok : (step h i).1 = some (g, ops)) : h.depth ≤ g.depth ∧ g.depth ≤ h.depth + 1 := by
  cases i with
  | move x y =>
    cases a : (h.lookup x).1 <;> cases b : (h.lookup y).1 <;> simp [step, a, b] at ok
    obtain ⟨rfl, _⟩ := ok
    simp [History.depth]
  | create x _ _ | read x | write x _ | free x =>
    cases a : (h.lookup x).1 <;> simp [step, a] at ok
    obtain ⟨rfl, _⟩ := ok
    simp [History.depth]

private theorem lower_le (h : History) (xs : List Instr) :
    (lower h xs).visits + xs.length ≤ xs.length * (2 * h.depth + xs.length) ∧
    (lower h xs).peak ≤ h.depth + xs.length := by
  induction xs generalizing h with
  | nil => simp [lower]
  | cons i xs ih =>
    have cost := step_le h i
    rw [lower]
    rcases s : step h i with ⟨_|⟨g,ops⟩, k⟩
    · simp only [s] at cost
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · have depth := depth_step (h := h) (i := i) (g := g) (ops := ops) (by rw [s])
      have tail := ih g
      have bound := Nat.mul_le_mul_left xs.length
        (show 2 * g.depth + xs.length ≤ (2 * h.depth + xs.length + 1) + 1 by omega)
      simp only [s] at cost
      simp only [Report.prepend, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.mul_succ] at *
      omega

theorem upper (xs : List Instr) :
    (lower .start xs).visits ≤ xs.length * (xs.length - 1) ∧
    (lower .start xs).peak ≤ xs.length := by
  have := lower_le .start xs
  simp only [History.depth, Nat.mul_zero, Nat.zero_add] at this
  rw [Nat.mul_sub, Nat.mul_one]
  omega

-- 闭合块的末条指令不可能是移交。最后一次至多查一个名字。
private theorem closed_le {h : History} {i : Instr} {xs : List Instr} {ops : List Op}
    (ok : Owner.lower h.env (i :: xs) = some (empty, ops)) :
    (lower h (i :: xs)).visits ≤ xs.length * (2 * h.depth + xs.length) + h.depth := by
  induction xs generalizing h i ops with
  | nil =>
    have last : (step h i).2 ≤ h.depth := by
      cases i with
      | move x y =>
        cases a : h.env x <;> cases b : h.env y <;> simp [Owner.lower, resolve, a, b] at ok
        have ne : y ≠ x := by rintro rfl; simp [a] at b
        have same := congrFun ok.1 y
        simp [transfer, swap, ne, a, empty] at same
      | create x _ _ | read x | write x _ | free x => exact h.lookup_le x
    rw [lower]
    rcases s : step h i with ⟨_|⟨g, head⟩, k⟩ <;>
      simpa [s, lower, Report.prepend] using last
  | cons j xs ih =>
    have cost := step_le h i
    rw [Owner.lower, ← erase_step] at ok
    rw [lower]
    rcases s : step h i with ⟨_|⟨g, head⟩, k⟩
    · simp [s, erase] at ok
    · simp [s, erase] at ok
      obtain ⟨⟨e, tail⟩, done, pair⟩ := Option.bind_eq_some_iff.mp ok
      cases pair
      have rest := ih done
      have depth := depth_step (h := h) (i := i) (g := g) (ops := head) (by rw [s])
      have bound := Nat.mul_le_mul_left xs.length
        (show 2 * g.depth + xs.length ≤ (2 * h.depth + xs.length + 1) + 1 by omega)
      simp only [s] at cost
      simp only [Report.prepend, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.mul_succ] at *
      omega

theorem accepted_upper {xs : List Instr} {q : Plan} (ok : Program.check (.block xs) = some q) :
    (lower .start xs).visits ≤ (xs.length - 1) * (xs.length - 1) := by
  rw [Program.check_iff, build] at ok
  obtain ⟨f, adv, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have ran := Frame.advance_iff.mp adv
  obtain ⟨⟨e, ops⟩, done, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨t, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases xs with
  | nil => exact Nat.le_refl _
  | cons i xs =>
    simpa [History.depth] using closed_le (h := .start) done

-- 与 bench/Check.lean 的 moves 使用相同的起点、槽、载荷和改名顺序。
def chain (n : Nat) : List Instr :=
  [.create 0 0 7] ++ (List.range n).map (fun i => .move i (i+1))

def moves (n : Nat) : List Instr := chain n ++ [.free n]

private def afterMoves : Nat → History
  | 0 => .set .start 0 (some 0)
  | n+1 => .move (afterMoves n) n (n+1)

private theorem after_depth (n : Nat) : (afterMoves n).depth = n+1 := by
  induction n <;> simp_all [afterMoves, History.depth]

-- 只有名字 n 绑定了槽 0。命中和未命中都要穿过全部交换层与最早的创建层。
private theorem after_lookup (n x : Nat) :
    (afterMoves n).lookup x = (if x = n then some 0 else none, n+1) := by
  induction n generalizing x with
  | zero => by_cases e : x = 0 <;> simp [afterMoves, History.lookup, e]
  | succ n ih =>
    simp only [afterMoves, History.lookup, ih]
    by_cases e : x = n
    · subst x
      simp [swap]
    · simp [swap, e]

private theorem chain_tail (n : Nat) (tail : List Instr) :
    lower .start (chain n ++ tail) =
      (lower (afterMoves n) tail).prepend [.create 0 7] (n * (n+1)) := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih =>
    have snoc : chain (n+1) = chain n ++ [.move n (n+1)] := by
      simp [chain, List.range_succ]
    rw [snoc, List.append_assoc, ih]
    simp [lower, step, after_lookup, afterMoves, Report.prepend]
    simp only [Nat.succ_mul, Nat.mul_succ]
    omega

theorem chain_cost (n : Nat) :
    (chain n).length = n+1 ∧ (lower .start (chain n)).visits = n * (n+1) ∧
    (lower .start (chain n)).peak = n+1 := by
  have done := chain_tail n []
  simp [lower, Report.prepend, after_depth] at done
  rw [done]
  simp [chain]

theorem moves_cost (n : Nat) :
    (moves n).length = n+2 ∧ (lower .start (moves n)).visits = (n+1) * (n+1) ∧
    (lower .start (moves n)).peak = n+2 := by
  rw [moves, chain_tail]
  simp [lower, step, after_lookup, Report.prepend, History.depth, after_depth, (chain_cost n).1]
  simp only [Nat.succ_mul, Nat.mul_succ]

theorem moves_accepted (n : Nat) :
    Program.check (.block (moves n)) = some (.block (moves n)) := by
  have cleared : ((afterMoves n).set n none).env = empty := by
    funext x
    by_cases e : x = n <;> simp [History.env, History.lookup, after_lookup, empty, e]
  rw [← check_eq, check, evaluate, moves, chain_tail]
  simp [lower, step, after_lookup, Report.prepend, erase, cleared, execute, Table.step, Table.lookup, put]

theorem chain_rejected (n : Nat) : Program.check (.block (chain n)) = none := by
  have done := chain_tail n []
  simp only [List.append_nil] at done
  rw [← check_eq, check, evaluate, done]
  have found : n ∈ names (.block (chain n)) := by
    cases n with
    | zero => simp [names, chain, touched]
    | succ n => simp [names, chain, touched, List.range_succ]
  simp [lower, Report.prepend, erase, execute, Table.step]
  exact ⟨n, found, by simp [empty, History.env, after_lookup]⟩

/-- 给定长度和输入条件，查询上界与历史峰值由同一块同时达到。 -/
def Tight (allow : List Instr → Prop) (m visits : Nat) : Prop :=
  (∀ xs, xs.length = m → allow xs →
    (lower .start xs).visits ≤ visits ∧ (lower .start xs).peak ≤ m) ∧
  ∃ xs, xs.length = m ∧ allow xs ∧
    (lower .start xs).visits = visits ∧ (lower .start xs).peak = m

theorem tight_all (m : Nat) : Tight (fun _ => True) m (m * (m - 1)) := by
  refine ⟨fun xs eq _ => eq ▸ upper xs,?_⟩
  cases m with
  | zero => exact ⟨[],rfl,trivial,rfl,rfl⟩
  | succ n =>
    obtain ⟨len,cost,space⟩ := chain_cost n
    exact ⟨_,len,trivial,cost.trans (Nat.mul_comm ..),space⟩

theorem tight_accepted (m : Nat) (size : m ≠ 1) :
    Tight (fun xs => (Program.check (.block xs)).isSome = true) m ((m - 1) * (m - 1)) := by
  constructor
  · rintro xs rfl ok
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨accepted_upper hit,(upper xs).2⟩
  · match m with
    | 0 => exact ⟨[],rfl,rfl,rfl,rfl⟩
    | 1 => contradiction
    | n+2 =>
      obtain ⟨len,cost,space⟩ := moves_cost n
      exact ⟨_,len,Option.isSome_iff_exists.mpr ⟨_,moves_accepted n⟩,cost,space⟩

theorem singleton_rejected (i : Instr) : Program.check (.block [i]) = none := by
  rw [← check_eq]
  cases i <;> simp [check,evaluate,lower,step,History.lookup,erase,execute,Table.step,empty,
    names,touched,History.env,Report.prepend]

end SHITalgebra.E.CheckCost
