import SHITalgebra.Core.E.Program
import SHITalgebra.Derived.Owner.Observation

/-! 在整槽所有者映射上分别撤去前提。改变保留的规则，不改变指令对名字的作用。
全保留时回到 Observation.Path，删去前提后允许出现不再满足 OwnOK 的中间映射。 -/
namespace SHITalgebra.Owner.Irredundance

inductive Rule where
  | createName | createSlot | moveSource | moveTarget
  | read | write | free | exit

-- keep r 表示检查 r。固定 put 和 transfer，尤其不能把已占目标上的交换改成覆盖。
def Checks (keep : Rule → Prop) (e : Env) : List Instr → Prop
  | [] => keep .exit → e = empty
  | .create x s _ :: xs =>
    (keep .createName → e x = none) ∧
    (keep .createSlot → ∀ y, e y ≠ some s) ∧
    Checks keep (put e x (some s)) xs
  | .move x y :: xs =>
    (keep .moveSource → (e x).isSome) ∧
    (keep .moveTarget → e y = none) ∧
    Checks keep (transfer e x y) xs
  | .read x :: xs => (keep .read → (e x).isSome) ∧ Checks keep e xs
  | .write x _ :: xs => (keep .write → (e x).isSome) ∧ Checks keep e xs
  | .free x :: xs => (keep .free → (e x).isSome) ∧ Checks keep (put e x none) xs

abbrev Accept (keep : Rule → Prop) (xs : List Instr) := Checks keep empty xs

theorem all_iff_path (e : Env) (xs : List Instr) :
    Checks (fun _ => True) e xs ↔ Observation.Path e xs empty := by
  induction xs generalizing e with
  | nil => simp [Checks, Observation.Path]
  | cons i xs ih =>
    cases i <;> simp [Checks, Observation.Path, Observation.Step, ih, and_assoc]

theorem all_iff_closed (xs : List Instr) :
    Accept (fun _ => True) xs ↔ ClosedRun xs := by
  rw [Accept, all_iff_path, closedRun_iff]
  have wf : NoFuture {} := by intro a r g hit; cases hit
  constructor
  · intro path
    obtain ⟨h, ran, _⟩ := Observation.path_sound wf empty_ok path
    exact ⟨h, ran⟩
  · rintro ⟨h, ran⟩
    exact (Observation.path_iff empty_ok xs).mpr ⟨_, eval_project wf ran⟩

theorem all_iff_check (xs : List Instr) :
    Accept (fun _ => True) xs ↔ E.Program.check (.block xs) = some (.block xs) :=
  (all_iff_closed xs).trans E.Program.block_iff.symm

variable {a b : Rule → Prop}

theorem weaken (sub : ∀ r, b r → a r) (e : Env) (xs : List Instr) :
    Checks a e xs → Checks b e xs := by
  induction xs generalizing e with
  | nil => exact fun ok h => ok (sub _ h)
  | cons i xs ih =>
    cases i <;> simp only [Checks]
    · exact fun ⟨x,s,ok⟩ => ⟨x ∘ sub _, s ∘ sub _, ih _ ok⟩
    · exact fun ⟨x,y,ok⟩ => ⟨x ∘ sub _, y ∘ sub _, ih _ ok⟩
    all_goals exact fun ⟨x,ok⟩ => ⟨x ∘ sub _, ih _ ok⟩

-- 读写取移交前的旧名，释放取已释放的名字。Move 的目标冲突用两个不同的活槽。
def witness : Rule → List Instr
  | .createName => [.create 0 7 1, .create 0 8 2, .free 0]
  | .createSlot => [.create 0 7 1, .create 1 7 2, .free 0, .free 1]
  | .moveSource => [.create 0 7 1, .move 0 1, .move 0 2, .free 1]
  | .moveTarget => [.create 0 7 1, .create 1 8 2, .move 0 1, .read 0, .free 0, .free 1]
  | .read => [.create 0 7 1, .move 0 1, .read 0, .free 1]
  | .write => [.create 0 7 1, .move 0 1, .write 0 2, .free 1]
  | .free => [.create 0 7 1, .free 0, .free 0]
  | .exit => [.create 0 7 1]

theorem witness_iff (keep : Rule → Prop) (r : Rule) :
    Accept keep (witness r) ↔ ¬keep r := by
  cases r <;>
    simp [Accept, Checks, witness, empty, put, transfer, swap, funext_iff] <;> grind

-- 在所有程序上比较接受范围，反过来就能恢复两组规则的包含关系。
theorem inclusion_iff :
    (∀ xs, Accept a xs → Accept b xs) ↔ ∀ r, b r → a r := by
  constructor
  · intro pass r hb
    apply Classical.byContradiction
    intro ha
    exact (witness_iff b r).mp (pass _ ((witness_iff a r).mpr ha)) hb
  · exact fun sub => weaken sub empty

theorem sound_iff (keep : Rule → Prop) :
    (∀ xs, Accept keep xs → ClosedRun xs) ↔ ∀ r, keep r := by
  simp only [← all_iff_closed, inclusion_iff, true_implies]

theorem remove_one (r : Rule) :
    Accept (fun q => q ≠ r) (witness r) ∧ ¬ClosedRun (witness r) ∧
    E.Program.check (.block (witness r)) = none := by
  refine ⟨(witness_iff _ r).mpr (by simp), ?_, ?_⟩
  · rw [← all_iff_closed, witness_iff]
    simp
  · cases r <;> rfl

-- 前七个例子在原参考语义下无法执行。最后一个可以执行，退出时槽 7 仍活着。
theorem witness_failure (r : Rule) (step : r ≠ .exit) : run (witness r) = none := by
  cases r <;> first | rfl | contradiction

theorem witness_leak :
    ∃ e h, run (witness .exit) = some (e,h) ∧ e 0 = some 7 ∧ h.data 7 = some 1 :=
  ⟨_, _, rfl, rfl, rfl⟩

-- 移交后经新名读写，释放后复用原名、原槽。
theorem valid_reuse :
    let xs := [Instr.create 0 7 1, .move 0 1, .write 1 2, .read 1, .free 1,
      .create 0 7 3, .free 0]
    (∀ keep, Accept keep xs) ∧
      ∃ h, run xs = some (empty,h) ∧ h.acc = 2 ∧ h.epoch 7 = 2 := by
  intro xs
  have ok : Accept (fun _ => True) xs := by
    simp [xs, Accept, Checks, put, transfer, swap, empty, funext_iff]
    grind
  refine ⟨fun _ => weaken (fun _ _ => trivial) _ _ ok, ?_⟩
  simp [xs, run, evalWith, lower, resolve, put, transfer, swap, empty, execute,
    Heap.step, Heap.lookup, Heap.applyAt, funext_iff]
  grind [put]

/-! 保留实际槽位表时，撤去创建的槽位检查结果不同。空出口和释放的存活检查
已经能反推出创建时槽位空闲。此结论不适用于允许带出活对象的前缀。 -/
namespace SlotCheck

def step (t : Table) : Op → Option Table
  | .create s _ => some {t with live := put t.live s true}
  | op => t.step op

-- 按剩余指令反推，每个有名字的槽既存活，又没有第二个名字。
private def Bound (e : Env) (t : Table) : Prop :=
  ∀ x y s, e x = some s → e y = some s → x = y ∧ t.live s = true

private theorem recover_step {e m : Env} {t v : Table} {i : Instr}
    (head : evalWith step e t [i] = some (m,v)) (bound : Bound m v) :
    Bound e t ∧ Observation.Step e i m := by
  cases i with
  | create x s n =>
    -- 创建后 x 独占 s，创建前 x 为空，所以创建前无人持有 s。
    cases fresh : e x <;> simp [evalWith, lower, resolve, execute, step, fresh] at head
    obtain ⟨rfl, rfl⟩ := head
    simp only [Observation.Step, Bound, put] at bound ⊢
    grind
  | move x y =>
    cases hx : e x <;> cases hy : e y <;>
      simp [evalWith, lower, resolve, execute, hx, hy] at head
    obtain ⟨rfl, rfl⟩ := head
    refine ⟨?_, by simp [Observation.Step, hx, hy]⟩
    intro p q s hp hq
    have ok := bound (swap x y p) (swap x y q) s
    simp only [transfer, swap_twice, hp, hq, true_implies] at ok
    exact ⟨(show Function.LeftInverse (swap x y) (swap x y) from
      swap_twice x y).injective ok.1, ok.2⟩
  | read x | write x _ | free x =>
    cases hx : e x with
    | none => simp [evalWith, lower, resolve, hx] at head
    | some s =>
      cases hs : t.live s <;>
        simp [evalWith, lower, resolve, hx, execute, step, Table.step, Table.lookup,
          hs, Table.applyAt] at head
      obtain ⟨rfl, rfl⟩ := head
      refine ⟨?_, by simp [Observation.Step, hx]⟩
      -- 读写不改绑定。释放使 s 不再存活，故释放后不能有其他名字指向 s。
      first
      | exact bound
      | simp only [Bound, put] at bound ⊢
        grind

private theorem recover {e : Env} {t u : Table} {xs : List Instr}
    (pass : evalWith step e t xs = some (empty,u)) :
    Bound e t ∧ Observation.Path e xs empty := by
  induction xs generalizing e t with
  | nil =>
    cases pass
    exact ⟨by simp [Bound, empty], rfl⟩
  | cons i xs ih =>
    rw [← List.singleton_append, eval_append] at pass
    obtain ⟨⟨m,v⟩, head, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨bound, path⟩ := ih tail
    obtain ⟨before, single⟩ := recover_step head bound
    exact ⟨before, m, single, path⟩

private theorem relaxed {t u : Table} {ops : List Op}
    (ok : execute Table.step t ops = some u) : execute step t ops = some u := by
  induction ops generalizing t with
  | nil => exact ok
  | cons i ops ih =>
    obtain ⟨v, head, tail⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨v, ?_, ih tail⟩
    cases i with
    | use => exact head
    | create s n =>
      cases h : t.live s <;> simp [Table.step, h] at head
      exact congrArg some head

theorem closed_iff (xs : List Instr) :
    (∃ u, evalWith step empty {} xs = some (empty,u)) ↔
      E.Program.check (.block xs) = some (.block xs) := by
  rw [← all_iff_check, Accept, all_iff_path]
  constructor
  · rintro ⟨u, pass⟩
    exact (recover pass).2
  · intro path
    obtain ⟨u, ok⟩ := (Observation.path_iff empty_ok xs).mp path
    obtain ⟨⟨_, ops⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, ran, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨u, by simp [evalWith, lo, relaxed ran]⟩

theorem prefix_differs :
    let xs := [Instr.create 0 7 1, .create 1 7 2]
    (evalWith step empty {} xs).isSome = true ∧ check xs = false ∧
    evalWith step empty {} (xs ++ [.free 0, .free 1]) = none :=
  ⟨rfl, rfl, rfl⟩

end SlotCheck

end SHITalgebra.Owner.Irredundance
