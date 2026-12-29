import SHITalgebra.Core.Base.Composition

/-! 分配器的存储有效性契约。用字节地址和底层存储实例编号描述一次成功操作
前后的可用范围。编号与资源槽号独立，同一个 Arena 可以支撑多个逻辑资源。 -/
namespace SHITalgebra.Storage

abbrev Memory := Nat → Option Nat

structure Block where
  base : Nat
  size : Nat
  backing : Nat
  deriving Repr, DecidableEq

def Block.valid (r : Block) (m : Memory) : Prop :=
  ∀ i, i < r.size → m (r.base + i) = some r.backing

def Block.check (r : Block) (m : Memory) : Bool :=
  (List.range r.size).all fun i => m (r.base + i) == some r.backing

theorem Block.check_iff (r : Block) (m : Memory) : r.check m = true ↔ r.valid m := by
  simp [Block.check, Block.valid, List.all_eq_true]

-- 从底层撤销一段存储。保留的块必须与实际撤销的字节不相交。
def revoke (m : Memory) (gone : Block) : Memory :=
  fun a => if gone.base ≤ a ∧ a < gone.base + gone.size then none else m a

def Disjoint (r gone : Block) : Prop :=
  ∀ i, i < r.size → ¬ (gone.base ≤ r.base + i ∧ r.base + i < gone.base + gone.size)

theorem revoke_iff {r gone : Block} {m : Memory} (before : r.valid m) :
    r.valid (revoke m gone) ↔ Disjoint r gone := by
  constructor
  · intro after i inside overlap
    have kept := after i inside
    simp [revoke, overlap] at kept
  · intro apart i inside
    simpa [revoke, apart i inside] using before i inside

structure State where
  table : Table := {}
  slots : List Slot := []
  block : Slot → Block := fun _ => ⟨0, 0, 0⟩
  memory : Memory := fun _ => none

def Covers (st : State) : Prop :=
  ∀ s, s ∈ st.slots ↔ st.table.live s = true

def Valid (st : State) : Prop :=
  ∀ s, st.table.live s = true → (st.block s).valid st.memory

theorem empty_ok : Covers {} ∧ Valid {} := by
  simp [Covers, Valid]

-- 检查有限的活槽清单。覆盖性由逻辑转移推出，不由分配器声明。
def checkAll (st : State) : Bool :=
  st.slots.all fun s => (st.block s).check st.memory

theorem checkAll_iff {st : State} (cover : Covers st) : checkAll st = true ↔ Valid st := by
  unfold Covers at cover
  simp only [checkAll, List.all_eq_true, cover, Block.check_iff, Valid]

-- after 是分配器给出的操作后存储模型。内部操作不发出 IR 指令。
inductive Change where
  | create (s : Slot) (initial : Nat) (region : Block)
  | use (p : Place) (act : Action)
  | internal

def Change.code : Change → List Op
  | .create s n _ => [.create s n]
  | .use p a => [.use p a]
  | .internal => []

structure Proposal where
  change : Change
  after : Memory

-- 只有新建槽可以取得新绑定。存活中的旧槽不能通过修改登记的基址来掩盖失效。
def update (st : State) (p : Proposal) (t : Table) : State :=
  match p.change with
  | .create s _ r => ⟨t, s :: st.slots, put st.block s r, p.after⟩
  | .use _ _ => ⟨t, st.slots.filter t.live, st.block, p.after⟩
  | .internal => ⟨t, st.slots, st.block, p.after⟩

def step (st : State) (p : Proposal) : Option State := do
  let t ← execute Table.step st.table p.change.code
  let out := update st p t
  if checkAll out then some out else none

variable {st out : State} {p : Proposal} {t : Table}

private theorem update_spec (cover : Covers st) (ran : Fragment st.table p.change.code t) :
    Covers (update st p t) ∧ (update st p t).table = t ∧
    ∀ s, st.table.live s = true → (update st p t).block s = st.block s := by
  obtain ⟨change, after⟩ := p
  unfold Fragment at ran
  cases change with
  | internal =>
    cases ran
    exact ⟨cover, rfl, fun _ _ => rfl⟩
  | create x n r =>
    cases live : st.table.live x <;> simp [Change.code, execute, Table.step, live] at ran
    subst t
    refine ⟨?_, rfl, ?_⟩
    · intro s
      by_cases eq : s = x <;> simp [update, put, eq, cover s]
    · intro s alive
      have ne : s ≠ x := by rintro rfl; simp [live] at alive
      simp [update, put, ne]
  | use src act =>
    cases lookup : st.table.lookup src with
    | none => simp [Change.code, execute, Table.step, lookup] at ran
    | some x =>
      cases live : st.table.live x <;>
        simp [Change.code, execute, Table.step, lookup, live] at ran
      subst t
      refine ⟨?_, rfl, fun _ _ => rfl⟩
      intro s
      unfold Covers at cover
      cases act <;> by_cases eq : s = x <;>
        simp [update, Table.applyAt, put, eq, cover, live]

-- 逻辑操作成功后，接受当且仅当所有出口活槽完整有效。
theorem step_iff (cover : Covers st) (ran : Fragment st.table p.change.code t) :
    step st p = some out ↔ out = update st p t ∧ Valid out := by
  unfold Fragment at ran
  unfold step
  rw [ran]
  change (if checkAll (update st p t) then some (update st p t) else none) = _ ↔ _
  have iff := checkAll_iff (update_spec cover ran).1
  constructor
  · intro accepted
    split at accepted
    · cases accepted; exact ⟨rfl, iff.mp (by assumption)⟩
    · contradiction
  · rintro ⟨rfl, valid⟩
    exact ite_eq_left (iff.mpr valid)

theorem step_sound (cover : Covers st) (pass : step st p = some out) :
    Covers out ∧ Valid out ∧ Fragment st.table p.change.code out.table ∧
    ∀ s, st.table.live s = true → out.block s = st.block s := by
  cases ran : execute Table.step st.table p.change.code with
  | none => simp [step, ran] at pass
  | some next =>
    obtain ⟨rfl, valid⟩ := (step_iff cover ran).mp pass
    obtain ⟨inventory, same, kept⟩ := update_spec cover ran
    exact ⟨inventory, valid, same.symm ▸ ran, kept⟩

-- 一次授予整个半开区间，底层实例编号由调用方提供。这里没有地址选择策略。
def grant (m : Memory) (r : Block) : Memory :=
  fun a => if r.base ≤ a ∧ a < r.base + r.size then some r.backing else m a

-- 只用于说明区间语义。逐字节的中间结果不作为可见的分配步骤。
def grantBytes (m : Memory) (base backing : Nat) : Nat → Memory
  | 0 => m
  | n + 1 => put (grantBytes m base backing n) (base + n) (some backing)

theorem grant_eq_bytes (m : Memory) (r : Block) :
    grant m r = grantBytes m r.base r.backing r.size := by
  obtain ⟨base, size, backing⟩ := r
  induction size with
  | zero =>
    funext a
    simp only [grant, grantBytes]
    exact ite_eq_right (by omega)
  | succ n ih =>
    funext a
    change grant m ⟨base, n + 1, backing⟩ a =
      put (grantBytes m base backing n) (base + n) (some backing) a
    rw [← ih]
    simp only [grant, put]
    repeat' split
    all_goals first | rfl | omega

theorem grant_valid (m : Memory) (r : Block) : r.valid (grant m r) := by
  intro i inside
  exact ite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left inside _⟩

-- 为独立存储申请一块与所有活块不相交的区间，是满足检查的一种充分条件。
theorem create_range (cover : Covers st) (valid : Valid st) (s n : Nat) (r : Block)
    (fresh : st.table.live s = false)
    (apart : ∀ x, st.table.live x = true → Disjoint (st.block x) r) :
    ∃ next, step st ⟨.create s n r, grant st.memory r⟩ = some next ∧
      next.table.live s = true ∧ next.block s = r ∧ Valid next := by
  let t : Table := { st.table with live := put st.table.live s true }
  let req : Proposal := ⟨.create s n r, grant st.memory r⟩
  have ran : Fragment st.table req.change.code t := by
    simp [Fragment, req, Change.code, execute, Table.step, fresh, t]
  have safe : Valid (update st req t) := by
    intro x alive
    change put st.table.live s true x = true at alive
    change (put st.block s r x).valid (grant st.memory r)
    by_cases eq : x = s
    · simpa [eq, put] using grant_valid st.memory r
    · simp [put, eq] at alive ⊢
      intro i inside
      simpa [grant, apart x alive i inside] using valid x alive i inside
  exact ⟨_, (step_iff cover ran).mpr ⟨rfl, safe⟩, by simp [update, req, t, put],
    by simp [update, req, put], safe⟩

def run (initial : State) : List Proposal → Option State
  | [] => some initial
  | q :: rest => (step initial q).bind fun next => run next rest

def erase (trace : List Proposal) := trace.flatMap fun q => q.change.code

variable {trace : List Proposal}

theorem run_sound (cover : Covers st) (valid : Valid st) (pass : run st trace = some out) :
    Covers out ∧ Valid out ∧ Fragment st.table (erase trace) out.table := by
  induction trace generalizing st with
  | nil => cases pass; exact ⟨cover, valid, rfl⟩
  | cons q rest ih =>
    obtain ⟨_, first, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨inventory, safe, a, _⟩ := step_sound cover first
    obtain ⟨final, kept, b⟩ := ih inventory safe later
    exact ⟨final, kept, compose a b⟩

-- 任意切分处都能从原来的绑定访问全部有效字节，不能先破坏再修复。
theorem prefix_sound {rest : List Proposal} (cover : Covers st) (valid : Valid st)
    (pass : run st (trace ++ rest) = some out) :
    ∃ mid, run st trace = some mid ∧ Valid mid ∧ run mid rest = some out := by
  induction trace generalizing st with
  | nil => exact ⟨st, rfl, valid, pass⟩
  | cons q qs ih =>
    obtain ⟨m, first, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨inventory, safe, _⟩ := step_sound cover first
    obtain ⟨mid, earlier, kept, done⟩ := ih inventory safe later
    exact ⟨mid, by rw [run, first]; exact earlier, kept, done⟩

theorem erase_sound {h : Heap} (wf : NoFuture h) (proj : project h = st.table)
    (cover : Covers st) (valid : Valid st) (pass : run st trace = some out) :
    ∃ k, execute Heap.step h (erase trace) = some k ∧ project k = out.table ∧ NoFuture k := by
  have typed := (run_sound cover valid pass).2.2
  rw [← proj] at typed
  exact fragment_sound wf typed

-- 若释放 s 的物理实现会撤销整个绑定区间，就精确得到与其他活块不相交的条件。
theorem free_range_iff (cover : Covers st) (valid : Valid st) (s : Slot)
    (live : st.table.live s = true) :
    (step st ⟨.use (.slot s) .free, revoke st.memory (st.block s)⟩).isSome = true ↔
      ∀ x, st.table.live x = true → x ≠ s → Disjoint (st.block x) (st.block s) := by
  let t := st.table.applyAt s .free
  let req : Proposal := ⟨.use (.slot s) .free, revoke st.memory (st.block s)⟩
  have ran : Fragment st.table req.change.code t := by
    simp [Fragment, req, Change.code, execute, Table.step, Table.lookup, live, t]
  change (step st req).isSome = true ↔ _
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, pass⟩ x alive ne
    obtain ⟨rfl, after⟩ := (step_iff cover ran).mp pass
    apply (revoke_iff (valid x alive)).mp
    exact after x (by simp [update, req, t, Table.applyAt, put, ne, alive])
  · intro apart
    refine ⟨_, (step_iff cover ran).mpr ⟨rfl, ?_⟩⟩
    intro x alive
    by_cases ne : x = s
    · simp [update, req, t, Table.applyAt, put, ne] at alive
    · simp [update, req, t, Table.applyAt, put, ne] at alive
      exact (revoke_iff (valid x alive)).mpr (apart x alive ne)

end SHITalgebra.Storage
