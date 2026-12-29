import SHITalgebra.Core.Storage.Storage
import SHITalgebra.Core.Borrow.Borrow

/-! 一块已授予的存储。用活槽的补集描述可用字节，拆分和合并无需改写存储。
假设这张表覆盖该存储上的全部子资源，调用方拥有清理它们的权利。 -/
namespace SHITalgebra.Storage.Partition

def Inside (r whole : Block) : Prop :=
  r.backing = whole.backing ∧ whole.base ≤ r.base ∧
    r.base + r.size ≤ whole.base + whole.size

instance (r whole : Block) : Decidable (Inside r whole) := by unfold Inside; infer_instance

def apart (a b : Block) : Bool :=
  a.size == 0 || b.size == 0 || a.base + a.size ≤ b.base || b.base + b.size ≤ a.base

theorem apart_iff (a b : Block) : apart a b = true ↔ Disjoint a b := by
  simp [apart, Disjoint]
  constructor
  · intro h i hi
    omega
  · intro h
    by_cases starts : a.base ≤ b.base
    · specialize h (b.base - a.base)
      omega
    · specialize h 0
      omega

def Unused (st : State) (r : Block) : Prop :=
  ∀ s, st.table.live s = true → Disjoint r (st.block s)

def available (st : State) (r : Block) : Bool :=
  st.slots.all fun s => apart r (st.block s)

variable {st out : State} {whole r : Block} {s n : Nat}

theorem available_iff (cover : Covers st) :
    available st r = true ↔ Unused st r := by
  unfold Covers at cover
  simp [available, List.all_eq_true, cover, apart_iff, Unused]

-- 只有同一底层实例的相邻两段才能这样组成整段。k 允许取两个端点。
def left (r : Block) (k : Nat) : Block := {r with size := k}
def right (r : Block) (k : Nat) : Block := ⟨r.base + k, r.size - k, r.backing⟩

theorem split_join (st : State) (r : Block) (k : Nat) (bound : k ≤ r.size) :
    Unused st r ↔ Unused st (left r k) ∧ Unused st (right r k) := by
  unfold Unused Disjoint left right
  dsimp
  constructor
  · intro free
    constructor
    · intro x live i hi
      exact free x live i (by omega)
    · intro x live i hi
      rw [Nat.add_assoc]
      exact free x live (k + i) (by omega)
  · rintro ⟨lo, hi⟩ x live i inside
    by_cases first : i < k
    · exact lo x live i first
    · have h := hi x live (i - k) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega : k ≤ i)] at h

-- 恢复全部字节只等价于没有非空活块。仅凭区间推不出所有清理责任已经履行。
theorem whole_iff (inside : ∀ x, st.table.live x = true → Inside (st.block x) whole) :
    Unused st whole ↔ ∀ x, st.table.live x = true → (st.block x).size = 0 := by
  constructor
  · intro free x alive
    obtain ⟨_, lo, hi⟩ := inside x alive
    have h := free x alive ((st.block x).base - whole.base)
    omega
  · intro zero x alive
    exact (apart_iff _ _).mp (by simp [apart, zero x alive])

-- 库可选择更强的入口契约，只约束新建的独立块。空视图不产生 create。
def positiveRequest (p : Proposal) : Bool :=
  match p.change with
  | .create _ _ r => 0 < r.size
  | _ => true

def Positive (st : State) : Prop :=
  ∀ x ∈ st.slots, 0 < (st.block x).size

theorem positive_step {p : Proposal} (before : Positive st)
    (pass : step st p = some out) (req : positiveRequest p) : Positive out := by
  unfold step at pass
  obtain ⟨t, _, exit⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at exit
  split at exit
  · cases exit
    obtain ⟨change, after⟩ := p
    cases change with
    | create slot value block =>
      intro x mem
      change x ∈ slot :: st.slots at mem
      change 0 < (put st.block slot block x).size
      by_cases eq : x = slot
      · simpa [positiveRequest, eq, put] using req
      · simpa [put, eq] using before x ((List.mem_cons.mp mem).resolve_left eq)
    | use src act =>
      intro x mem
      exact before x (List.mem_filter.mp mem).1
    | internal => exact before
  · contradiction

theorem positive_run {trace : List Proposal} (before : Positive st)
    (pass : run st trace = some out) (req : trace.all positiveRequest) : Positive out := by
  induction trace generalizing st with
  | nil => cases pass; exact before
  | cons p ps ih =>
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp req
    exact ih (positive_step before first head) rest tail

theorem positive_whole_iff (cover : Covers st) (positive : Positive st)
    (inside : ∀ x, st.table.live x = true → Inside (st.block x) whole) :
    available st whole = true ↔ st.slots = [] := by
  constructor
  · intro free
    have zero := (whole_iff inside).mp ((available_iff cover).mp free)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    exact (Nat.ne_of_gt (positive x mem)) (zero x ((cover x).mp mem))
  · intro empty
    simp [available, empty]

def issue (whole : Block) (st : State) (s n : Nat) (r : Block) : Option State :=
  if Inside r whole ∧ available st r = true then
    step st ⟨.create s n r, st.memory⟩
  else none

-- 只从已授予的字节中取得子块。没有重新授予，也不要求按地址顺序申请。
theorem issue_iff (cover : Covers st) (valid : Valid st) (backed : whole.valid st.memory) :
    issue whole st s n r = some out ↔
      Inside r whole ∧ Unused st r ∧ st.table.live s = false ∧
      out = update st ⟨.create s n r, st.memory⟩
        {st.table with live := put st.table.live s true} := by
  unfold issue
  rw [← available_iff cover]
  split
  case isFalse => grind
  rename_i safe
  obtain ⟨inside, unused⟩ := safe
  cases fresh : st.table.live s with
  | true => simp [step, Change.code, execute, Table.step, fresh]
  | false =>
    let p : Proposal := ⟨.create s n r, st.memory⟩
    let t : Table := {st.table with live := put st.table.live s true}
    have ran : Fragment st.table p.change.code t := by
      simp [Fragment, p, t, Change.code, execute, Table.step, fresh]
    have ready : Valid (update st p t) := by
      intro x alive
      change put st.table.live s true x = true at alive
      change (put st.block s r x).valid st.memory
      by_cases eq : x = s
      · simp only [eq, put, ↓reduceIte]
        intro i hi
        obtain ⟨gen, lo, stop⟩ := inside
        have h := backed (r.base + i - whole.base) (by omega)
        rwa [Nat.add_sub_of_le (by omega : whole.base ≤ r.base + i), ← gen] at h
      · simp [put, eq] at alive ⊢
        exact valid x alive
    rw [step_iff cover ran]
    simp [inside, unused, p, t] at ready ⊢
    exact fun eq => eq ▸ ready

def Separate (st : State) : Prop :=
  ∀ x y, x ≠ y → st.table.live x = true → st.table.live y = true →
    Disjoint (st.block x) (st.block y)

theorem create_separate (before : Separate st) (free : Unused st r) (s n : Nat) (m : Memory) :
    Separate (update st ⟨.create s n r, m⟩ {st.table with live := put st.table.live s true}) := by
  intro x y ne hx hy
  simp only [update, put] at hx hy ⊢
  by_cases a : x = s <;> by_cases b : y = s <;> simp [a, b] at hx hy ⊢
  · exact False.elim (ne (a.trans b.symm))
  · exact free y hy
  · rw [← apart_iff]
    have h := (apart_iff r (st.block x)).mpr (free x hx)
    simp [apart] at h ⊢
    omega
  · exact before x y ne hx hy

theorem issue_separate (cover : Covers st) (valid : Valid st) (backed : whole.valid st.memory)
    (before : Separate st) (pass : issue whole st s n r = some out) : Separate out := by
  obtain ⟨_, free, _, rfl⟩ := (issue_iff cover valid backed).mp pass
  exact create_separate before free s n _

-- 活槽清单逐个生成逻辑 F。普通块没有独立的析构行为，底层字节不变。
def releases (st : State) : List Proposal :=
  st.slots.map fun x => ⟨.use (.slot x) .free, st.memory⟩

def References (st : State) : Prop :=
  ∀ p x, st.table.refs p = some x → st.table.live x = true

theorem release_all (cover : Covers st) (valid : Valid st) (once : st.slots.Nodup)
    (refs : References st) :
    ∃ last, run st (releases st) = some last ∧ last.memory = st.memory ∧
      last.slots = [] ∧ (∀ x, last.table.live x = false) ∧
      (∀ p, last.table.refs p = none) := by
  generalize slots : st.slots = xs
  induction xs generalizing st with
  | nil =>
    have dead (x : Slot) : st.table.live x = false := by
      simpa [slots] using (cover x).symm
    refine ⟨st, by simp [releases, slots, run], rfl, slots, dead, fun p => ?_⟩
    cases hp : st.table.refs p with
    | none => rfl
    | some x => exact False.elim (Bool.false_ne_true ((dead x).symm.trans (refs p x hp)))
  | cons x xs ih =>
    have alive := (cover x).mp (by simp [slots])
    rw [slots, List.nodup_cons] at once
    let t := st.table.applyAt x .free
    let p : Proposal := ⟨.use (.slot x) .free, st.memory⟩
    let mid := update st p t
    have ran : Fragment st.table p.change.code t := by
      simp [Fragment, p, Change.code, execute, Table.step, Table.lookup, alive, t]
    have safe : Valid mid := by
      intro y hy
      change put st.table.live x false y = true at hy
      by_cases eq : y = x
      · simp [eq, put] at hy
      exact valid y (by simpa [put, eq] using hy)
    have first : step st p = some mid := (step_iff cover ran).mpr ⟨rfl, safe⟩
    have inventory := (step_sound cover first).1
    have tail : mid.slots = xs := by
      simp [mid, update, p, t, slots, Table.applyAt, put]
      intro y mem
      have ne : y ≠ x := by rintro rfl; exact once.1 mem
      simp [ne, ← cover y, slots, mem]
    have kept : References mid := by
      intro a y hy
      change (if st.table.refs a = some x then none else st.table.refs a) = some y at hy
      split at hy
      · contradiction
      have ne : y ≠ x := by grind
      change put st.table.live x false y = true
      simpa [put, ne] using refs a y hy
    obtain ⟨last, rest, mem, empty, dead, gone⟩ :=
      ih inventory safe (tail ▸ once.2) kept tail
    refine ⟨last, ?_, mem, empty, dead, gone⟩
    unfold releases at rest ⊢
    rw [slots, List.map_cons, run, first]
    rw [tail] at rest
    exact rest

-- 普通 F 已撤销旧引用。同址同槽再分配也不会替旧引用重新绑定。
theorem stale_after_reuse (cover : Covers st) (valid : Valid st) (backed : whole.valid st.memory)
    (once : st.slots.Nodup) (refs : References st) {last : State}
    (cleared : run st (releases st) = some last)
    (again : issue whole last s n r = some out) (p : Alias) (act : Action) :
    out.table.step (.use (.ref p) act) = none := by
  obtain ⟨endState, ran, mem, _, _, gone⟩ := release_all cover valid once refs
  rw [cleared] at ran
  cases ran
  obtain ⟨inventory, safe, _⟩ := run_sound cover valid cleared
  obtain ⟨_, _, _, rfl⟩ := (issue_iff inventory safe (mem.symm ▸ backed)).mp again
  simp [Table.step, Table.lookup, update, gone]

-- 把词法借用与批量清理对接。若两层描述的是同一张表，借用块的任意前缀
-- 都不可能达到整批 F 的出口。此结论也适用于不占字节的槽。
open Owner in
theorem borrow_blocks_drain {h : Heap} {l inner : Borrow.Loans} {env next : Env}
    {mode : Borrow.Mode} {x y : Name} {body : Borrow.Code} {ops part : List Instr}
    {u : Table} {mid : Env} (cover : Covers st) (valid : Valid st)
    (once : st.slots.Nodup) (refs : References st)
    (cleared : run st (releases st) = some out)
    (wf : NoFuture h) (same : st.table = project h) (ok : OwnOK env (project h))
    (entered : Borrow.enter l env mode x y = some inner)
    (pass : Borrow.compile inner env body = some (next, ops))
    (typed : evalWith Table.step env st.table ops = some (next, u))
    (pre : part <+: ops) :
    evalWith Table.step env st.table part ≠ some (mid, out.table) := by
  obtain ⟨last, ran, _, _, dead, _⟩ := release_all cover valid once refs
  rw [cleared] at ran
  cases ran
  rw [same] at typed ⊢
  intro prefixRun
  obtain ⟨⟨slot, bound⟩, _⟩ := Borrow.enter_iff.mp entered
  obtain ⟨e, k, exec, kept, _⟩ := Borrow.borrow_prefix wf ok bound entered pass typed pre
  obtain ⟨owns, _, ran, _⟩ := Owner.sound wf ok prefixRun
  rw [exec] at ran
  cases ran
  have live := (owns.cover slot).mpr ⟨l.root x, kept⟩
  exact Bool.false_ne_true ((dead slot).symm.trans live)

end SHITalgebra.Storage.Partition
