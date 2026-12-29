import SHITalgebra.Core.Storage.Storage

/-! 单个固定容量的 Arena。槽表只包含这个 Arena 中可整体回收的普通块。
分配算法本身不调用字节检查器。以下证明将成功操作映射到 Storage。 -/
namespace SHITalgebra.Arena

structure Config where
  base : Nat
  capacity : Nat

structure State where
  cursor : Nat
  generation : Nat
  store : Storage.State

def memory (c : Config) (g : Nat) : Storage.Memory :=
  Storage.grant (fun _ => none) ⟨c.base, c.capacity, g⟩

def start (c : Config) : State := ⟨0, 0, { memory := memory c 0 }⟩

def Separate (a b : Storage.Block) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

structure OK (c : Config) (a : State) : Prop where
  capacity : a.cursor ≤ c.capacity
  backing : a.store.memory = memory c a.generation
  covers : Storage.Covers a.store
  once : a.store.slots.Nodup
  refs : ∀ p s, a.store.table.refs p = some s → a.store.table.live s = true
  inside : ∀ s, a.store.table.live s = true →
    c.base ≤ (a.store.block s).base ∧
    (a.store.block s).base + (a.store.block s).size ≤ c.base + a.cursor ∧
    (a.store.block s).backing = a.generation
  separate : ∀ x y, x ≠ y → a.store.table.live x = true → a.store.table.live y = true →
    Separate (a.store.block x) (a.store.block y)

theorem start_ok (c : Config) : OK c (start c) := by
  constructor <;> simp [start, Storage.Covers]

variable {c : Config} {a b : State} {s n size align : Nat}

theorem OK.valid (ok : OK c a) : Storage.Valid a.store := by
  intro x alive i bound
  obtain ⟨lo, hi, gen⟩ := ok.inside x alive
  have cap := ok.capacity
  rw [ok.backing, gen]
  unfold memory Storage.grant
  exact ite_eq_left (by dsimp; omega)

-- 按绝对地址对齐，cursor 仍以相对基址的偏移表示。
def offset (c : Config) (a : State) (align : Nat) : Nat :=
  let rem := (c.base + a.cursor) % align
  a.cursor + if rem = 0 then 0 else align - rem

theorem aligned (c : Config) (a : State) (positive : 0 < align) :
    a.cursor ≤ offset c a align ∧ (c.base + offset c a align) % align = 0 := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  unfold offset
  dsimp only
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]
  have rem := Nat.mod_lt (c.base + a.cursor) positive
  split
  · simp [*]
  · rw [Nat.add_sub_of_le (Nat.le_of_lt rem), Nat.mod_self]

def request (c : Config) (a : State) (s n size align : Nat) : Storage.Proposal :=
  ⟨.create s n ⟨c.base + offset c a align, size, a.generation⟩, a.store.memory⟩

def alloc (c : Config) (a : State) (s n size align : Nat) : Option State :=
  let stop := offset c a align + size
  if 0 < align ∧ a.store.table.live s = false ∧ stop ≤ c.capacity then
    let t := { a.store.table with live := put a.store.table.live s true }
    some ⟨stop, a.generation, Storage.update a.store (request c a s n size align) t⟩
  else none

theorem alloc_iff : (alloc c a s n size align).isSome = true ↔
    0 < align ∧ a.store.table.live s = false ∧ offset c a align + size ≤ c.capacity := by
  simp [alloc]

theorem alloc_sound (ok : OK c a) (pass : alloc c a s n size align = some b) :
    OK c b ∧ Storage.step a.store (request c a s n size align) = some b.store ∧
    a.cursor ≤ b.cursor ∧ (b.store.block s).base % align = 0 ∧
    (b.store.block s).size = size ∧ b.store.table.live s = true := by
  unfold alloc at pass
  dsimp only at pass
  split at pass
  case isFalse => contradiction
  rename_i gate
  obtain ⟨positive, fresh, cap⟩ := gate
  cases pass
  obtain ⟨mono, exactAddr⟩ := aligned c a positive
  let r : Storage.Block := ⟨c.base + offset c a align, size, a.generation⟩
  let t := { a.store.table with live := put a.store.table.live s true }
  let next : State := ⟨offset c a align + size, a.generation,
    Storage.update a.store (request c a s n size align) t⟩
  have ran : Fragment a.store.table (request c a s n size align).change.code t := by
    simp [Fragment, request, Storage.Change.code, execute, Table.step, fresh, t]
  have prior (x : Slot) (alive : a.store.table.live x = true) :
      (a.store.block x).base + (a.store.block x).size ≤ r.base :=
    Nat.le_trans (ok.inside x alive).2.1 (Nat.add_le_add_left mono _)
  have ready : OK c next := by
    constructor
    · exact cap
    · exact ok.backing
    · intro x
      change x ∈ s :: a.store.slots ↔ put a.store.table.live s true x = true
      by_cases eq : x = s <;> simp [eq, put, ok.covers x]
    · exact List.nodup_cons.mpr ⟨by simp [ok.covers s, fresh], ok.once⟩
    · intro p x found
      change put a.store.table.live s true x = true
      by_cases eq : x = s <;> simp [put, eq, ok.refs p x found]
    · intro x alive
      change put a.store.table.live s true x = true at alive
      change c.base ≤ (put a.store.block s r x).base ∧
        (put a.store.block s r x).base + (put a.store.block s r x).size ≤
          c.base + (offset c a align + size) ∧ (put a.store.block s r x).backing = _
      by_cases eq : x = s
      · simp [put, eq, r, Nat.add_assoc, next]
      · simp only [put, ite_eq_right eq] at alive ⊢
        obtain ⟨lo, hi, gen⟩ := ok.inside x alive
        exact ⟨lo, by omega, gen⟩
    · intro x y ne hx hy
      change put a.store.table.live s true x = true at hx
      change put a.store.table.live s true y = true at hy
      change Separate (put a.store.block s r x) (put a.store.block s r y)
      by_cases ex : x = s <;> by_cases ey : y = s <;>
        simp only [put, ex, ey, ↓reduceIte] at hx hy ⊢
      · exact (ne (ex.trans ey.symm)).elim
      · exact .inr (prior y hy)
      · exact .inl (prior x hx)
      · exact ok.separate x y ne hx hy
  refine ⟨ready, (Storage.step_iff ok.covers ran).mpr ⟨rfl, ready.valid⟩,
    Nat.le_trans mono (Nat.le_add_right _ _), ?_, ?_, ?_⟩ <;>
    simp [Storage.update, request, put, exactAddr]

-- 逻辑访问沿用 Table 的实例别名规则。F 撤销绑定的有效性，不移动游标。
private def applyAt (a : State) (s : Slot) (act : Action) : State :=
  let t := a.store.table.applyAt s act
  { a with store := Storage.update a.store ⟨.use (.slot s) act, a.store.memory⟩ t }

private theorem apply_ok (ok : OK c a) (alive : a.store.table.live s = true) (act : Action) :
    OK c (applyAt a s act) := by
  have prior (x : Slot) (live : (a.store.table.applyAt s act).live x = true) :
      a.store.table.live x = true := by
    by_cases eq : x = s
    · exact eq.symm ▸ alive
    · cases act <;> simpa [Table.applyAt, put, eq] using live
  constructor
  · exact ok.capacity
  · exact ok.backing
  · intro x
    simp only [applyAt, Storage.update, List.mem_filter, ok.covers x]
    exact ⟨And.right, fun live => ⟨prior x live, live⟩⟩
  · exact List.Pairwise.filter _ ok.once
  · intro p x found
    change (a.store.table.applyAt s act).refs p = some x at found
    change (a.store.table.applyAt s act).live x = true
    cases act with
    | read | write => exact ok.refs p x found
    | bind dst =>
      by_cases eq : p = dst
      · simp [Table.applyAt, put, eq] at found
        subst x
        exact alive
      · exact ok.refs p x (by simpa [Table.applyAt, put, eq] using found)
    | free =>
      simp only [Table.applyAt] at found
      split at found
      · contradiction
      · rename_i different
        have ne : x ≠ s := by rintro rfl; contradiction
        simp [Table.applyAt, put, ne, ok.refs p x found]
  · exact fun x live => ok.inside x (prior x live)
  · exact fun x y ne hx hy => ok.separate x y ne (prior x hx) (prior y hy)

def access (a : State) (p : Place) (act : Action) : Option State := do
  let s ← a.store.table.lookup p
  if a.store.table.live s then some (applyAt a s act) else none

theorem access_sound {p : Place} {act : Action} (ok : OK c a)
    (pass : access a p act = some b) :
    OK c b ∧ Storage.step a.store ⟨.use p act, a.store.memory⟩ = some b.store ∧
    b.cursor = a.cursor ∧ b.generation = a.generation ∧ b.store.memory = a.store.memory := by
  obtain ⟨x, lookup, gate⟩ := Option.bind_eq_some_iff.mp pass
  split at gate
  case isFalse => contradiction
  rename_i alive
  cases gate
  have ready := apply_ok ok alive act
  have ran : Fragment a.store.table [.use p act] (a.store.table.applyAt x act) := by
    simp [Fragment, execute, Table.step, lookup, alive]
  refine ⟨ready, ?_, rfl, rfl, rfl⟩
  exact (Storage.step_iff (p := ⟨.use p act, a.store.memory⟩) ok.covers ran).mpr
    ⟨rfl, ready.valid⟩

-- 仅从本 Arena 的活槽清单生成内部 F。已单独释放的槽不会再出现。
private def drain (a : State) : List Slot → State
  | [] => a
  | x :: xs => drain (applyAt a x .free) xs

def releases (a : State) : List Storage.Proposal :=
  a.store.slots.map fun x => ⟨.use (.slot x) .free, a.store.memory⟩

private theorem drain_sound (ok : OK c a) :
    let d := drain a a.store.slots
    OK c d ∧ d.store.slots = [] ∧ d.generation = a.generation ∧
      Storage.run a.store (releases a) = some d.store := by
  generalize slots : a.store.slots = xs
  induction xs generalizing a with
  | nil =>
    simp [releases, slots, drain, ok, Storage.run]
  | cons x xs ih =>
    have live := (ok.covers x).mp (by simp [slots])
    have fresh : x ∉ xs := (List.nodup_cons.mp (slots ▸ ok.once)).1
    let m := applyAt a x .free
    have tail : m.store.slots = xs := by
      simp only [m, applyAt, Storage.update, slots, List.filter_cons]
      simp [Table.applyAt, put]
      intro y mem
      have ne : y ≠ x := by rintro rfl; contradiction
      simp [ne, ← ok.covers y, slots, mem]
    have pass : access a (.slot x) .free = some m := by
      simp [access, Table.lookup, live, m]
    obtain ⟨ready, first, _, _, _⟩ := access_sound ok pass
    obtain ⟨last, cleared, gen, ran⟩ := ih ready tail
    refine ⟨last, cleared, gen, ?_⟩
    unfold releases at ran ⊢
    rw [slots, List.map_cons, Storage.run, first]
    rw [tail] at ran
    exact ran

private theorem append_run {st mid out : Storage.State} {xs ys : List Storage.Proposal}
    (first : Storage.run st xs = some mid) (last : Storage.run mid ys = some out) :
    Storage.run st (xs ++ ys) = some out := by
  induction xs generalizing st with
  | nil => cases first; exact last
  | cons x xs ih =>
    obtain ⟨_, step, tail⟩ := Option.bind_eq_some_iff.mp first
    rw [List.cons_append, Storage.run, step]
    exact ih tail

-- 在最后一个 F 之后才允许更改底层存储世代。Arena 自身保留。
def reset (c : Config) (a : State) : State :=
  let d := drain a a.store.slots
  ⟨0, a.generation + 1, { d.store with memory := memory c (a.generation + 1) }⟩

def resetTrace (c : Config) (a : State) : List Storage.Proposal :=
  releases a ++ [⟨.internal, memory c (a.generation + 1)⟩]

theorem reset_sound (ok : OK c a) :
    OK c (reset c a) ∧ Storage.run a.store (resetTrace c a) = some (reset c a).store ∧
    (reset c a).cursor = 0 ∧ (reset c a).generation = a.generation + 1 ∧
    (∀ x, (reset c a).store.table.live x = false) ∧
    ∀ p, (reset c a).store.table.refs p = none := by
  let d := drain a a.store.slots
  obtain ⟨ready, empty, _, ran⟩ := drain_sound ok
  have dead (x : Slot) : d.store.table.live x = false := by
    apply Bool.eq_false_iff.mpr
    intro alive
    have mem := (ready.covers x).mpr alive
    simp [empty] at mem
  have cleared : OK c (reset c a) := by
    refine ⟨Nat.zero_le _, rfl, ready.covers, ready.once, ready.refs, ?_, ?_⟩
    · intro x live
      have bad : false = true := (dead x).symm.trans live
      contradiction
    · intro x y _ live
      have bad : false = true := (dead x).symm.trans live
      contradiction
  refine ⟨cleared, append_run ran ?_, rfl, rfl, dead, ?_⟩
  · let p : Storage.Proposal := ⟨.internal, memory c (a.generation + 1)⟩
    have done : Storage.step d.store p = some (reset c a).store :=
      (Storage.step_iff (p := p) (t := d.store.table) ready.covers rfl).mpr ⟨rfl, cleared.valid⟩
    change Storage.run d.store [p] = _
    rw [Storage.run, done]
    rfl
  · intro p
    change d.store.table.refs p = none
    cases found : d.store.table.refs p with
    | none => rfl
    | some x =>
      have live := ready.refs p x found
      rw [dead x] at live
      contradiction

-- Reset 之后的逻辑表和游标与初始状态相同。存储世代和旧槽的历史无需相同。
theorem reset_projection (ok : OK c a) :
    (reset c a).store.table = (start c).store.table ∧
    (reset c a).cursor = (start c).cursor ∧ (reset c a).store.slots = [] := by
  obtain ⟨ready, _, _, _, dead, absent⟩ := reset_sound ok
  refine ⟨?_, rfl, ?_⟩
  · change Table.mk (reset c a).store.table.live (reset c a).store.table.refs =
      Table.mk (fun _ => false) (fun _ => none)
    exact (Table.mk.injEq ..).mpr ⟨funext dead, funext absent⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x
    simp [ready.covers x, dead]

-- 即便立即复用同一槽号和地址，未重新绑定的旧别名也无法访问新实例。
theorem reset_reuse (ok : OK c a) (pass : alloc c (reset c a) s n size align = some b)
    (p : Alias) (act : Action) : access b (.ref p) act = none := by
  have absent := (reset_sound ok).2.2.2.2.2 p
  unfold alloc at pass
  dsimp only at pass
  split at pass
  · cases pass
    simp [access, Table.lookup, Storage.update, request, absent]
  · contradiction

-- 事件是底层操作。测试用 trace 记录动作与参考存储的对应关系。
inductive Event where
  | alloc (s : Slot) (initial size align : Nat)
  | use (p : Place) (act : Action)
  | reset

def step (c : Config) (a : State) : Event → Option (State × List Storage.Proposal)
  | .alloc x v len alignment => do
    let next ← alloc c a x v len alignment
    return (next, [request c a x v len alignment])
  | .use p act => do
    let next ← access a p act
    return (next, [⟨.use p act, a.store.memory⟩])
  | .reset => some (reset c a, resetTrace c a)

def run (c : Config) (a : State) : List Event → Option (State × List Storage.Proposal)
  | [] => some (a, [])
  | e :: es => do
    let (mid, first) ← step c a e
    let (last, rest) ← run c mid es
    return (last, first ++ rest)

variable {trace : List Storage.Proposal} {events : List Event}

theorem step_sound {e : Event} (ok : OK c a) (pass : step c a e = some (b, trace)) :
    OK c b ∧ Storage.run a.store trace = some b.store := by
  cases e with
  | reset =>
    cases pass
    exact ⟨(reset_sound ok).1, (reset_sound ok).2.1⟩
  | alloc x v len alignment =>
    obtain ⟨_, built, eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨ready, ran, _⟩ := alloc_sound ok built
    exact ⟨ready, by rw [Storage.run, ran]; rfl⟩
  | use p act =>
    obtain ⟨_, accessed, eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨ready, ran, _⟩ := access_sound ok accessed
    exact ⟨ready, by rw [Storage.run, ran]; rfl⟩

theorem run_sound (ok : OK c a) (pass : run c a events = some (b, trace)) :
    OK c b ∧ Storage.run a.store trace = some b.store := by
  induction events generalizing a trace with
  | nil => cases pass; exact ⟨ok, rfl⟩
  | cons e es ih =>
    obtain ⟨⟨_, _⟩, first, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨ready, ran⟩ := step_sound ok first
    obtain ⟨last, done⟩ := ih ready rest
    exact ⟨last, append_run ran done⟩

theorem erase_sound {h : Heap} (wf : NoFuture h) (proj : project h = a.store.table)
    (ok : OK c a) (pass : run c a events = some (b, trace)) :
    ∃ k, execute Heap.step h (Storage.erase trace) = some k ∧
      project k = b.store.table ∧ NoFuture k :=
  Storage.erase_sound wf proj ok.covers ok.valid (run_sound ok pass).2

end SHITalgebra.Arena
