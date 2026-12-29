import SHITalgebra.Core.Storage.Order
import SHITalgebra.Core.Owner.Binding

/-! 从没有 free 的直线块生成创建记录。root 表示独立存储，alloc 必须给出
提供存储的当前名字。槽位由 IR 指定，分配器契约与地址稳定性由上游保证。 -/
namespace SHITalgebra.Owner.Creation
open Bundle

inductive Kind where
  | allocator
  | value
  deriving DecidableEq

inductive Event where
  | root (x : Name) (s : Slot) (initial : Nat) (kind : Kind)
  | alloc (x : Name) (s : Slot) (initial : Nat) (kind : Kind) (provider : Name)
  | move (src dst : Name)
  | read (x : Name)
  | write (x : Name) (value : Nat)

def Event.instr : Event → Instr
  | .root x s v _ | .alloc x s v _ _ => .create x s v
  | .move x y => .move x y
  | .read x => .read x
  | .write x v => .write x v

structure History where
  created : List Slot := []
  links : Links := []
  allocators : List Slot := []
  deriving Repr, DecidableEq

structure History.OK (b : History) (t : Table) : Prop where
  cover : ∀ s, s ∈ b.created ↔ t.live s = true
  once : b.created.Nodup
  age : b.created.Pairwise (fun c p => (c, p) ∉ b.links)
  child : ∀ ⦃c p⦄, (c, p) ∈ b.links → t.live c = true
  valid : Valid b.links t
  unique : ∀ ⦃c p q⦄, (c, p) ∈ b.links → (c, q) ∈ b.links → p = q
  distinct : ∀ ⦃c p⦄, (c, p) ∈ b.links → c ≠ p
  provider : ∀ ⦃c p⦄, (c, p) ∈ b.links → p ∈ b.allocators
  current : ∀ p ∈ b.allocators, t.live p = true

def History.add (b : History) (s : Slot) (kind : Kind) (parent : Option Slot) : History where
  created := b.created ++ [s]
  links := match parent with
    | none => b.links
    | some p => (s, p) :: b.links
  allocators := if kind = .allocator then s :: b.allocators else b.allocators

def History.record (b : History) (env : Env) : Event → Option History
  | .root _ s _ kind => some (b.add s kind none)
  | .alloc _ s _ kind viaName => do
    let p ← env viaName
    if p ∈ b.allocators then some (b.add s kind (some p)) else none
  | .move _ _ | .read _ | .write _ _ => some b

variable {b : History} {t u : Table} {s : Slot}

private theorem History.OK.add {parent : Option Slot} {kind : Kind} (ok : b.OK t)
    (fresh : t.live s = false) (provider : ∀ p, parent = some p → p ∈ b.allocators)
    (update : u.live = put t.live s true) : (b.add s kind parent).OK u := by
  have absent : s ∉ b.created := by simp [ok.cover, fresh]
  have lift (r : Slot) (hr : t.live r = true) : u.live r = true := by
    simp [update, put, hr]
  have edges (c p : Slot) : (c, p) ∈ (b.add s kind parent).links ↔
      (c = s ∧ parent = some p) ∨ (c, p) ∈ b.links := by
    cases parent <;> simp [History.add, eq_comm]
  have old {c p : Slot} (e : (c, p) ∈ b.links) : c ≠ s ∧ p ≠ s := by
    have hc := ok.child e
    have hp := ok.valid e hc
    exact ⟨fun h => by simp [h, fresh] at hc, fun h => by simp [h, fresh] at hp⟩
  constructor
  · intro r
    by_cases h : r = s <;> simp [History.add, h, ok.cover, update, put]
  · simpa [History.add, List.nodup_append, ok.once] using
      (show ∀ r ∈ b.created, r ≠ s from fun _ mem eq => absent (eq ▸ mem))
  · apply List.pairwise_append.mpr
    refine ⟨ok.age.imp_of_mem ?_, List.pairwise_singleton _ _, ?_⟩
    · intro c p hc _ ne hit
      rcases (edges c p).mp hit with ⟨rfl, _⟩ | edge
      · exact absent hc
      · exact ne edge
    · intro c hc p hp hit
      obtain rfl := List.mem_singleton.mp hp
      rcases (edges c p).mp hit with ⟨rfl, _⟩ | edge
      · exact absent hc
      · exact (old edge).2 rfl
  · intro c p edge
    rcases (edges c p).mp edge with ⟨rfl, _⟩ | prior
    · simp [update, put]
    · exact lift _ (ok.child prior)
  · intro c p edge _
    rcases (edges c p).mp edge with ⟨_, eq⟩ | prior
    · exact lift _ (ok.current p (provider p eq))
    · exact lift _ (ok.valid prior (ok.child prior))
  · intro c p q e f
    rcases (edges c p).mp e with ⟨eq, hp⟩ | a <;>
      rcases (edges c q).mp f with ⟨eq', hq⟩ | d
    · exact Option.some.inj (hp.symm.trans hq)
    · exact ((old d).1 eq).elim
    · exact ((old a).1 eq').elim
    · exact ok.unique a d
  · intro c p edge
    rcases (edges c p).mp edge with ⟨rfl, eq⟩ | oldEdge
    · have live := ok.current p (provider p eq)
      intro same
      rw [← same, fresh] at live
      contradiction
    · exact ok.distinct oldEdge
  · intro c p edge
    have known : p ∈ b.allocators := by
      rcases (edges c p).mp edge with ⟨_, eq⟩ | prior
      · exact provider p eq
      · exact ok.provider prior
    simp [History.add]
    split <;> simp [known]
  · intro p mem
    by_cases same : p = s
    · simp [update, put, same]
    apply lift p (ok.current p ?_)
    cases kind <;> simpa [History.add, same] using mem

-- 每条依赖边严格回到更早创建的槽，任意深度的父链都不能成环。
theorem History.OK.older {c p : Slot} (ok : b.OK t) (edge : (c, p) ∈ b.links) :
    b.created.idxOf p < b.created.idxOf c := by
  have hc := List.idxOf_lt_length_iff.mpr ((ok.cover c).mpr (ok.child edge))
  have hp := List.idxOf_lt_length_iff.mpr ((ok.cover p).mpr (ok.valid edge (ok.child edge)))
  rcases Nat.lt_trichotomy (b.created.idxOf p) (b.created.idxOf c) with yes | eq | wrong
  · exact yes
  · have same := congrArg (fun i => b.created[i]?) eq
    simp only [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hc,
      List.getElem_idxOf hp, List.getElem_idxOf hc] at same
    exact (ok.distinct edge (Option.some.inj same.symm)).elim
  · have impossible := List.pairwise_iff_getElem.mp ok.age _ _ hc hp wrong
    rw [List.getElem_idxOf hc, List.getElem_idxOf hp] at impossible
    exact (impossible edge).elim

theorem History.OK.acyclic {c p : Slot} (ok : b.OK t) (edge : (c, p) ∈ b.links) :
    ¬ Needs b.links p c := by
  have rank (r : Slot) (path : Needs b.links p r) : b.created.idxOf r ≤ b.created.idxOf p := by
    induction path with
    | self => exact Nat.le_refl _
    | parent _ e ih => exact Nat.le_trans (Nat.le_of_lt (ok.older e)) ih
  exact fun path => Nat.not_le_of_lt (ok.older edge) (rank c path)

structure State where
  env : Env := empty
  table : Table := {}
  history : History := {}

structure OK (st : State) : Prop where
  owns : OwnOK st.env st.table
  recorded : st.history.OK st.table

theorem start_ok : OK {} where
  owns := empty_ok
  recorded := by constructor <;> simp [Valid]

def step (st : State) (i : Event) : Option State := do
  let book ← st.history.record st.env i
  let (env, t) ← evalWith Table.step st.env st.table [i.instr]
  return ⟨env, t, book⟩

def scan (st : State) : List Event → Option State
  | [] => some st
  | i :: rest => (step st i).bind fun next => scan next rest

variable {st next : State} {i : Event} {body : List Event}

-- 精确记录分配当时的父槽。只证明出口是一片无环森林还不足以排除丢边。
theorem alloc_origin {x provider : Name} {n : Nat} {kind : Kind}
    (pass : step st (.alloc x s n kind provider) = some next) :
    ∃ p, st.env provider = some p ∧ p ∈ st.history.allocators ∧
      next.history.created = st.history.created ++ [s] ∧
      next.history.links = (s, p) :: st.history.links := by
  obtain ⟨_, book, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  rw [History.record] at book
  obtain ⟨p, bound, gate⟩ := Option.bind_eq_some_iff.mp book
  split at gate
  · cases gate; exact ⟨p, bound, by assumption, rfl, rfl⟩
  · contradiction

theorem scan_keeps_edge {c p : Slot} (pass : scan st body = some next)
    (edge : (c, p) ∈ st.history.links) : (c, p) ∈ next.history.links := by
  induction body generalizing st with
  | nil => cases pass; exact edge
  | cons i rest ih =>
    obtain ⟨m, first, later⟩ := Option.bind_eq_some_iff.mp pass
    apply ih later
    cases i with
    | alloc =>
      obtain ⟨_, _, _, _, links⟩ := alloc_origin first
      rw [links]
      exact List.mem_cons_of_mem _ edge
    | root | move | read | write =>
      obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp first
      cases eq
      exact edge

private theorem recorded_step {e : Env} {hist : History} {ops : List Op} (ok : OK st)
    (book : st.history.record st.env i = some hist)
    (lo : resolve st.env i.instr = some (e, ops)) (ran : execute Table.step st.table ops = some u) :
    hist.OK u := by
  cases i with
  | root x r n _ | alloc x r n _ _ =>
    simp [Event.instr, resolve] at lo
    obtain ⟨_, rfl, rfl⟩ := lo
    cases live : st.table.live r <;> simp [execute, Table.step, live] at ran
    subst u
    rw [History.record] at book
    first
    | cases book; exact ok.recorded.add live (by simp) rfl
    | obtain ⟨p, _, gate⟩ := Option.bind_eq_some_iff.mp book
      split at gate
      case isFalse => contradiction
      cases gate
      apply ok.recorded.add live _ rfl
      intro q eq
      cases eq
      assumption
  | move x y =>
    cases hx : st.env x <;> cases hy : st.env y <;>
      simp [Event.instr, resolve, hx, hy] at lo
    obtain ⟨rfl, rfl⟩ := lo
    cases ran
    cases book
    exact ok.recorded
  | read x | write x _ =>
    cases hx : st.env x <;> simp [Event.instr, resolve, hx] at lo
    obtain ⟨rfl, rfl⟩ := lo
    have live := (ok.owns.cover _).mpr ⟨x, hx⟩
    simp [execute, Table.step, Table.lookup, Table.applyAt, live] at ran
    subst u
    cases book
    exact ok.recorded

theorem step_sound (ok : OK st) (pass : step st i = some next) :
    OK next ∧ evalWith Table.step st.env st.table [i.instr] = some (next.env, next.table) := by
  obtain ⟨_, book, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, checked, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  refine ⟨?_, checked⟩
  cases lo : resolve st.env i.instr with
  | none => simp [evalWith, lower, lo] at checked
  | some pair =>
    obtain ⟨e, ops⟩ := pair
    cases ran : execute Table.step st.table ops <;> simp [evalWith, lower, lo, ran] at checked
    obtain ⟨rfl, rfl⟩ := checked
    exact ⟨resolve_preserves ok.owns lo ran, recorded_step ok book lo ran⟩

theorem scan_sound (ok : OK st) (pass : scan st body = some next) :
    OK next ∧ evalWith Table.step st.env st.table (body.map Event.instr) =
      some (next.env, next.table) := by
  induction body generalizing st with
  | nil => cases pass; exact ⟨ok, rfl⟩
  | cons i rest ih =>
    obtain ⟨_, first, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ok', ran⟩ := step_sound ok first
    obtain ⟨ok'', done⟩ := ih ok' later
    refine ⟨ok'', ?_⟩
    rw [List.map_cons, ← List.singleton_append, eval_append, ran]
    exact done

-- 只在已检查的出口收缩记录。先用旧边检查存活性，不能提前删除指向死父槽的边。
def History.retain (b : History) (t : Table) : History :=
  ⟨b.created.filter t.live, b.links.filter (fun e => t.live e.1), b.allocators.filter t.live⟩

theorem History.OK.retain (ok : b.OK t) (subset : ∀ r, u.live r = true → t.live r = true)
    (valid : Valid b.links u) : (b.retain u).OK u := by
  constructor
  · intro r
    simp only [History.retain, List.mem_filter, ok.cover]
    exact ⟨And.right, fun live => ⟨subset r live, live⟩⟩
  · exact List.Pairwise.filter _ ok.once
  · exact (ok.age.filter u.live).imp fun ne edge => ne (List.mem_filter.mp edge).1
  · intro c p edge
    exact (List.mem_filter.mp edge).2
  · intro c p edge live
    exact valid (List.mem_filter.mp edge).1 live
  · intro c p q left right
    exact ok.unique (List.mem_filter.mp left).1 (List.mem_filter.mp right).1
  · intro c p edge
    exact ok.distinct (List.mem_filter.mp edge).1
  · intro c p edge
    obtain ⟨old, live⟩ := List.mem_filter.mp edge
    exact List.mem_filter.mpr ⟨ok.provider old, valid old live⟩
  · intro p mem
    exact (List.mem_filter.mp mem).2

def finish (st : State) (locals : List Name) (fields : Fields) : Option (State × List Op) := do
  let (e, ops) ← generate st.history.links st.env st.table st.history.created locals fields
  let t ← execute Table.step st.table ops
  return (⟨e, t, st.history.retain t⟩, ops)

variable {fields : Fields} {locals : List Name} {ops : List Op} {h : Heap}

theorem finish_edges {c p : Slot} (pass : finish st locals fields = some (next, ops)) :
    (c, p) ∈ next.history.links ↔ (c, p) ∈ st.history.links ∧ next.table.live c = true := by
  obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact List.mem_filter

-- 对调用者可见的绑定要么由字段交接产生，要么是原来就存在的外部名字。
def Origin (env last : Env) (locals : List Name) (fields : Fields) : Prop :=
  ∀ x r, last x = some r → x ∈ fields.map Prod.snd ∨ (x ∉ locals ∧ env x = some r)

private theorem destinations (fs : Fields) : bindings (moves fs) = fs.map Prod.snd := by
  induction fs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x, y⟩ := pair
    exact congrArg (y :: ·) ih

theorem finish_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : finish st locals fields = some (next, ops)) :
    OK next ∧ Origin st.env next.env locals fields ∧
    ∃ k, execute Heap.step h ops = some k ∧ project k = next.table ∧ NoFuture k ∧
      ∀ x y, (x, y) ∈ fields → Returned st.history.links st.env h next.env k x y := by
  obtain ⟨⟨e, code⟩, gen, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨out, typed, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨accepted, cover, _⟩ := generate_sound ok.owns gen
  have owns := ok.owns
  rw [← proj] at accepted owns typed
  obtain ⟨m, k, moved, _, ran, same, exit, final, safe, valid, returned⟩ :=
    handoff_sound wf owns accepted
  rw [same] at typed
  cases typed
  have subset (r : Slot) (live : (project k).live r = true) : st.table.live r = true := by
    rw [← proj]
    by_cases freed : localSlot m (owners st.env locals st.history.created.reverse) r
    · simp [project, (exit.freed r freed).1] at live
    · simpa [project, (exit.kept r freed).1] using live
  refine ⟨⟨final, ok.recorded.retain subset valid⟩, ?_, k, ran, rfl, safe, returned⟩
  intro x r bound
  change e x = some r at bound
  rw [exit.names] at bound
  split at bound
  · contradiction
  have erased := (moveAll_sound owns moved).1
  rcases binding_origin erased bound with result | prior
  · exact .inl (by rwa [destinations] at result)
  · right
    exact ⟨fun mem => ‹x ∉ owners st.env locals st.history.created.reverse›
      ((cover x mem).resolve_left (by simp [prior])), prior⟩

-- 块体无释放原语。名字来自已解析的绑定，槽位和边来自 scan。
def compile (st : State) (body : List Event) (fields : Fields) : Option (State × List Op) := do
  let mid ← scan st body
  let (_, start) ← lower st.env (body.map Event.instr)
  let (last, tail) ← finish mid (bindings (body.map Event.instr)) fields
  return (last, start ++ tail)

theorem compile_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st body fields = some (next, ops)) :
    OK next ∧ (∀ x r, next.env x = some r → x ∈ fields.map Prod.snd ∨ st.env x = some r) ∧
    ∃ k, execute Heap.step h ops = some k ∧ project k = next.table ∧ NoFuture k := by
  obtain ⟨mid, scanned, later⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨e, start⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨⟨last, tail⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨good, checked⟩ := scan_sound ok scanned
  have own := ok.owns
  rw [← proj] at checked own
  obtain ⟨_, before, ran, same, safe⟩ := Owner.sound wf own checked
  cases exec : execute Heap.step h start <;> simp [evalWith, lo, exec] at ran
  obtain ⟨rfl, rfl⟩ := ran
  obtain ⟨valid, origin, k, after, final, noFuture, _⟩ := finish_sound good safe same done
  refine ⟨valid, ?_, k, ?_, final, noFuture⟩
  · intro x r bound
    rcases origin x r bound with yes | ⟨outside, earlier⟩
    · exact .inl yes
    · exact .inr ((binding_origin lo earlier).resolve_left outside)
  · rw [execute_append, exec]
    exact after

theorem closed_empty (pass : compile {} body [] = some (next, ops)) :
    ∃ k, SHITalgebra.run ops = some k ∧ ∀ s, k.data s = none := by
  obtain ⟨ok, origin, k, ran, eq, _⟩ :=
    compile_sound (h := {}) start_ok (by intro a s g found; cases found) rfl pass
  refine ⟨k, ran, ?_⟩
  intro s
  cases live : k.data s
  · rfl
  obtain ⟨x, bound⟩ := (ok.owns.cover s).mp (by rw [← eq]; simp [project, live])
  have impossible := origin x s bound
  simp [empty] at impossible

end SHITalgebra.Owner.Creation
