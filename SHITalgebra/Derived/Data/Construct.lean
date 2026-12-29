import SHITalgebra.Core.Storage.Creation

/-! 多个资源的顺序构造。一次尝试要么完整创建一项，要么无痕失败。
先检查所有可能的出口，运行时只走到第一个失败处。 -/
namespace SHITalgebra.Owner.Construct
open Creation Bundle

structure Item where
  src : Name
  dst : Name
  slot : Slot
  initial : Nat
  kind : Kind := .value
  provider : Option Name := none

def Item.event (i : Item) : Event :=
  match i.provider with
  | none => .root i.src i.slot i.initial i.kind
  | some p => .alloc i.src i.slot i.initial i.kind p

def fields (xs : List Item) : Fields := xs.map fun i => (i.src, i.dst)

def code (xs : List Item) (success : Bool) : List Op :=
  (xs.map fun i => Op.create i.slot i.initial) ++
    if success then [] else frees (xs.map Item.slot).reverse

deriving instance DecidableEq for Place, Action, Op

-- 用已有的作用域编译器核对这条直线代码，包括 provider、交接和清理顺序。
def path (st : State) (xs : List Item) (success : Bool) : Option State := do
  let (last, ops) ← Creation.compile st (xs.map Item.event) (if success then fields xs else [])
  if ops = code xs success ∧ (xs.map Item.slot).Nodup ∧
      (success = true → ∀ i ∈ xs, last.env i.dst = some i.slot ∧
        last.env i.src = none ∧ st.env i.dst = none)
    then some last else none

inductive Plan where
  | commit (out : State)
  | attempt (onError : State) (more : Plan)

def build (st : State) (done : List Item) : List Item → Option Plan
  | [] => return .commit (← path st done true)
  | i :: rest => do
    let fail ← path st done false
    return .attempt fail (← build st (done ++ [i]) rest)

-- n 为首次失败前成功的项数。n ≥ 项数时无失败。
def Plan.pick : Plan → Nat → State
  | .commit out, _ => out
  | .attempt fail _, 0 => fail
  | .attempt _ more, n+1 => more.pick n

variable {st out : State} {xs : List Item} {plan : Plan} {h k : Heap} {success : Bool}

theorem selected {done : List Item} (pass : build st done xs = some plan) (n : Nat) :
    path st (done ++ xs.take n) (decide (xs.length ≤ n)) = some (plan.pick n) := by
  induction xs generalizing done plan n with
  | nil =>
    obtain ⟨last, ok, eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    simpa [Plan.pick] using ok
  | cons i rest ih =>
    obtain ⟨fail, err, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨more, later, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases n with
    | zero => simpa [Plan.pick] using err
    | succ n => simpa [Plan.pick] using ih later n


theorem checked (pass : path st xs success = some out) :
    Creation.compile st (xs.map Item.event) (if success then fields xs else []) =
      some (out, code xs success) ∧ (xs.map Item.slot).Nodup ∧
    (success = true → ∀ i ∈ xs, out.env i.dst = some i.slot ∧
      out.env i.src = none ∧ st.env i.dst = none) := by
  obtain ⟨⟨last, ops⟩, compiled, tail⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at tail
  split at tail
  · rename_i valid
    cases tail
    rw [compiled, valid.1]
    exact ⟨rfl, valid.2⟩
  · contradiction

private theorem nested (i : Item) (xs : List Item) :
    code (i :: xs) false =
      .create i.slot i.initial :: (code xs false ++ [.use (.slot i.slot) .free]) := by
  simp [code, frees, List.reverse_cons]

-- 回退恢复入口数据。曾经占用的槽位推进世代，不能把旧别名复活。
theorem rollback (distinct : (xs.map Item.slot).Nodup)
    (ran : execute Heap.step h (code xs false) = some k) :
    k.data = h.data ∧ k.refs = h.refs ∧ k.acc = h.acc ∧
    ∀ s, k.epoch s = if s ∈ xs.map Item.slot then h.epoch s + 1 else h.epoch s := by
  induction xs generalizing h k with
  | nil =>
    change some h = some k at ran
    cases ran
    simp
  | cons i rest ih =>
    have ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    rw [nested, execute] at ran
    cases empty : h.data i.slot with
    | some v => simp [Heap.step, empty] at ran
    | none =>
      simp only [Heap.step, empty, Option.isSome_none, Bool.false_eq_true, ite_false,
        Option.bind, execute_append] at ran
      obtain ⟨mid, before, after⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨data, refs, acc, epoch⟩ := ih unique before
      have alive : mid.data i.slot = some i.initial := by simp [data, put]
      simp [execute, Heap.step, Heap.lookup, alive, Heap.applyAt] at after
      subst k
      refine ⟨?_, refs, acc, ?_⟩
      · funext s
        by_cases eq : s = i.slot <;> simp [put, data, eq, empty]
      · intro s
        by_cases eq : s = i.slot <;> simp [put, eq, epoch, fresh]


theorem created (distinct : (xs.map Item.slot).Nodup)
    (ran : execute Heap.step h (code xs true) = some k) :
    (∀ i ∈ xs, k.data i.slot = some i.initial) ∧
    (∀ s ∉ xs.map Item.slot, k.data s = h.data s) ∧
    k.epoch = h.epoch ∧ k.refs = h.refs ∧ k.acc = h.acc := by
  induction xs generalizing h with
  | nil =>
    change some h = some k at ran
    cases ran
    simp
  | cons i rest ih =>
    have ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    change (Heap.step h (.create i.slot i.initial)).bind
      (fun m => execute Heap.step m (code rest true)) = some k at ran
    cases empty : h.data i.slot with
    | some v => simp [Heap.step, empty] at ran
    | none =>
      simp [Heap.step, empty] at ran
      obtain ⟨values, kept, same⟩ := ih unique ran
      refine ⟨?_, ?_, same⟩
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | later
        · simp [kept _ fresh, put]
        · exact values j later
      · intro s outside
        rw [List.map_cons, List.mem_cons, not_or] at outside
        simp [kept _ outside.2, put, outside.1]

theorem restore_owners (ok : OK st) (valid : OK out) (same : out.table.live = st.table.live)
    (prior : ∀ x s, out.env x = some s → st.env x = some s) : out.env = st.env := by
  funext x
  cases before : st.env x with
  | none =>
    cases after : out.env x with
    | none => rfl
    | some s => have prev := prior x s after; simp [before] at prev
  | some s =>
    have live := (ok.owns.cover s).mpr ⟨x, before⟩
    have also : out.table.live s = true := by rw [same]; exact live
    obtain ⟨y, bound⟩ := (valid.owns.cover s).mp also
    have eq := ok.owns.unique before (prior y s bound)
    exact eq.symm ▸ bound

-- 即使调用者已有其他资源，错误出口也只撤销本次临时绑定。
theorem failure_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : path st xs false = some out) :
    OK out ∧ out.env = st.env ∧
    ∃ k, execute Heap.step h (code xs false) = some k ∧ project k = out.table ∧ NoFuture k ∧
      k.data = h.data ∧ k.refs = h.refs ∧ k.acc = h.acc ∧
      ∀ s, k.epoch s = if s ∈ xs.map Item.slot then h.epoch s + 1 else h.epoch s := by
  obtain ⟨compiled, distinct, _⟩ := checked pass
  obtain ⟨valid, origin, k, ran, final, safe⟩ := compile_sound ok wf proj compiled
  have restored := rollback distinct ran
  have same : out.table.live = st.table.live := by rw [← final, ← proj]; simp [project, restored.1]
  refine ⟨valid, restore_owners ok valid same ?_, k, ran, final, safe, restored⟩
  exact fun x s bound => (origin x s bound).resolve_left (by simp)

theorem success_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : path st xs true = some out) :
    OK out ∧
    (∀ i ∈ xs, out.env i.dst = some i.slot ∧ out.env i.src = none ∧ st.env i.dst = none) ∧
    (∀ x s, out.env x = some s → x ∈ (fields xs).map Prod.snd ∨ st.env x = some s) ∧
    ∃ k, execute Heap.step h (code xs true) = some k ∧ project k = out.table ∧ NoFuture k ∧
      (∀ i ∈ xs, k.data i.slot = some i.initial) ∧
      (∀ s ∉ xs.map Item.slot, k.data s = h.data s) ∧
      k.epoch = h.epoch ∧ k.refs = h.refs ∧ k.acc = h.acc := by
  obtain ⟨compiled, distinct, names⟩ := checked pass
  obtain ⟨valid, origin, k, ran, final, safe⟩ := compile_sound ok wf proj compiled
  exact ⟨valid, names rfl, origin, k, ran, final, safe, created distinct ran⟩


theorem first_error (pass : build st [] xs = some plan) {n : Nat} (lt : n < xs.length) :
    path st (xs.take n) false = some (plan.pick n) := by
  simpa [Nat.not_le.mpr lt] using selected pass n

theorem all_done (pass : build st [] xs = some plan) :
    path st xs true = some (plan.pick xs.length) := by
  simpa using selected pass xs.length

-- 外部用 Err/Ok 区分两个出口。none 代表整组未通过静态检查或堆不匹配。
def run (st : State) (xs : List Item) (n : Nat) (h : Heap) :
    Option (Except State State × Heap) := do
  let plan ← build st [] xs
  let k ← execute Heap.step h (code (xs.take n) (decide (xs.length ≤ n)))
  return (if n < xs.length then .error (plan.pick n) else .ok (plan.pick n), k)


theorem run_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : build st [] xs = some plan) (n : Nat) :
    let last := plan.pick n
    OK last ∧ ∃ k, project k = last.table ∧ NoFuture k ∧
      if n < xs.length then
        run st xs n h = some (.error last, k) ∧ last.env = st.env ∧ k.data = h.data ∧
        ∀ s, k.epoch s = if s ∈ (xs.take n).map Item.slot then h.epoch s + 1 else h.epoch s
      else
        run st xs n h = some (.ok last, k) ∧
        (∀ i ∈ xs, last.env i.dst = some i.slot ∧ k.data i.slot = some i.initial) ∧
        (∀ s ∉ xs.map Item.slot, k.data s = h.data s) := by
  dsimp only
  by_cases lt : n < xs.length
  · obtain ⟨valid, env, k, ran, final, safe, data, _, _, epoch⟩ :=
      failure_sound ok wf proj (first_error pass lt)
    simp only [lt, ↓reduceIte]
    exact ⟨valid, k, final, safe, by simp [run, pass, lt, Nat.not_le.mpr lt, ran], env, data, epoch⟩
  · have le := Nat.le_of_not_lt lt
    have chosen := selected pass n
    simp [List.take_of_length_le le, le] at chosen
    obtain ⟨valid, names, _, k, ran, final, safe, values, kept, _⟩ := success_sound ok wf proj chosen
    simp only [lt, ↓reduceIte]
    exact ⟨valid, k, final, safe, by simp [run, pass, lt, le, List.take_of_length_le le, ran],
      fun i mem => ⟨(names i mem).1, values i mem⟩, kept⟩


private theorem extendsHistory {i : Item} (pass : step st i.event = some out) :
    ∃ parent, out.history = st.history.add i.slot i.kind parent := by
  obtain ⟨_, book, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  cases provider : i.provider with
  | none =>
    simp [Item.event, provider, History.record] at book
    exact ⟨none, book.symm⟩
  | some x =>
    simp only [Item.event, provider, History.record] at book
    obtain ⟨p, _, alloc⟩ := Option.bind_eq_some_iff.mp book
    split at alloc
    · cases alloc; exact ⟨some p, rfl⟩
    · contradiction

private theorem retained {t : Table} (ok : OK st)
    (subset : ∀ s, t.live s = true → st.table.live s = true)
    (pass : scan st (xs.map Item.event) = some out) :
    out.history.retain t = st.history.retain t := by
  induction xs generalizing st with
  | nil => cases pass; rfl
  | cons i rest ih =>
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp pass
    have valid := (step_sound ok first).1
    obtain ⟨parent, add⟩ := extendsHistory (i := i) first
    have fresh : t.live i.slot = false := by
      have once := valid.recorded.once
      rw [add] at once
      cases live : t.live i.slot with
      | false => rfl
      | true =>
        have old := (ok.recorded.cover _).mpr (subset _ live)
        exact False.elim ((List.nodup_append.mp once).2.2 _ old _ (List.mem_singleton_self _) rfl)
    have more (s) (live : t.live s = true) : mid.table.live s = true := by
      rw [← valid.recorded.cover, add]
      exact List.mem_append_left _ ((ok.recorded.cover _).mpr (subset s live))
    rw [ih valid more later, add]
    cases parent <;> cases kind : i.kind <;> simp [History.retain, History.add, fresh]

theorem restore_history {mid inner last : State} {locals : List Name} {ops : List Op}
    (ok : OK st) (scanned : scan st (xs.map Item.event) = some mid)
    (back : inner.history = mid.history) (done : finish inner locals [] = some (last, ops))
    (same : last.table.live = st.table.live) : last.history = st.history := by
  have kept := retained (t := last.table) ok (by simp [same]) scanned
  have hist : last.history = inner.history.retain last.table := by
    obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rfl
  rw [hist, back, kept]
  have order := List.filter_eq_self.mpr (fun s => (ok.recorded.cover s).mp)
  have links : st.history.links.filter (fun e => st.table.live e.1) = st.history.links :=
    List.filter_eq_self.mpr (fun _ edge => ok.recorded.child edge)
  have providers := List.filter_eq_self.mpr ok.recorded.current
  simp [History.retain, same, order, links, providers]

-- 分配顺序、依赖边、分配器集合全部恢复，入口已有的 Arena 可以继续使用。
theorem failure_history (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : path st xs false = some out) : out.history = st.history := by
  obtain ⟨_, _, k, _, final, _, data, _⟩ := failure_sound ok wf proj pass
  have same : out.table.live = st.table.live := by rw [← final, ← proj]; simp [project, data]
  obtain ⟨mid, scanned, later⟩ := Option.bind_eq_some_iff.mp (checked pass).1
  obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨⟨last, _⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  have equal : last = out := congrArg Prod.fst (Option.some.inj eq)
  subst out
  exact restore_history ok scanned rfl done same


end SHITalgebra.Owner.Construct
