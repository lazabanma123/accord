import SHITalgebra.Core.Storage.SharedView

/-! 一次词法借用中交错执行单个资源的字节访问与其他资源的所有权交接。
底层存储固定，逻辑槽的载荷是句柄，字节由 Split.Bytes 单独解释。 -/
namespace SHITalgebra.Owner.ViewLifetime

inductive Code where
  | owner (i : Instr)
  | access (x : Name) (offset : Nat) (act : Split.Action)
  | seq (a b : Code)
  | share (x y : Name) (lo hi : Nat) (body : Code)
  | split (x : Name) (ps : Split.Pieces) (body : Code)
  deriving Repr

abbrev Event := Sum Instr Split.Event

def owners (events : List Event) : List Instr :=
  events.filterMap fun ev => match ev with | .inl i => some i | .inr _ => none

def bytes (events : List Event) : List Split.Event :=
  events.filterMap fun ev => match ev with | .inl _ => none | .inr a => some a

def views : Code → SharedView.Code
  | .owner _ => .skip
  | .access z i act => .access z i act
  | .seq a b => .seq (views a) (views b)
  | .share x y lo hi body => .share x y lo hi (views body)
  | .split x ps body => .split x ps (views body)

-- 访问焦点资源必须用有下标的 access。不能用整槽读写绕开暂停的父路径。
def names : Instr → List Name
  | .read x | .write x _ => [x]
  | i => touched i

def compile (ctx : SharedView.Context) (env : Env) : Code → Option (Env × List Event)
  | .owner i => do
    if (names i).all (fun z => ctx.writers z == .vacant) then
      let (next, _) ← resolve env i
      return (next, [.inl i])
    else none
  | .access z i act => do
    let es ← SharedView.compile ctx (.access z i act)
    return (env, es.map Sum.inr)
  | .seq a b => do
    let (mid, first) ← compile ctx env a
    let (last, rest) ← compile ctx mid b
    return (last, first ++ rest)
  | .share x y lo hi body => do
    if env y = none then
      let inner ← SharedView.share ctx x y lo hi
      compile inner env body
    else none
  | .split x ps body => do
    if ps.all (fun p => p.1.all (fun y => env y == none)) then
      let inner ← Split.enter ctx.writers x ps
      compile {ctx with writers := inner} env body
    else none

variable {ctx : SharedView.Context} {env next : Env} {code : Code} {events : List Event}
  {r : Name} {s : Slot} {h : Heap} {st : Storage.State}

-- 通过同一条混合轨迹同时连接两层。名字在出口重放一致，所有占用名均被保护。
structure Projects (ctx : SharedView.Context) (env : Env) (code : Code)
    (next : Env) (events : List Event) : Prop where
  view : SharedView.compile ctx (views code) = some (bytes events)
  replay : ∃ raw, lower env (owners events) = some (next, raw)
  held : ∀ z, ctx.writers z ≠ .vacant → ∀ i ∈ owners events, z ∉ names i

theorem projects (pass : compile ctx env code = some (next, events)) :
    Projects ctx env code next events := by
  induction code generalizing ctx env next events with
  | owner i =>
    rw [compile] at pass
    split at pass <;> try contradiction
    rename_i free
    obtain ⟨⟨mid, raw⟩, resolved, eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    refine ⟨rfl, ⟨raw, by simp [owners, lower, resolved]⟩, ?_⟩
    intro z used j mem found
    obtain rfl := List.mem_singleton.mp mem
    exact used (eq_of_beq (List.all_eq_true.mp free z found))
  | access z i act =>
    obtain ⟨es, accepted, eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    have erased : bytes (es.map Sum.inr) = es ∧ owners (es.map Sum.inr) = [] := by
      clear accepted pass
      induction es with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ ih => simp [bytes, owners] at ih ⊢; exact ih
    exact ⟨by rw [erased.1]; exact accepted, ⟨[], by rw [erased.2]; rfl⟩,
      by simp [erased.2]⟩
  | seq a b ha hb =>
    obtain ⟨⟨e, xs⟩, first, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨f, ys⟩, second, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    have p := ha first
    have q := hb second
    constructor
    · simp [views, SharedView.compile, p.view, q.view]
      simp [bytes]
    · obtain ⟨u, hu⟩ := p.replay
      obtain ⟨v, hv⟩ := q.replay
      have app : owners (xs ++ ys) = owners xs ++ owners ys := by simp [owners]
      exact ⟨u ++ v, by simp [app, lower_append, hu, hv]⟩
    · intro z used i mem
      have both : i ∈ owners xs ++ owners ys := by simpa [owners] using mem
      exact (List.mem_append.mp both).elim (p.held z used i) (q.held z used i)
  | share x y lo hi body ih =>
    rw [compile] at pass
    split at pass <;> try contradiction
    obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    have p := ih lowered
    refine ⟨by simp [views, SharedView.compile, entered, p.view], p.replay, ?_⟩
    intro z used
    apply p.held
    obtain ⟨_, _, _, _, _, rfl⟩ := SharedView.share_iff.mp entered
    simp only [SharedView.freeze, put]
    grind
  | split x ps body ih =>
    rw [compile] at pass
    split at pass <;> try contradiction
    obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    have p := ih lowered
    exact ⟨by simp [views, SharedView.compile, entered, p.view], p.replay,
      fun z used => p.held z (Split.occupied entered used)⟩

-- 不以字节数、访问次数或最后一次使用决定是否锁住名字。
theorem reserved (pass : compile ctx env code = some (next, events))
    (held : ctx.writers r ≠ .vacant) (i : Instr) (member : i ∈ owners events) :
    Borrow.Protect r true i := by
  have absent := (projects pass).held r held i member
  cases i <;> simp [names, touched, Borrow.Protect] at absent ⊢ <;> grind

-- 根名从现有所有者表解析，范围取自该槽的存储绑定。
def prepare (st : Storage.State) (env : Env) (r : Name) (body : Code) :
    Option (List Event) := do
  let s ← env r
  guard (st.table.live s)
  let (_, trace) ← compile (SharedView.start r (st.block s)) env body
  let _ ← evalWith Table.step env st.table (owners trace)
  return trace

theorem prepared (pass : prepare st env r code = some events) :
    ∃ slot next t, env r = some slot ∧
      compile (SharedView.start r (st.block slot)) env code = some (next, events) ∧
      evalWith Table.step env st.table (owners events) = some (next, t) := by
  obtain ⟨slot, bound, live⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp live
  obtain ⟨⟨e, ops⟩, compiled, last⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨after, t⟩, checked, eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  obtain ⟨raw, lo⟩ := (projects compiled).replay
  have same : e = after := by
    unfold evalWith at checked
    rw [lo] at checked
    cases ran : execute Table.step st.table raw <;> simp [ran] at checked
    exact checked.1
  subst after
  exact ⟨slot, e, t, bound, compiled, checked⟩

theorem no_transfer (pass : prepare st env r code = some events) (z : Name) :
    Instr.move r z ∉ owners events ∧ Instr.move z r ∉ owners events ∧
    Instr.free r ∉ owners events := by
  obtain ⟨_, _, _, _, compiled, _⟩ := prepared pass
  have held := (projects compiled).held r (by simp [SharedView.start, Split.single, put])
  exact ⟨fun mem => held _ mem (by simp [names, touched]),
    fun mem => held _ mem (by simp [names, touched]),
    fun mem => held _ mem (by simp [names, touched])⟩

-- 在每个混合指令边界观察所有者表和参考堆。其他槽的变化不必回滚。
theorem prefix_alive (pass : prepare st env r code = some events) (bound : env r = some s)
    (wf : NoFuture h) (entry : st.table = project h) (ok : OwnOK env st.table)
    {part : List Event} (pre : part <+: events) :
    ∃ e last, evalWith Heap.step env h (owners part) = some (e, last) ∧
      OwnOK e (project last) ∧ NoFuture last ∧ e r = some s ∧
      (last.data s).isSome = true ∧ last.epoch s = h.epoch s ∧ last.data s = h.data s := by
  obtain ⟨_, _, _, _, compiled, typed⟩ := prepared pass
  obtain ⟨rest, rfl⟩ := pre
  have app : owners (part ++ rest) = owners part ++ owners rest := by simp [owners]
  rw [app, eval_append, entry] at typed
  obtain ⟨⟨e, t⟩, first, _⟩ := Option.bind_eq_some_iff.mp typed
  rw [entry] at ok
  have guardOps : ∀ i ∈ owners part, Borrow.Protect r true i := by
    intro i mem
    apply reserved compiled (by simp [SharedView.start, Split.single, put])
    rw [app]
    exact List.mem_append_left _ mem
  obtain ⟨last, ran, name, epoch, value⟩ := Borrow.stable wf ok bound guardOps first
  obtain ⟨owns, _, other, proj, safe⟩ := Owner.sound wf ok first
  rw [ran] at other
  cases other
  subst t
  exact ⟨e, last, ran, owns, safe, name, (owns.cover s).mpr ⟨r, name⟩, epoch, value rfl⟩

theorem access_backed (pass : prepare st env r code = some events) (bound : env r = some s)
    (ok : OwnOK env st.table) (valid : Storage.Valid st)
    {ev : Split.Event} (mem : ev ∈ bytes events) :
    Split.Contains (st.block s) ev.addr ∧ st.memory ev.addr = some (st.block s).backing := by
  obtain ⟨_, _, _, found, compiled, _⟩ := prepared pass
  rw [bound] at found
  cases found
  exact SharedView.backed (valid s ((ok.cover s).mpr ⟨r, bound⟩)) (projects compiled).view ev mem

-- 实际按顺序执行，两种投影只用于证明。
structure State where
  env : Env
  heap : Heap
  data : Split.Bytes := {}

def play (initial : State) : List Event → Option State
  | [] => some initial
  | .inl i :: rest => do
    let (after, k) ← evalWith Heap.step initial.env initial.heap [i]
    play {initial with env := after, heap := k} rest
  | .inr ev :: rest => play {initial with data := Split.apply initial.data ev} rest

theorem play_eq (initial : State) (trace : List Event) :
    play initial trace =
      (evalWith Heap.step initial.env initial.heap (owners trace)).map
        (fun (e, k) => State.mk e k ((bytes trace).foldl Split.apply initial.data)) := by
  induction trace generalizing initial with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | inr ev =>
      rw [play, ih]
      rfl
    | inl i =>
      have app : owners (.inl i :: rest) = [i] ++ owners rest := rfl
      rw [play, app, eval_append]
      cases one : evalWith Heap.step initial.env initial.heap [i] with
      | none => rfl
      | some pair =>
        obtain ⟨e, k⟩ := pair
        exact ih ⟨e, k, initial.data⟩

theorem play_prefix (pass : prepare st env r code = some events) (bound : env r = some s)
    (wf : NoFuture h) (entry : st.table = project h) (ok : OwnOK env st.table)
    {part : List Event} (pre : part <+: events) (initial : Split.Bytes) :
    ∃ last, play ⟨env, h, initial⟩ part = some last ∧
      OwnOK last.env (project last.heap) ∧ NoFuture last.heap ∧
      last.env r = some s ∧ (last.heap.data s).isSome = true ∧
      last.heap.epoch s = h.epoch s ∧ last.heap.data s = h.data s ∧
      last.data = (bytes part).foldl Split.apply initial := by
  obtain ⟨e, k, ran, owns, safe, name, live, gen, kept⟩ :=
    prefix_alive pass bound wf entry ok pre
  refine ⟨⟨e, k, (bytes part).foldl Split.apply initial⟩, ?_, owns, safe, name, live, gen, kept, rfl⟩
  rw [play_eq]
  simp [ran]

-- 词法块外可直接交给已有的所有者语义。Move 和 F 是同一出口的两种后续选择。
theorem released (pass : prepare st env r code = some events) (bound : env r = some s)
    (wf : NoFuture h) (entry : st.table = project h) (ok : OwnOK env st.table)
    (initial : Split.Bytes) :
    ∃ last, play ⟨env, h, initial⟩ events = some last ∧
      (∀ z, last.env z = none →
        evalWith Heap.step last.env last.heap [.move r z] =
          some (transfer last.env r z, last.heap)) ∧
      ∃ e k, evalWith Heap.step last.env last.heap [.free r] = some (e, k) ∧
        e r = none ∧ k.data s = none ∧ k.epoch s = h.epoch s + 1 := by
  obtain ⟨last, ran, owns, safe, name, _, gen, _⟩ :=
    play_prefix pass bound wf entry ok (List.prefix_refl _) initial
  obtain ⟨e, k, _, done, exit, _⟩ := cleanup_spec [r] safe owns
  obtain ⟨gone, epoch⟩ := exit.freed s ⟨r, by simp, name⟩
  exact ⟨last, ran, fun z vacant => move_unchanged _ _ name vacant,
    e, k, by simpa [cleanup, name] using done, by simp [exit.names], gone, by rw [epoch, gen]⟩

end SHITalgebra.Owner.ViewLifetime
