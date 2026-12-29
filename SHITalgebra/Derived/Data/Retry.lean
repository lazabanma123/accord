import SHITalgebra.Derived.Data.Adopt

/-! 匹配构造结果。Err 可以在本层重试，或退出当前作用域并直接返回。
只为成功分支编译 match 后的直线块。失败位置与重试决定由外界给出。 -/
namespace SHITalgebra.Owner.Retry
open Creation Construct Adopt

-- 已撤销的旧世代可以留在堆里。仍可解析的引用必须指向活槽。
def LiveRefs (t : Table) : Prop :=
  ∀ a s, t.refs a = some s → t.live s = true

variable {st out : State} {calls : Calls} {h k : Heap} {n : Nat}

private theorem projection {xs : List Item} (wf : NoFuture h) (refs : LiveRefs (project h))
    (ran : execute Heap.step h (code xs false) = some k) : project k = project h := by
  have stack : execute Heap.step h (Unwind.trace [xs]) = some k := by
    simpa only [Unwind.flattened, List.flatten_cons, List.flatten_nil, List.append_nil] using ran
  obtain ⟨data, same, _, epoch⟩ := Unwind.rollback_stack stack
  have vacant := (Unwind.distinct_slots stack).2
  have eq : (project k).refs = (project h).refs := by
    funext a
    cases found : h.refs a with
    | none => simp [project, Heap.lookup, same, found]
    | some pair =>
      obtain ⟨s, g⟩ := pair
      by_cases current : g = h.epoch s
      · have live := refs a s (by simp [project, Heap.lookup, found, current])
        have fresh : s ∉ [xs].flatten.map Item.slot := by
          intro mem
          simp [project, vacant s mem] at live
        have kept : k.epoch s = h.epoch s := by rw [epoch, ite_eq_right fresh]
        simp [project, Heap.lookup, same, found, kept]
      · have older := Nat.lt_of_le_of_ne (wf a s g found) current
        have stale : g ≠ k.epoch s := by rw [epoch]; split <;> omega
        simp [project, Heap.lookup, same, found, current, stale]
  change Table.mk (project k).live (project k).refs = _
  rw [eq, show (project k).live = (project h).live by simp [project, data]]

-- 整张静态表回到重试点；下一轮使用实际的新堆。
theorem caught (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : LiveRefs st.table) (pass : Adopt.prepare st calls = some out)
    (lt : n < (items calls).length) :
    ∃ k, Adopt.run st calls n h = some (.error st, k) ∧
      execute Heap.step h (code ((items calls).take n) false) = some k ∧
      project k = st.table ∧ NoFuture k ∧ k.data = h.data ∧
      ∀ s, k.epoch s = if s ∈ ((items calls).take n).map Item.slot
        then h.epoch s + 1 else h.epoch s := by
  obtain ⟨last, k, run, _, names, book, final, safe, data, _, _, epoch⟩ :=
    Adopt.failed ok wf proj pass lt
  obtain ⟨back, checked⟩ := (Adopt.prepared pass).2 n lt
  have ran : execute Heap.step h (code ((items calls).take n) false) = some k := by
    cases step : execute Heap.step h (code ((items calls).take n) false) <;>
      simp [Adopt.run, pass, lt, checked, step] at run
    exact congrArg some run.2
  have same := (projection wf (proj.symm ▸ refs) ran).trans proj
  have equal : last = st := by
    change State.mk last.env last.table last.history = _
    rw [names, final.symm.trans same, book]
  subst last
  exact ⟨k, run, ran, same, safe, data, epoch⟩


structure Block where
  calls : Calls
  locals : List Name
  after : List Event

structure Plan where
  continued : State
  returned : State
  tail : List Op
  cleanup : List Op

-- locals 来自本次 return 退出的作用域。两个分支各自检查，不强求出口相同。
def prepare (st : State) (b : Block) : Option Plan := do
  let success ← Adopt.prepare st b.calls
  let (continued, tail) ← Creation.compile success b.after []
  let (returned, cleanup) ← finish st b.locals []
  return ⟨continued, returned, tail, cleanup⟩

-- 运行只用已检查的指令。more 是失败时愿意再次尝试的输入，首次成功即停止。
def drive (calls : Calls) (p : Plan) (h : Heap) (n : Nat) (more : List Nat) :
    Option (Except Heap Heap) := do
  if n < (items calls).length then
    let back ← execute Heap.step h (code ((items calls).take n) false)
    match more with
    | [] => return .error (← execute Heap.step back p.cleanup)
    | next :: rest => drive calls p back next rest
  else
    let built ← execute Heap.step h (code (items calls) true)
    return .ok (← execute Heap.step built p.tail)

variable {b : Block} {p : Plan}

theorem prepared (pass : prepare st b = some p) :
    ∃ success, Adopt.prepare st b.calls = some success ∧
      Creation.compile success b.after [] = some (p.continued, p.tail) ∧
      finish st b.locals [] = some (p.returned, p.cleanup) := by
  obtain ⟨success, work, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, after, later⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_, _⟩, exit, eq⟩ := Option.bind_eq_some_iff.mp later
  cases eq
  exact ⟨success, work, after, exit⟩

-- Err 分支直接 return。无论 match 后的指令是什么，均不会执行。
theorem skips_after (lt : n < (items calls).length) :
    drive calls p h n [] = (do
      let back ← execute Heap.step h (code ((items calls).take n) false)
      return .error (← execute Heap.step back p.cleanup)) := by
  rw [drive, ite_eq_left lt]

theorem retry_step (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : LiveRefs st.table) (pass : prepare st b = some p)
    (lt : n < (items b.calls).length) (next : Nat) (more : List Nat) :
    ∃ k, drive b.calls p h n (next :: more) = drive b.calls p k next more ∧
      project k = st.table ∧ NoFuture k ∧ k.data = h.data ∧
      ∀ s, k.epoch s = if s ∈ ((items b.calls).take n).map Item.slot
        then h.epoch s + 1 else h.epoch s := by
  obtain ⟨_, work, _⟩ := prepared pass
  obtain ⟨k, _, ran, same, safe, data, epoch⟩ := caught ok wf proj refs work lt
  refine ⟨k, ?_, same, safe, data, epoch⟩
  rw [drive, ite_eq_left lt, ran]
  rfl

def Continues (p : Plan) (result : Option (Except Heap Heap)) : Prop :=
  OK p.continued ∧ ∃ k, result = some (.ok k) ∧ project k = p.continued.table ∧ NoFuture k

def Returns (b : Block) (p : Plan) (result : Option (Except Heap Heap)) : Prop :=
  OK p.returned ∧ (∀ x ∈ b.locals, p.returned.env x = none) ∧
  ∃ k, result = some (.error k) ∧ project k = p.returned.table ∧ NoFuture k

theorem early_return (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : LiveRefs st.table) (pass : prepare st b = some p)
    (lt : n < (items b.calls).length) : Returns b p (drive b.calls p h n []) := by
  obtain ⟨_, work, _, exit⟩ := prepared pass
  obtain ⟨_, _, ran, same, safe, _⟩ := caught ok wf proj refs work lt
  obtain ⟨valid, origin, k, cleaned, final, noFuture, _⟩ := finish_sound ok safe same exit
  refine ⟨valid, ?_, k, ?_, final, noFuture⟩
  · intro x mem
    cases found : p.returned.env x with
    | none => rfl
    | some s =>
      obtain ⟨outside, _⟩ := (origin x s found).resolve_left (by simp)
      exact (outside mem).elim
  · rw [skips_after lt, ran]
    simp [cleaned]

theorem continued (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st b = some p) (le : (items b.calls).length ≤ n) (more : List Nat) :
    Continues p (drive b.calls p h n more) := by
  obtain ⟨_, work, tail, _⟩ := prepared pass
  obtain ⟨valid, _, _, _, built, same, safe⟩ :=
    commit_sound ok wf proj (Adopt.prepared work).1
  obtain ⟨final, _, k, ran, aligned, noFuture⟩ := compile_sound valid safe same tail
  refine ⟨final, k, ?_, aligned, noFuture⟩
  rw [drive, ite_eq_right (Nat.not_lt.mpr le), built]
  simp [ran]


-- 任意有限次重试只检查一个入口。同一条控制流路径只到达一个出口。
theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : LiveRefs st.table) (pass : prepare st b = some p) (n : Nat) (more : List Nat) :
    let result := drive b.calls p h n more
    if ∃ i ∈ n :: more, (items b.calls).length ≤ i then
      Continues p result else Returns b p result := by
  induction more generalizing h n with
  | nil =>
    by_cases lt : n < (items b.calls).length
    · simpa [Nat.not_le.mpr lt] using early_return ok wf proj refs pass lt
    · have le := Nat.le_of_not_lt lt
      simpa [le] using continued ok wf proj pass le []
  | cons next rest ih =>
    by_cases lt : n < (items b.calls).length
    · obtain ⟨k, step, same, safe, _⟩ := retry_step ok wf proj refs pass lt next rest
      simpa [step, Nat.not_le.mpr lt] using ih safe same next
    · have le := Nat.le_of_not_lt lt
      simpa [le] using continued ok wf proj pass le (next :: rest)

-- 从空表可达的状态自动满足引用条件。free 撤销旧别名，bind 要求目标存活。
theorem live_step {t u : Table} {op : Op} (valid : LiveRefs t)
    (pass : Table.step t op = some u) : LiveRefs u := by
  cases op with
  | create s v =>
    rw [Table.step] at pass
    split at pass
    · contradiction
    · cases pass
      intro a r bound
      have live := valid a r bound
      by_cases eq : r = s <;> simp [put, eq, live]
  | use place action =>
    cases loc : t.lookup place with
    | none => simp [Table.step, loc] at pass
    | some s =>
      cases alive : t.live s with
      | false => simp [Table.step, loc, alive] at pass
      | true =>
        simp [Table.step, loc, alive] at pass
        subst u
        cases action with
        | read | write => exact valid
        | bind dst =>
          intro a r bound
          by_cases eq : a = dst
          · simp [Table.applyAt, put, eq] at bound
            subst r
            exact alive
          · exact valid a r (by simpa [Table.applyAt, put, eq] using bound)
        | free =>
          intro a r bound
          simp only [Table.applyAt] at bound
          split at bound
          · contradiction
          · rename_i ne
            have diff : r ≠ s := fun eq => ne (eq ▸ bound)
            simp [Table.applyAt, put, diff, valid a r bound]

theorem live_reachable {t : Table} {ops : List Op}
    (pass : execute Table.step {} ops = some t) : LiveRefs t := by
  suffices ∀ (u : Table), LiveRefs u → execute Table.step u ops = some t → LiveRefs t from
    this {} (by intro a s found; cases found) pass
  clear pass
  induction ops with
  | nil => intro u valid eq; cases eq; exact valid
  | cons op rest ih =>
    intro u valid run
    obtain ⟨mid, first, tail⟩ := Option.bind_eq_some_iff.mp run
    exact ih mid (live_step valid first) tail

end SHITalgebra.Owner.Retry
