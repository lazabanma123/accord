import SHITalgebra.Derived.Data.Retry
import SHITalgebra.Derived.Data.Dispatch
import SHITalgebra.Derived.Data.Deferred

/-! Ok 和 Err 都可以携带资源。最后一次选中的分支先产生载荷，
再用同一个作用域出口交接结果并清理余下的局部资源。 -/
namespace SHITalgebra.Owner.ResultExit
open Creation Bundle Dispatch Adopt

structure Branch where
  body : List Event := []
  fields : Fields := []

structure Block where
  calls : Calls
  locals : List Name
  arms : Cases Branch

-- 退出时仍有所有者的局部名。已移动的旧名没有清理责任。
def layout (st : State) (locals : List Name) : Aggregate.Value :=
  locals.foldr (fun x v => if (st.env x).isSome then .pair (.owned x) v else v) .plain

def Branch.locals (a : Branch) (outer : List Name) :=
  outer ++ bindings (a.body.map Event.instr)

def emit (st : State) (outer : List Name) (a : Branch) : Option (State × List Op) := do
  let mid ← scan st a.body
  let (_, head) ← lower st.env (a.body.map Event.instr)
  let v := layout mid (a.locals outer)
  let (last, tail) ← Aggregate.close mid (a.locals outer) v (Deferred.unpack v) a.fields
  return (last, head ++ tail)

def Block.owners (b : Block) : Tag → List Name
  | .ok => b.locals ++ received (items b.calls)
  | .err => b.locals

-- 复用 Retry 的分派。tail 和 cleanup 现均为完整的分支出口代码。
def prepare (st : State) (b : Block) : Option Retry.Plan := do
  let ready ← Adopt.prepare st b.calls
  let (success, left) ← emit ready (b.owners .ok) b.arms.ok
  let (failure, right) ← emit st (b.owners .err) b.arms.err
  return ⟨success, failure, left, right⟩

variable {st out : State} {outer : List Name} {a : Branch} {ops : List Op}
  {b : Block} {p : Retry.Plan} {h : Heap} {n : Nat}

theorem prepared (pass : prepare st b = some p) :
    ∃ ready, Adopt.prepare st b.calls = some ready ∧
      emit ready (b.owners .ok) b.arms.ok = some (p.continued, p.tail) ∧
      emit st (b.owners .err) b.arms.err = some (p.returned, p.cleanup) := by
  obtain ⟨ready, work, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, left, tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_, _⟩, right, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨ready, work, left, right⟩

-- before 是选中分支的构造代码完成后、开始 Move 前的堆。
def Delivered (mid : State) (before : Heap) (locals : List Name) (fields : Fields)
    (last : State) (k : Heap) : Prop :=
  (∀ x ∈ locals, last.env x = none) ∧
  (∀ x y, (x,y) ∈ fields → Returned mid.history.links mid.env before last.env k x y) ∧
  (∀ x ∈ locals, x ∉ fields.map Prod.fst → ∀ s, mid.env x = some s →
    k.data s = none ∧ k.epoch s = before.epoch s + 1)

theorem emit_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : emit st outer a = some (out, ops)) :
    OK out ∧ ∃ mid before k, scan st a.body = some mid ∧
      evalWith Heap.step st.env h (a.body.map Event.instr) = some (mid.env, before) ∧
      execute Heap.step h ops = some k ∧ project k = out.table ∧ NoFuture k ∧
      Delivered mid before (a.locals outer) a.fields out k := by
  obtain ⟨mid, scanned, later⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, head⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨⟨_, tail⟩, closed, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨good, typed⟩ := scan_sound ok scanned
  have own := ok.owns
  rw [← proj] at typed own
  obtain ⟨_, before, ran, same, safe⟩ := Owner.sound wf own typed
  have body := ran
  cases exec : execute Heap.step h head <;> simp [evalWith, lo, exec] at ran
  obtain ⟨rfl, rfl⟩ := ran
  obtain ⟨valid, origin, k, exit, final, noFuture, freed, returned⟩ :=
    Aggregate.close_sound good safe same closed
  obtain ⟨covers, _, done⟩ := Aggregate.checked closed
  obtain ⟨⟨_, _⟩, gen, _⟩ := Option.bind_eq_some_iff.mp done
  simp only [generate] at gen
  split at gen
  · rename_i gates
    refine ⟨valid, mid, _, k, scanned, body, ?_, final, noFuture, ?_, returned, ?_⟩
    · rw [execute_append, exec]
      exact exit
    · intro x localName
      cases found : out.env x with
      | none => rfl
      | some s =>
        rcases origin x s found with moved | prior
        · obtain ⟨field, mem, rfl⟩ := List.mem_map.mp moved
          exact (gates.2.2.2.1 field mem localName).elim
        · exact (prior.1 localName).elim
    · intro x localName stays s bound
      have leaf := (covers.2.2 x localName).resolve_left (by simp [bound])
      obtain ⟨_, found, gone⟩ := freed x leaf stays
      rw [bound] at found
      cases found
      exact gone
  · contradiction


-- 若返回的子资源依赖一个本地祖先，该祖先也必须交接。
theorem exports_ancestor {mid : State} {before k : Heap} {fields : Fields}
    {x y z : Name} {s parent : Slot}
    (done : Delivered mid before outer fields out k) (field : (x,y) ∈ fields)
    (child : mid.env x = some s) (needs : Needs mid.history.links s parent)
    (owner : mid.env z = some parent) (localName : z ∈ outer) :
    z ∈ fields.map Prod.fst := by
  obtain ⟨_, bound, _, _, _, keep⟩ := done.2.1 x y field
  rw [child] at bound
  cases bound
  apply Classical.byContradiction
  intro stays
  have gone := (done.2.2 z localName stays parent owner).1
  have alive := (keep parent needs).1
  simp [project, gone] at alive

def state (p : Retry.Plan) : Tag → State
  | .ok => p.continued
  | .err => p.returned

def result (tag : Tag) (k : Heap) : Except Heap Heap :=
  match tag with
  | .ok => .ok k
  | .err => .error k

-- 入口对应原调用者。重试可以推进世代，但不能改写调用者的已有数据。
def Entry (st : State) (h : Heap) (b : Block) (tag : Tag) (entry : State) (start : Heap) : Prop :=
  match tag with
  | .err => entry = st ∧ start.data = h.data
  | .ok => Adopt.prepare st b.calls = some entry ∧
    (∀ i ∈ items b.calls, entry.env i.dst = some i.slot ∧ start.data i.slot = some i.initial) ∧
    (∀ s ∉ (items b.calls).map Construct.Item.slot, start.data s = h.data s)

def Outcome (st : State) (h : Heap) (b : Block) (p : Retry.Plan) (tag : Tag)
    (run : Option (Except Heap Heap)) : Prop :=
  let arm := b.arms.get tag
  OK (state p tag) ∧ ∃ entry start mid before k,
    Entry st h b tag entry start ∧ project start = entry.table ∧
    scan entry arm.body = some mid ∧
    evalWith Heap.step entry.env start (arm.body.map Event.instr) = some (mid.env, before) ∧
    run = some (result tag k) ∧ project k = (state p tag).table ∧ NoFuture k ∧
    Delivered mid before (arm.locals (b.owners tag)) arm.fields (state p tag) k

theorem error_exit (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p)
    (lt : n < (items b.calls).length) :
    Outcome st h b p .err (Retry.drive b.calls p h n []) := by
  obtain ⟨_, work, _, right⟩ := prepared pass
  obtain ⟨back, _, ran, same, safe, data, _⟩ := Retry.caught ok wf proj refs work lt
  obtain ⟨valid, mid, before, k, scanned, body, exit, final, noFuture, done⟩ :=
    emit_sound ok safe same right
  refine ⟨valid, st, back, mid, before, k, ⟨rfl, data⟩, same, scanned, body, ?_,
    final, noFuture, done⟩
  rw [Retry.skips_after lt, ran]
  simp [exit, result]

theorem ok_path {ready : State} (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (work : Adopt.prepare st b.calls = some ready)
    (left : emit ready (b.owners .ok) b.arms.ok = some (p.continued, p.tail))
    (le : (items b.calls).length ≤ n) (more : List Nat) :
    Outcome st h b p .ok (Retry.drive b.calls p h n more) := by
  obtain ⟨valid, _, names, start, built, same, safe⟩ :=
    commit_sound ok wf proj (Adopt.prepared work).1
  obtain ⟨vals, kept, _⟩ := Construct.created (Unwind.fresh built).1 built
  obtain ⟨last, mid, before, k, scanned, body, exit, final, noFuture, done⟩ :=
    emit_sound valid safe same left
  refine ⟨last, ready, start, mid, before, k, ⟨work, fun i mem => ⟨names i mem, vals i mem⟩,
    kept⟩, same, scanned, body, ?_, final, noFuture, done⟩
  rw [Retry.drive, ite_eq_right (Nat.not_lt.mpr le), built]
  simp [exit, result]

theorem ok_exit (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st b = some p) (le : (items b.calls).length ≤ n) (more : List Nat) :
    Outcome st h b p .ok (Retry.drive b.calls p h n more) := by
  obtain ⟨_, work, left, _⟩ := prepared pass
  exact ok_path ok wf proj work left le more

-- 只有最终返回时才执行相应分支；中途的 Err 不构造错误载荷。
theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p) (n : Nat) (more : List Nat) :
    Outcome st h b p (if ∃ i ∈ n :: more, (items b.calls).length ≤ i then .ok else .err)
      (Retry.drive b.calls p h n more) := by
  induction more generalizing h n with
  | nil =>
    by_cases lt : n < (items b.calls).length
    · simpa [Nat.not_le.mpr lt] using error_exit ok wf proj refs pass lt
    · have le := Nat.le_of_not_lt lt
      simpa [le] using ok_exit ok wf proj pass le []
  | cons next rest ih =>
    by_cases lt : n < (items b.calls).length
    · obtain ⟨_, work, _⟩ := prepared pass
      obtain ⟨k, _, ran, same, safe, data, _⟩ := Retry.caught ok wf proj refs work lt
      rw [Retry.drive, ite_eq_left lt, ran]
      simpa [Outcome, Entry, data, Nat.not_le.mpr lt] using ih safe same next
    · have le := Nat.le_of_not_lt lt
      simpa [le] using ok_exit ok wf proj pass le (next :: rest)

end SHITalgebra.Owner.ResultExit
