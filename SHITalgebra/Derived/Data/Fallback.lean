import SHITalgebra.Derived.Data.ResultExit

/-! 主操作用尽重试后，错误详情也可能构造失败。最终出口只清理，
返回无载荷的 OutOfMemory。 -/
namespace SHITalgebra.Owner.Fallback
open Creation Bundle Adopt

inductive Tag where
  | ok
  | detail
  | outOfMemory
  deriving DecidableEq, Repr

structure Block where
  calls : Calls
  locals : List Name
  success : ResultExit.Branch
  details : Calls
  fields : Fields

def Block.main (b : Block) : ResultExit.Block :=
  ⟨b.calls, b.locals, ⟨b.success, {}⟩⟩

-- 详情的所有可失败申请都进入 details。最终兜底没有构造体、返回字段或重试。
def Block.report (b : Block) : ResultExit.Block :=
  ⟨b.details, b.locals, ⟨{fields := b.fields}, {}⟩⟩

structure Plan where
  main : Retry.Plan
  report : Retry.Plan

def prepare (st : State) (b : Block) : Option Plan := do
  let ready ← Adopt.prepare st b.calls
  let (out, tail) ← ResultExit.emit ready (b.main.owners .ok) b.success
  let report ← ResultExit.prepare st b.report
  -- 主操作最终失败先回到入口，保留构造错误详情可能需要的分配器。
  return ⟨⟨out, st, tail, []⟩, report⟩

def Plan.state (p : Plan) : Tag → State
  | .ok => p.main.continued
  | .detail => p.report.continued
  | .outOfMemory => p.report.returned

def run (b : Block) (p : Plan) (h : Heap) (n : Nat) (more : List Nat) (d : Nat) :
    Option (Tag × Heap) := do
  match ← Retry.drive b.calls p.main h n more with
  | .ok k => return (.ok, k)
  | .error back =>
    match ← Retry.drive b.details p.report back d [] with
    | .ok k => return (.detail, k)
    | .error k => return (.outOfMemory, k)

variable {b : Block} {p : Plan} {st : State} {h : Heap} {n d : Nat}

theorem prepared (pass : prepare st b = some p) :
    (∃ ready, Adopt.prepare st b.calls = some ready ∧
      ResultExit.emit ready (b.main.owners .ok) b.success = some (p.main.continued, p.main.tail)) ∧
    p.main.cleanup = [] ∧ ResultExit.prepare st b.report = some p.report := by
  obtain ⟨ready, work, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, built, later⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, checked, eq⟩ := Option.bind_eq_some_iff.mp later
  cases eq
  exact ⟨⟨ready, work, built⟩, rfl, checked⟩

private theorem cleanup_checked (pass : prepare st b = some p) :
    finish st b.locals [] = some (p.report.returned, p.report.cleanup) := by
  obtain ⟨_, _, _, exit⟩ := ResultExit.prepared (prepared pass).2.2
  change ResultExit.emit st b.locals {} = some (p.report.returned, p.report.cleanup) at exit
  simp [ResultExit.emit, ResultExit.Branch.locals, scan, lower, bindings] at exit
  obtain ⟨⟨_, _⟩, closed, pair⟩ := Option.bind_eq_some_iff.mp exit
  obtain ⟨_, _, done⟩ := Aggregate.checked closed
  exact done.trans pair

-- 这个结论约束实际生成的指令，不能用一次新分配来报告分配失败。
theorem cleanup_only (ok : OK st) (pass : prepare st b = some p) :
    ∃ slots, p.report.cleanup = frees slots := by
  obtain ⟨⟨_, ops⟩, gen, rest⟩ := Option.bind_eq_some_iff.mp (cleanup_checked pass)
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, slots, _, shape⟩ := generate_sound ok.owns gen
  exact ⟨slots, (congrArg Prod.snd (Option.some.inj eq)).symm.trans shape⟩

private theorem outside_cleanup {before k : Heap} (ok : OK st) (pass : prepare st b = some p)
    (wf : NoFuture before) (proj : project before = st.table)
    (ran : execute Heap.step before p.report.cleanup = some k)
    {x : Name} {s : Slot} (hx : x ∉ b.locals) (owned : st.env x = some s) :
    p.report.returned.env x = some s ∧ k.data s = before.data s ∧ k.epoch s = before.epoch s := by
  obtain ⟨⟨e, ops⟩, gen, rest⟩ := Option.bind_eq_some_iff.mp (cleanup_checked pass)
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  have head := (generate_sound ok.owns gen).1
  have own := ok.owns
  rw [← proj] at head own
  obtain ⟨m, after, moved, _, exec, _, exit, _⟩ := handoff_sound wf own head
  have mEq : st.env = m := Option.some.inj moved
  subst m
  have opsEq : ops = p.report.cleanup := congrArg Prod.snd (Option.some.inj eq)
  rw [opsEq, ran] at exec
  cases exec
  have namesEq : e = p.report.returned.env :=
    congrArg (fun z : State × List Op => z.1.env) (Option.some.inj eq)
  have off : x ∉ owners st.env b.locals st.history.created.reverse := by
    intro mem
    obtain ⟨_, _, found⟩ := List.mem_filterMap.mp mem
    exact hx (List.mem_of_find?_eq_some found)
  refine ⟨by rw [← namesEq, exit.names, ite_eq_right off, owned], exit.kept s ?_⟩
  rintro ⟨y, mem, atY⟩
  have same := ok.owns.unique atY owned
  subst y
  exact off mem

-- 已成功构造的详情前缀和本层剩余资源都只需 F。失败之后不再出现 C。
theorem no_more_creates (ok : OK st) (pass : prepare st b = some p) (d : Nat) :
    let xs := (items b.details).take d
    ∃ slots, Construct.code xs false ++ p.report.cleanup =
      Construct.code xs true ++ frees slots := by
  obtain ⟨slots, cleanup⟩ := cleanup_only ok pass
  refine ⟨(((items b.details).take d).map Construct.Item.slot).reverse ++ slots, ?_⟩
  simp [Construct.code, cleanup, frees, List.append_assoc]

private theorem epochs {xs : List Construct.Item} {k : Heap}
    (ran : execute Heap.step h (Construct.code xs false) = some k)
    (s : Slot) (live : (h.data s).isSome = true) : k.epoch s = h.epoch s := by
  have stack : execute Heap.step h (Unwind.trace [xs]) = some k := by
    simpa [Unwind.flattened] using ran
  have off : s ∉ [xs].flatten.map Construct.Item.slot := by
    intro mem
    simp [(Unwind.distinct_slots stack).2 s mem] at live
  rw [(Unwind.rollback_stack stack).2.2.2 s, ite_eq_right off]

-- 所有主尝试都失败后，调用者的本地资源仍可用于构造详情。
theorem pending (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p) {more : List Nat}
    (lost : ¬ ∃ i ∈ n :: more, (items b.calls).length ≤ i) :
    ∃ back, Retry.drive b.calls p.main h n more = some (.error back) ∧
      project back = st.table ∧ NoFuture back ∧ back.data = h.data ∧
      ∀ s, (h.data s).isSome = true → back.epoch s = h.epoch s := by
  obtain ⟨⟨_, work, _⟩, cleanup, _⟩ := prepared pass
  induction more generalizing n h with
  | nil =>
    have lt := Nat.lt_of_not_le (fun le => lost ⟨n, by simp, le⟩)
    obtain ⟨k, _, ran, same, safe, data, _⟩ := Retry.caught ok wf proj refs work lt
    refine ⟨k, ?_, same, safe, data, epochs ran⟩
    rw [Retry.skips_after lt, ran, cleanup]
    rfl
  | cons next rest ih =>
    have lt := Nat.lt_of_not_le (fun le => lost ⟨n, by simp, le⟩)
    obtain ⟨k, _, ran, same, safe, data, _⟩ := Retry.caught ok wf proj refs work lt
    have later : ¬ ∃ i ∈ next :: rest, (items b.calls).length ≤ i := by
      rintro ⟨i, mem, le⟩
      exact lost ⟨i, List.mem_cons_of_mem _ mem, le⟩
    obtain ⟨back, run, final, valid, kept, stable⟩ := ih safe same later
    refine ⟨back, ?_, final, valid, kept.trans data,
      fun s live => (stable s (by rwa [data])).trans (epochs ran s live)⟩
    rw [Retry.drive, ite_eq_left lt, ran]
    exact run

theorem main_success (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p) {more : List Nat}
    (won : ∃ i ∈ n :: more, (items b.calls).length ≤ i) :
    ResultExit.Outcome st h b.main p.main .ok (Retry.drive b.calls p.main h n more) := by
  obtain ⟨⟨_, work, left⟩, _, _⟩ := prepared pass
  induction more generalizing n h with
  | nil =>
    simp only [List.mem_singleton, exists_eq_left] at won
    exact ResultExit.ok_path ok wf proj work left won []
  | cons next rest ih =>
    by_cases lt : n < (items b.calls).length
    · obtain ⟨k, _, ran, same, safe, data, _⟩ := Retry.caught ok wf proj refs work lt
      have later : ∃ i ∈ next :: rest, (items b.calls).length ≤ i := by
        obtain ⟨i, mem, le⟩ := won
        rcases List.mem_cons.mp mem with rfl | tail
        · exact (Nat.not_le.mpr lt le).elim
        · exact ⟨i, tail, le⟩
      rw [Retry.drive, ite_eq_left lt, ran]
      simpa [ResultExit.Outcome, ResultExit.Entry, data] using ih safe same later
    · exact ResultExit.ok_path ok wf proj work left (Nat.le_of_not_lt lt) (next :: rest)


-- 详情申请失败时，先逆序释放已创建的部分，再退出持有分配器的作用域。
theorem out_of_memory (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p) {more : List Nat}
    (lost : ¬ ∃ i ∈ n :: more, (items b.calls).length ≤ i)
    (lt : d < (items b.details).length) :
    OK p.report.returned ∧ ∃ before k,
      run b p h n more d = some (.outOfMemory, k) ∧
      project k = p.report.returned.table ∧ NoFuture k ∧
      before.data = h.data ∧
      ResultExit.Delivered st before b.locals [] p.report.returned k ∧
      ∀ x s, x ∉ b.locals → st.env x = some s →
        p.report.returned.env x = some s ∧ k.data s = h.data s ∧ k.epoch s = h.epoch s := by
  obtain ⟨back, outer, same, valid, kept, stable⟩ := pending ok wf proj refs pass lost
  obtain ⟨_, work, _, right⟩ := ResultExit.prepared (prepared pass).2.2
  obtain ⟨before, _, rolled, aligned, safe, data, _⟩ :=
    Retry.caught ok valid same refs work lt
  obtain ⟨ready, mid, atExit, k, scanned, body, exit, final, noFuture, delivered⟩ :=
    ResultExit.emit_sound ok safe aligned right
  change some st = some mid at scanned
  cases scanned
  change some (st.env, before) = some (st.env, atExit) at body
  have equal : before = atExit := congrArg Prod.snd (Option.some.inj body)
  subst atExit
  have fallback : Retry.drive b.details p.report back d [] = some (.error k) := by
    change execute Heap.step back (Construct.code ((items b.details).take d) false) =
      some before at rolled
    rw [Retry.skips_after lt, rolled]
    simp [exit]
  refine ⟨ready, before, k, ?_, final, noFuture, data.trans kept, ?_, ?_⟩
  · simp [run, outer, fallback]
  · simpa [Block.report, ResultExit.Branch.locals, ResultExit.Block.owners, bindings] using delivered
  · intro x s hx owned
    obtain ⟨name, payload, epoch⟩ := outside_cleanup ok pass safe aligned exit hx owned
    have live := (ok.owns.cover s).mpr ⟨x, owned⟩
    rw [← proj] at live
    change (h.data s).isSome = true at live
    exact ⟨name, by rw [payload, data, kept],
      epoch.trans ((epochs rolled s (by rwa [kept])).trans (stable s live))⟩

def selected (b : Block) (n : Nat) (more : List Nat) (d : Nat) : Tag :=
  if ∃ i ∈ n :: more, (items b.calls).length ≤ i then .ok
  else if d < (items b.details).length then .outOfMemory else .detail

theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (refs : Retry.LiveRefs st.table) (pass : prepare st b = some p)
    (n : Nat) (more : List Nat) (d : Nat) :
    let tag := selected b n more d
    OK (p.state tag) ∧ ∃ k, run b p h n more d = some (tag, k) ∧
      project k = (p.state tag).table ∧ NoFuture k := by
  dsimp only [selected]
  split
  · rename_i won
    obtain ⟨good, _, _, _, _, k, _, _, _, _, outer, final, safe, _⟩ :=
      main_success ok wf proj refs pass won
    exact ⟨good, k, by simp [run, outer, ResultExit.result], final, safe⟩
  · rename_i lost
    split
    · rename_i lt
      obtain ⟨good, _, k, ran, final, safe, _⟩ := out_of_memory ok wf proj refs pass lost lt
      exact ⟨good, k, ran, final, safe⟩
    · rename_i ge
      obtain ⟨back, outer, same, valid, _⟩ := pending ok wf proj refs pass lost
      obtain ⟨good, _, _, _, _, k, _, _, _, _, inner, final, safe, _⟩ :=
        ResultExit.ok_exit ok valid same (prepared pass).2.2 (Nat.le_of_not_lt ge) []
      change Retry.drive b.details p.report back d [] = some (.ok k) at inner
      exact ⟨good, k, by simp [run, outer, inner], final, safe⟩


end SHITalgebra.Owner.Fallback
