import SHITalgebra.Derived.Base.Untagged

/-! 在已有长期块的同一 Arena 中划出一次词法作用域。
只允许本轮新建的块退出。恢复的是游标和检查状态，堆中的写入继续可见。 -/
namespace SHITalgebra.Arena.Scope
open Loop

def allowed : Event → Bool
  | .reset | .use _ .free => false
  | _ => true

-- 按本轮创建的逆序结束临时块，随后才能恢复入口游标。
def wrap (body : List Event) : List Event :=
  body ++ body.reverse.filterMap fun
    | .alloc s _ _ _ => some (.use (.slot s) .free)
    | _ => none

def protects (entry : Table) : Op → Bool
  | .use (.slot s) .free => !entry.live s
  | .use (.ref _) .free => false
  | _ => true

def targets : Op → Option Alias
  | .use _ (.bind p) => some p
  | _ => none

def rewind (entry out : State) : State := {out with cursor := entry.cursor}

-- 本轮绑定的别名只能占用空名字，且须随临时块退出。其他别名不必枚举。
def check (c : Config) (a : State) (body : List Event) : Option (List Op) := do
  if body.all allowed then
    let (b, tr) ← run c a (wrap body)
    let ops := Storage.erase tr
    if b.store.slots = a.store.slots ∧ ops.all (protects a.store.table) = true ∧
        ∀ p ∈ ops.filterMap targets, a.store.table.refs p = none ∧ b.store.table.refs p = none
    then some ops else none
  else none

variable {c : Config} {a b d : State} {body : List Event} {ops : List Op}

private theorem untouched {t u : Table} {p : Alias}
    (ok : OK c a) (ran : Fragment t ops u)
    (safe : ops.all (protects a.store.table) = true) (absent : p ∉ ops.filterMap targets)
    (old : t.refs p = a.store.table.refs p) : u.refs p = a.store.table.refs p := by
  induction ops generalizing t with
  | nil => cases ran; exact old
  | cons op rest ih =>
    obtain ⟨m, first, later⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.all_cons, Bool.and_eq_true] at safe
    obtain ⟨guarded, kept⟩ := safe
    have unbound : targets op ≠ some p ∧ p ∉ rest.filterMap targets := by
      cases h : targets op <;> simp [h, eq_comm] at absent ⊢ <;> exact absent
    apply ih later kept unbound.2
    cases op with
    | create s v =>
      cases live : t.live s <;> simp [Table.step, live] at first
      cases first; exact old
    | use src act =>
      obtain ⟨s, found, gate⟩ := Option.bind_eq_some_iff.mp first
      split at gate
      case isFalse => contradiction
      cases gate
      cases act with
      | read | write => exact old
      | bind q =>
        have ne : p ≠ q := by
          intro eq
          exact unbound.1 (by simp [targets, eq])
        simp [Table.applyAt, put, ne, old]
      | free =>
        cases src with
        | ref => contradiction
        | slot r =>
          have eq : r = s := Option.some.inj found
          subst r
          have ne : a.store.table.refs p ≠ some s := by
            intro bound
            simp [protects, ok.refs p s bound] at guarded
          simp [Table.applyAt, old, ne]

private theorem stays_live {t u : Table} {op : Op} {s : Slot}
    (guarded : protects a.store.table op = true) (prior : a.store.table.live s = true)
    (live : t.live s = true) (step : t.step op = some u) : u.live s = true := by
  cases op with
  | create r v =>
    cases present : t.live r <;> simp [Table.step, present] at step
    cases step
    by_cases eq : s = r <;> simp [put, eq, live]
  | use src act =>
    obtain ⟨r, found, gate⟩ := Option.bind_eq_some_iff.mp step
    split at gate
    case isFalse => contradiction
    cases gate
    cases act with
    | free =>
      cases src with
      | ref => contradiction
      | slot x =>
        have eq : x = r := Option.some.inj found
        subst x
        have ne : s ≠ r := by
          rintro rfl
          simp [protects, prior] at guarded
        simp [Table.applyAt, put, ne, live]
    | _ => exact live

private theorem protected_live {t u : Table} {s : Slot}
    (prior : a.store.table.live s = true) (live : t.live s = true)
    (ran : Fragment t ops u) (safe : ops.all (protects a.store.table) = true) :
    u.live s = true := by
  induction ops generalizing t with
  | nil => cases ran; exact live
  | cons op rest ih =>
    obtain ⟨_, first, later⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.all_cons, Bool.and_eq_true] at safe
    exact ih (stays_live safe.1 prior live first) later safe.2

-- 整段执行中，入口活槽不能经历释放后重建。每个前缀均保留原存储绑定。
theorem retained {tr : Trace} {out : Storage.State} (ok : OK c a)
    (ran : Storage.run a.store tr = some out)
    (safe : (Storage.erase tr).all (protects a.store.table) = true)
    (s : Slot) (prior : a.store.table.live s = true) :
    out.table.live s = true ∧ out.block s = a.store.block s := by
  have cover := ok.covers
  suffices ∀ st : Storage.State, Storage.Covers st → st.table.live s = true →
      Storage.run st tr = some out → out.table.live s = true ∧ out.block s = st.block s from
    this _ cover prior ran
  clear ran
  induction tr with
  | nil =>
    intro st _ live done
    cases done
    exact ⟨live, rfl⟩
  | cons p tr ih =>
    intro st inv live done
    obtain ⟨m, first, later⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨next, _, typed, same⟩ := Storage.step_sound inv first
    change (p.change.code ++ Storage.erase tr).all _ = true at safe
    rw [List.all_append, Bool.and_eq_true] at safe
    have alive := protected_live prior live typed safe.1
    obtain ⟨still, kept⟩ := ih safe.2 m next alive later
    exact ⟨still, kept.trans (same s live)⟩

-- 只比较实际出现的别名目标。未被绑定的名字若原本有效，受保护的槽不会失效。
theorem checked (ok : OK c a) (pass : check c a body = some ops) :
    ∃ out tr, run c a (wrap body) = some (out, tr) ∧ Storage.erase tr = ops ∧
      ops.all (protects a.store.table) = true ∧ key (rewind a out) = key a := by
  unfold check at pass
  split at pass
  case isFalse => contradiction
  obtain ⟨⟨out, tr⟩, ran, gate⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at gate
  split at gate
  case isFalse => contradiction
  rename_i tests
  cases gate
  obtain ⟨slots, safe, names⟩ := tests
  obtain ⟨ready, stored⟩ := run_sound ok ran
  have typed := (Storage.run_sound ok.covers ok.valid stored).2.2
  have live : out.store.table.live = a.store.table.live := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [← ready.covers s, slots, ok.covers s]
  have refs : out.store.table.refs = a.store.table.refs := by
    funext p
    by_cases seen : p ∈ (Storage.erase tr).filterMap targets
    · exact (names p seen).2.trans (names p seen).1.symm
    · exact untouched ok typed safe seen rfl
  have table : out.store.table = a.store.table :=
    (Table.mk.injEq ..).mpr ⟨live, refs⟩
  exact ⟨out, tr, ran, rfl, safe, by simp [key, rewind, slots, table]⟩

-- 只有活块的末端仍在原游标以内时，才可安全地把游标退回原位。
private theorem rewind_ok {tr : Trace} (ok : OK c a)
    (ran : run c a (wrap body) = some (b, tr))
    (safe : (Storage.erase tr).all (protects a.store.table) = true)
    (back : key (rewind a b) = key a) :
    OK c (rewind a b) ∧
      ∀ s, a.store.table.live s = true → b.store.block s = a.store.block s := by
  obtain ⟨ready, stored⟩ := run_sound ok ran
  have blocks := fun s prior => (retained ok stored safe s prior).2
  refine ⟨⟨ok.capacity, ready.backing, ready.covers, ready.once, ready.refs, ?_,
    ready.separate⟩, blocks⟩
  intro s alive
  have same : b.store.table = a.store.table := (Prod.mk.inj (Prod.mk.inj back).2).2
  have prior : a.store.table.live s = true := by rw [← same]; exact alive
  refine ⟨(ready.inside s alive).1, ?_, (ready.inside s alive).2.2⟩
  simp only [rewind, blocks s prior]
  exact (ok.inside s prior).2.1

-- 从当前状态接着运行，既不复原入口载荷，也不回滚槽的释放历史。
def cycles (c : Config) (a : State) (body : List Event) : Nat → Option (State × List Op)
  | 0 => some (a, [])
  | n + 1 => do
    let (out, tr) ← run c a (wrap body)
    let (last, code) ← cycles c (rewind a out) body n
    return (last, Storage.erase tr ++ code)

theorem repeat_sound (ok : OK c a) (pass : check c a body = some ops)
    (ready : OK c d) (entry : key d = key a) (n : Nat) :
    ∃ last, cycles c d body n = some (last, rounds ops n) ∧
      OK c last ∧ key last = key a ∧
      ∀ s, d.store.table.live s = true → last.store.block s = d.store.block s := by
  obtain ⟨_, _, ran, code, safe, back⟩ := checked ok pass
  induction n generalizing d with
  | zero => exact ⟨d, rfl, ready, entry, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, tr, step, shape, same⟩ := replay ok ready entry.symm ran
    have table : d.store.table = a.store.table := (Prod.mk.inj (Prod.mk.inj entry).2).2
    have restored : key (rewind d mid) = key d := by
      exact (Prod.mk.injEq ..).mpr ⟨rfl, (Prod.mk.inj shape).2.trans
        ((Prod.mk.inj back).2.trans (Prod.mk.inj entry).2.symm)⟩
    obtain ⟨next, kept⟩ := rewind_ok ready step (by rw [table, same, code]; exact safe) restored
    obtain ⟨last, rest, valid, final, blocks⟩ := ih next (restored.trans entry)
    refine ⟨last, ?_, valid, final, ?_⟩
    · simp [cycles, step, rest, same, code, rounds, List.replicate_succ]
    · intro s live
      have original := (Prod.mk.inj (Prod.mk.inj restored).2).2
      exact (blocks s (by rw [original]; exact live)).trans (kept s live)

private theorem epoch_kept {h k : Heap} {s : Slot}
    (ran : execute Heap.step h ops = some k)
    (safe : ops.all (protects a.store.table) = true) (live : a.store.table.live s = true) :
    k.epoch s = h.epoch s := by
  induction ops generalizing h with
  | nil => cases ran; rfl
  | cons op rest ih =>
    obtain ⟨m, first, later⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.all_cons, Bool.and_eq_true] at safe
    rw [ih later safe.2]
    cases op with
    | create x v =>
      simp only [Heap.step] at first
      split at first
      · contradiction
      · cases first; rfl
    | use src act =>
      obtain ⟨x, found, tail⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      cases act with
      | free =>
        have guarded := safe.1
        cases src with
        | ref => contradiction
        | slot r =>
          have same : r = x := Option.some.inj found
          subst r
          have ne : s ≠ x := by rintro rfl; simp [protects, live] at guarded
          simp [Heap.applyAt, put, ne]
      | _ => rfl

theorem fragment (ok : OK c a) (pass : check c a body = some ops) :
    Fragment a.store.table ops a.store.table ∧ ops.all (protects a.store.table) = true := by
  obtain ⟨out, _, ran, code, safe, back⟩ := checked ok pass
  have typed := (Storage.run_sound ok.covers ok.valid (run_sound ok ran).2).2.2
  have tab : out.store.table = a.store.table := (Prod.mk.inj (Prod.mk.inj back).2).2
  rw [code, tab] at typed
  exact ⟨typed, safe⟩

-- 任意前缀都不释放长期槽，且无世代执行结果与参考堆投影一致。
theorem prefix_sound {h : Heap} {part : List Op}
    (ok : OK c a) (pass : check c a body = some ops)
    (wf : NoFuture h) (proj : project h = a.store.table)
    (n : Nat) (pre : part <+: rounds ops n) :
    ∃ k, execute Heap.step h part = some k ∧ NoFuture k ∧
      part.foldl Untagged.step (Untagged.strip h) = Untagged.strip k ∧
      ∀ s, a.store.table.live s = true → k.epoch s = h.epoch s ∧ (k.data s).isSome = true := by
  obtain ⟨typed, safe⟩ := fragment ok pass
  have all : Fragment a.store.table (rounds ops n) a.store.table := repeat_fragment typed n
  have guard : (rounds ops n).all (protects a.store.table) = true := by
    clear pre all
    induction n with
    | zero => rfl
    | succ i ih => simp [rounds, List.replicate_succ, safe] at ih ⊢
  obtain ⟨suffix, split⟩ := pre
  rw [← split, fragment_append_iff] at all
  rw [← split, List.all_append, Bool.and_eq_true] at guard
  obtain ⟨t, first, _⟩ := all
  have prior := first
  rw [← proj] at first
  obtain ⟨k, done, same, valid⟩ := fragment_sound wf first
  refine ⟨k, done, valid, Untagged.run_eq done, fun s live => ⟨epoch_kept done guard.1 live, ?_⟩⟩
  change (project k).live s = true
  rw [same]
  exact protected_live live live prior guard.1

theorem loop_sound {h : Heap}
    (ok : OK c a) (pass : check c a body = some ops)
    (wf : NoFuture h) (proj : project h = a.store.table) (n : Nat) :
    ∃ k, execute Heap.step h (rounds ops n) = some k ∧ project k = a.store.table ∧
      NoFuture k ∧ Untagged.iterate ops (Untagged.strip h) n = Untagged.strip k := by
  have typed := (fragment ok pass).1
  rw [← proj] at typed
  obtain ⟨k, done, same, valid⟩ := fragment_sound wf (repeat_fragment typed n)
  exact ⟨k, done, same.trans proj, valid, (Untagged.iterate_eq ..).trans (Untagged.run_eq done)⟩

end SHITalgebra.Arena.Scope
