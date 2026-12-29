import SHITalgebra.Core.Storage.ArenaPartition
import SHITalgebra.Core.Storage.ViewLifetime

/-! 借用块中父分配器可以改变存储。对每一步保留被借用的槽和原有字节归属。
父操作只管理存储，字节读写必须走已经检查的视图。 -/
namespace SHITalgebra.Storage.Pinned

def allowed (st : State) (p : Proposal) : Bool :=
  match p.change with
  | .create _ _ r => Partition.positiveRequest p && Partition.available st r
  | .internal | .use _ .free => true
  | .use _ _ => false

-- 每个后继状态都必须仍有 s，包括最后一步之后。空视图也保留这个约束。
def run (s : Slot) (st : State) : List Proposal → Option State
  | [] => if st.table.live s then some st else none
  | p :: ps => do
    guard (st.table.live s && allowed st p)
    let next ← step st p
    run s next ps

variable {st out : State} {s : Slot} {ps : List Proposal}

theorem cons_iff {p : Proposal} :
    run s st (p :: ps) = some out ↔ st.table.live s = true ∧ allowed st p = true ∧
      ∃ mid, step st p = some mid ∧ run s mid ps = some out := by
  cases h : st.table.live s <;> cases a : allowed st p <;>
    simp [run, h, a, guard, Option.bind_eq_some_iff]

theorem replay (pass : run s st ps = some out) :
    Storage.run st ps = some out ∧ st.table.live s = true ∧ out.table.live s = true := by
  induction ps generalizing st with
  | nil =>
    simp [run] at pass
    obtain ⟨live, rfl⟩ := pass
    exact ⟨rfl, live, live⟩
  | cons p rest ih =>
    obtain ⟨live, _, mid, first, later⟩ := cons_iff.mp pass
    obtain ⟨ran, _, last⟩ := ih later
    exact ⟨by rw [Storage.run, first]; exact ran, live, last⟩

-- 不要求两次访问之间的分配器状态相等。只保留被借用槽的原始块。
theorem pinned_prefix {part : List Proposal} (cover : Covers st) (valid : Valid st)
    (pass : run s st ps = some out) (pre : part <+: ps) :
    ∃ mid, Storage.run st part = some mid ∧ mid.table.live s = true ∧
      mid.block s = st.block s ∧ (st.block s).valid mid.memory := by
  obtain ⟨rest, rfl⟩ := pre
  induction part generalizing st with
  | nil =>
    have live := (replay pass).2.1
    exact ⟨st, rfl, live, rfl, valid s live⟩
  | cons p tail ih =>
    obtain ⟨live, _, next, first, later⟩ := cons_iff.mp pass
    obtain ⟨inventory, safe, _, kept⟩ := step_sound cover first
    obtain ⟨mid, ran, alive, same, backed⟩ := ih inventory safe later
    rw [← kept s live]
    exact ⟨mid, by rw [Storage.run, first]; exact ran, alive, same, backed⟩

-- 父资源直接撤销字节的精确边界。必须保留每个活槽，即使另外的槽没有借出。
theorem revoke_safe (cover : Covers st) (valid : Valid st) (live : st.table.live s = true)
    (gone : Block) :
    (run s st [⟨.internal, revoke st.memory gone⟩]).isSome = true ↔
      ∀ x, st.table.live x = true → Disjoint (st.block x) gone := by
  let next := {st with memory := revoke st.memory gone}
  have inv : Covers next := cover
  have iff : Valid next ↔ ∀ x, st.table.live x = true → Disjoint (st.block x) gone :=
    forall_congr' fun x => forall_congr' fun hx => revoke_iff (valid x hx)
  rw [← iff, ← checkAll_iff inv]
  have eq : step st ⟨.internal, revoke st.memory gone⟩ =
      if checkAll next then some next else none := rfl
  rw [Option.isSome_iff_exists]
  simp only [cons_iff, eq, live, allowed, true_and]
  have kept : next.table.live s = true := live
  cases ok : checkAll next <;> simp [run, kept]

-- 同一条轨迹的两个投影。父操作只描述存储归属的变化，不携带载荷写入。
abbrev Event := Sum Proposal Owner.Split.Event
def parents (es : List Event) := es.filterMap Sum.getLeft?
def accesses (es : List Event) := es.filterMap Sum.getRight?

def check (st : State) (env : Owner.Env) (r : Owner.Name) (body : Owner.SharedView.Code)
    (es : List Event) : Option State := do
  let s ← env r
  if Owner.SharedView.compile (Owner.SharedView.start r (st.block s)) body = some (accesses es)
  then run s st (parents es) else none

variable {env : Owner.Env} {r : Owner.Name} {body : Owner.SharedView.Code} {es : List Event}

theorem checked (bound : env r = some s) (pass : check st env r body es = some out) :
    Owner.SharedView.compile (Owner.SharedView.start r (st.block s)) body = some (accesses es) ∧
    run s st (parents es) = some out := by
  simpa [check, bound] using pass

theorem access_backed {before after : List Event} {ev : Owner.Split.Event}
    (cover : Covers st) (valid : Valid st) (bound : env r = some s)
    (pass : check st env r body (before ++ .inr ev :: after) = some out) :
    ∃ mid, Storage.run st (parents before) = some mid ∧ mid.table.live s = true ∧
      mid.block s = st.block s ∧ Owner.Split.Contains (st.block s) ev.addr ∧
      mid.memory ev.addr = some (st.block s).backing := by
  obtain ⟨compiled, safe⟩ := checked bound pass
  have pre : parents before <+: parents (before ++ .inr ev :: after) := by
    exact ⟨parents (.inr ev :: after), by simp [parents]⟩
  obtain ⟨mid, ran, live, same, backed⟩ := pinned_prefix cover valid safe pre
  refine ⟨mid, ran, live, same, Owner.SharedView.backed backed compiled ev ?_⟩
  simp [accesses, Sum.getRight?]

-- 把已检查的所有者程序中的字节投影接到同一个存储判定上。
theorem from_view {code : Owner.ViewLifetime.Code} {events : List Owner.ViewLifetime.Event}
    (bound : env r = some s) (pass : Owner.ViewLifetime.prepare st env r code = some events)
    (same : accesses es = Owner.ViewLifetime.bytes events) :
    check st env r (Owner.ViewLifetime.views code) es = run s st (parents es) := by
  obtain ⟨_, _, _, got, compiled, _⟩ := Owner.ViewLifetime.prepared pass
  rw [bound] at got
  cases got
  simp [check, bound, (Owner.ViewLifetime.projects compiled).view, same]

variable {c : Arena.Config} {a b : Arena.State}

theorem arena_reset (ok : Arena.OK c a) (s : Slot) :
    run s a.store (Arena.resetTrace c a) = none := by
  cases pass : run s a.store (Arena.resetTrace c a) with
  | none => rfl
  | some last =>
    obtain ⟨ran, _, live⟩ := replay pass
    obtain ⟨_, actual, _, _, dead, _⟩ := Arena.reset_sound ok
    rw [actual] at ran
    cases ran
    simp [dead] at live

theorem arena_alloc {x n size align : Nat} (ok : Arena.OK c a) (live : a.store.table.live s = true)
    (positive : 0 < size) (pass : Arena.alloc c a x n size align = some b) :
    run s a.store [Arena.request c a x n size align] = some b.store := by
  have first := (Arena.alloc_sound ok pass).2.1
  obtain ⟨alignOk, _, _⟩ := Arena.alloc_iff.mp (by rw [pass]; rfl)
  apply cons_iff.mpr
  refine ⟨live, ?_, b.store, first, ?_⟩
  · simp only [allowed, Arena.request, Partition.positiveRequest, decide_eq_true positive,
      Bool.true_and]
    apply (Partition.available_iff ok.covers).mpr
    intro z alive
    have stop := (ok.inside z alive).2.1
    have mono := (Arena.aligned c a alignOk).1
    unfold Disjoint
    intro i _
    dsimp
    omega
  · unfold Arena.alloc at pass
    dsimp only at pass
    split at pass <;> try contradiction
    cases pass
    simp [run, update, Arena.request, put, live]

end SHITalgebra.Storage.Pinned
