import SHITalgebra.Core.Storage.Pinned

/-! 父分配器操作上的词法保护。活动槽用列表传入，同一槽可以重复借出。
退出只恢复外层的列表，存储状态沿执行方向传递。 -/
namespace SHITalgebra.Storage.Protection

inductive Code where
  | skip
  | act (p : Proposal)
  | seq (first rest : Code)
  | scope (s : Slot) (body : Code)

def batch (ps : List Proposal) : Code :=
  ps.foldr (fun p tail => .seq (.act p) tail) .skip

def erase : Code → List Proposal
  | .skip => []
  | .act p => [p]
  | .seq a b => erase a ++ erase b
  | .scope _ body => erase body

theorem erase_batch (ps : List Proposal) : erase (batch ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p) ih

def check (active : List Slot) (st : State) : Code → Option State
  | .skip => if active.all st.table.live then some st else none
  | .act p => do
    guard (active.all st.table.live && Pinned.allowed st p)
    let next ← step st p
    if active.all next.table.live then some next else none
  | .seq a b => (check active st a).bind fun mid => check active mid b
  | .scope s body => check (s :: active) st body

variable {active : List Slot} {st out : State} {code : Code} {s : Slot}

theorem act_iff {p : Proposal} :
    check active st (.act p) = some out ↔ Pinned.allowed st p = true ∧
      step st p = some out ∧ ∀ x ∈ active, st.table.live x = true ∧ out.table.live x = true := by
  simp only [forall_and, ← List.all_eq_true]
  cases a : active.all st.table.live <;> cases b : Pinned.allowed st p <;>
    simp [check, a, b, guard, Option.bind_eq_some_iff]

theorem storage_append (a b : List Proposal) (st : State) :
    run st (a ++ b) = (run st a).bind (fun mid => run mid b) := by
  induction a generalizing st with
  | nil => rfl
  | cons p ps ih => simp [run, ih, Option.bind_assoc]

theorem replay (pass : check active st code = some out) : run st (erase code) = some out := by
  induction code generalizing active st out with
  | skip => simp [check] at pass; exact congrArg some pass.2
  | act p => simp [erase, run, (act_iff.mp pass).2.1]
  | scope _ _ ih => exact ih (active := _ :: active) pass
  | seq a b ia ib =>
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp pass
    rw [erase, storage_append, ia first]
    exact ib later

private theorem pinned_append (a b : List Proposal) :
    Pinned.run s st (a ++ b) = some out ↔
      ∃ mid, Pinned.run s st a = some mid ∧ Pinned.run s mid b = some out := by
  induction a generalizing st with
  | nil =>
    simp only [List.nil_append, Pinned.run]
    constructor
    · intro ran
      exact ⟨st, by simp [(Pinned.replay ran).2.1], ran⟩
    · rintro ⟨mid, before, ran⟩
      split at before <;> cases before
      exact ran
  | cons p ps ih =>
    simp only [List.cons_append, Pinned.cons_iff, ih]
    grind

-- 与逐槽分别检查等价。空集合仍检查程序内部新增的借用及父操作本身。
theorem check_iff :
    check active st code = some out ↔ check [] st code = some out ∧
      ∀ x ∈ active, Pinned.run x st (erase code) = some out := by
  induction code generalizing active st out with
  | skip =>
    simp [check, erase, Pinned.run, List.all_eq_true]
    grind
  | act p =>
    simp only [act_iff, erase, Pinned.cons_iff, List.not_mem_nil, false_implies,
      implies_true, and_true]
    constructor
    · rintro ⟨allowed, ran, kept⟩
      exact ⟨⟨allowed, ran⟩, fun x hx => ⟨(kept x hx).1, allowed, out, ran,
        by simp [Pinned.run, (kept x hx).2]⟩⟩
    · rintro ⟨⟨allowed, ran⟩, each⟩
      refine ⟨allowed, ran, ?_⟩
      intro x hx
      obtain ⟨live, _, mid, stepEq, last⟩ := each x hx
      rw [ran] at stepEq
      cases stepEq
      exact ⟨live, (Pinned.replay last).2.2⟩
  | scope x body ih =>
    rw [check, check, ih (active := x :: active), ih (active := [x]), erase]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
    simp only [and_true, and_assoc]
  | seq a b ia ib =>
    simp only [check, Option.bind_eq_some_iff, erase]
    constructor
    · rintro ⟨mid, first, later⟩
      obtain ⟨left, l⟩ := ia.mp first
      obtain ⟨right, r⟩ := ib.mp later
      exact ⟨⟨mid, left, right⟩, fun x hx =>
        (pinned_append _ _).mpr ⟨mid, l x hx, r x hx⟩⟩
    · rintro ⟨⟨mid, first, later⟩, each⟩
      have split (x : Slot) (hx : x ∈ active) :
          Pinned.run x st (erase a) = some mid ∧ Pinned.run x mid (erase b) = some out := by
        obtain ⟨other, l, r⟩ := (pinned_append _ _).mp (each x hx)
        have eq := (Pinned.replay l).1
        rw [replay first] at eq
        cases eq
        exact ⟨l, r⟩
      exact ⟨mid, ia.mpr ⟨first, fun x hx => (split x hx).1⟩,
        ib.mpr ⟨later, fun x hx => (split x hx).2⟩⟩

theorem scope_iff :
    check active st (.scope s code) = some out ↔
      check active st code = some out ∧ Pinned.run s st (erase code) = some out := by
  rw [check, check_iff, check_iff (active := active), List.forall_mem_cons]
  exact ⟨fun ⟨base, one, many⟩ => ⟨⟨base, many⟩, one⟩,
    fun ⟨⟨base, many⟩, one⟩ => ⟨base, one, many⟩⟩

theorem same_set {other : List Slot} (same : ∀ x, x ∈ active ↔ x ∈ other) :
    check active st code = some out ↔ check other st code = some out := by
  rw [check_iff, check_iff (active := other)]
  simp only [same]

-- 给定本来合法的 F，是否还可以执行只取决于它实际指向的槽是否仍受保护。
theorem free_iff {src : Place} {after : Memory}
    (cover : Covers st) (alive : ∀ x ∈ active, st.table.live x = true)
    (found : st.table.lookup src = some s)
    (legal : step st ⟨.use src .free, after⟩ = some out) :
    check active st (.act ⟨.use src .free, after⟩) = some out ↔ s ∉ active := by
  have ran := (step_sound cover legal).2.2.1
  cases h : st.table.live s <;>
    simp [Fragment, Change.code, execute, Table.step, found, h] at ran
  rw [act_iff]
  constructor
  · rintro ⟨_, _, kept⟩ mem
    have live := (kept s mem).2
    simp [← ran, Table.applyAt, put] at live
  · intro absent
    refine ⟨rfl, legal, fun x hx => ⟨alive x hx, ?_⟩⟩
    have ne : x ≠ s := by rintro rfl; exact absent hx
    simp [← ran, Table.applyAt, put, ne, alive x hx]

-- 同一前缀只有一个中间状态。所有在入口被借出的槽在这个状态中同时有效。
theorem all_prefix {part : List Proposal} (cover : Covers st) (valid : Valid st)
    (pass : check active st code = some out) (pre : part <+: erase code) :
    ∃ mid, run st part = some mid ∧ Valid mid ∧
      ∀ x ∈ active, mid.table.live x = true ∧ mid.block x = st.block x ∧
        (st.block x).valid mid.memory := by
  have ran := replay pass
  obtain ⟨rest, eq⟩ := pre
  rw [← eq] at ran
  obtain ⟨mid, before, safe, _⟩ := prefix_sound (trace := part) cover valid ran
  refine ⟨mid, before, safe, ?_⟩
  intro x hx
  obtain ⟨other, same, kept⟩ := Pinned.pinned_prefix cover valid
    ((check_iff.mp pass).2 x hx) (part := part) ⟨rest, eq⟩
  rw [before] at same
  cases same
  exact kept

-- 对任一受保护槽，可在任意父操作前缀后复用原先检查好的视图地址。
theorem access_backed {part : List Proposal} {body : Owner.SharedView.Code}
    {events : List Owner.Split.Event} {r : Owner.Name} {ev : Owner.Split.Event}
    (cover : Covers st) (valid : Valid st) (pass : check active st code = some out)
    (pre : part <+: erase code) (held : s ∈ active)
    (compiled : Owner.SharedView.compile (Owner.SharedView.start r (st.block s)) body = some events)
    (member : ev ∈ events) :
    ∃ mid, run st part = some mid ∧ Owner.Split.Contains (st.block s) ev.addr ∧
      mid.memory ev.addr = some (st.block s).backing := by
  obtain ⟨mid, before, _, kept⟩ := all_prefix cover valid pass pre
  exact ⟨mid, before, Owner.SharedView.backed (kept s held).2.2 compiled ev member⟩

end SHITalgebra.Storage.Protection
