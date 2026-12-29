import SHITalgebra.Core.Storage.Protection

/-! 独立所有者的分配器边界。检查入口时允许来自同一底层实例的相邻块，
但不同活槽不能同时拥有同一个字节。每个根内部继续使用原来的视图检查。 -/
namespace SHITalgebra.Storage.Independent
open Partition

def separated (st : State) : Bool :=
  st.slots.all fun x => st.slots.all fun y => x == y || apart (st.block x) (st.block y)

variable {st out : State} {active : List Slot} {code : Protection.Code}

theorem separated_iff (cover : Covers st) : separated st = true ↔ Separate st := by
  unfold Covers at cover
  simp only [separated, List.all_eq_true, cover, Bool.or_eq_true, beq_iff_eq, apart_iff]
  constructor
  · intro ok x y ne liveX liveY
    exact (ok x liveX y liveY).resolve_left ne
  · intro sep x liveX y liveY
    by_cases eq : x = y
    · exact .inl eq
    · exact .inr (sep x y eq liveX liveY)

theorem arena_separated {cfg : Arena.Config} {a : Arena.State} (ok : Arena.OK cfg a) :
    separated a.store = true := by
  apply (separated_iff ok.covers).mpr
  intro x y ne hx hy
  apply (apart_iff _ _).mp
  have disjoint := ok.separate x y ne hx hy
  unfold Arena.Separate at disjoint
  simp [apart]
  omega

theorem step_separate {p : Proposal} (cover : Covers st) (sep : Separate st)
    (allowed : Pinned.allowed st p = true) (pass : step st p = some out) : Separate out := by
  obtain ⟨_, _, ran, _⟩ := step_sound cover pass
  generalize ht : out.table = t at ran
  obtain ⟨rfl, _⟩ := (step_iff cover ran).mp pass
  obtain ⟨change, m⟩ := p
  unfold Fragment at ran
  cases change with
  | internal => cases ran; exact sep
  | create s n r =>
    have unused := (available_iff (r := r) cover).mp (Bool.and_eq_true_iff.mp allowed).2
    cases fresh : st.table.live s <;> simp [Change.code, execute, Table.step, fresh] at ran
    subst t
    exact create_separate sep unused s n m
  | use src act =>
    cases act <;> try contradiction
    cases found : st.table.lookup src with
    | none => simp [Change.code, execute, Table.step, found] at ran
    | some s =>
      cases live : st.table.live s <;>
        simp [Change.code, execute, Table.step, found, live] at ran
      subst t
      have prior (x : Slot) (h : (st.table.applyAt s .free).live x = true) :
          st.table.live x = true := by
        by_cases eq : x = s <;> simp [Table.applyAt, put, eq] at h ⊢
        exact h
      exact fun x y ne hx hy => sep x y ne (prior x hx) (prior y hy)

-- 允许借用结束后复用旧地址。分离只在同一个执行前缀的活槽之间成立。
theorem separate_prefix {part : List Proposal} (cover : Covers st) (valid : Valid st) (sep : Separate st)
    (pass : Protection.check active st code = some out) (pre : part <+: Protection.erase code) :
    ∃ mid, run st part = some mid ∧ Separate mid := by
  induction code generalizing active st out part with
  | skip =>
    have nil : part = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero pre.length_le)
    exact ⟨st, by rw [nil]; rfl, sep⟩
  | act p =>
    obtain ⟨allowed, first, _⟩ := Protection.act_iff.mp pass
    obtain ⟨tail, eq⟩ := pre
    cases part with
    | nil => exact ⟨st, rfl, sep⟩
    | cons q qs =>
      simp [Protection.erase] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨out, by simp [run, first], step_separate cover sep allowed first⟩
  | scope x _ ih => exact ih (active := x :: active) cover valid sep pass pre
  | seq a b ia ib =>
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨rest, eq⟩ := pre
    rw [Protection.erase] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨tail, h, _⟩ | ⟨front, h, r⟩
    · exact ia cover valid sep first ⟨tail, h.symm⟩
    · obtain ⟨m, ran, kept⟩ := ia cover valid sep first (List.prefix_refl _)
      rw [Protection.replay first] at ran
      cases ran
      obtain ⟨inventory, safe, _⟩ := run_sound cover valid (Protection.replay first)
      obtain ⟨last, done, after⟩ := ib inventory safe kept later (part := front) ⟨rest, r.symm⟩
      exact ⟨last, by rw [h, Protection.storage_append, Protection.replay first]; exact done, after⟩

-- 一个独立根只启动一份视图环境。同槽的共享或拆分必须在该环境内表达。
structure Request where
  name : Owner.Name
  body : Owner.SharedView.Code

structure Group where
  slot : Slot
  events : List Owner.Split.Event
  deriving Repr

def compile (st : State) (env : Owner.Env) (req : Request) : Option Group := do
  let s ← env req.name
  let events ← Owner.SharedView.compile (Owner.SharedView.start req.name (st.block s)) req.body
  return ⟨s, events⟩

def check (st : State) (env : Owner.Env) (requests : List Request) (code : Protection.Code) :
    Option (List Group × State) := do
  guard (checkAll st && separated st)
  let groups ← requests.mapM (compile st env)
  let slots := groups.map Group.slot
  guard slots.Nodup
  let last ← Protection.check slots st code
  return (groups, last)

variable {env : Owner.Env} {requests : List Request} {groups : List Group}

private theorem compiled {g : Group} (built : requests.mapM (compile st env) = some groups)
    (mem : g ∈ groups) :
    ∃ req ∈ requests, env req.name = some g.slot ∧
      Owner.SharedView.compile (Owner.SharedView.start req.name (st.block g.slot)) req.body =
        some g.events := by
  induction requests generalizing groups with
  | nil => simp at built; subst groups; contradiction
  | cons req rest ih =>
    rw [List.mapM_cons] at built
    obtain ⟨head, first, tail⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨gs, later, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rcases List.mem_cons.mp mem with rfl | h
    · obtain ⟨s, bound, body⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨es, pass, eq⟩ := Option.bind_eq_some_iff.mp body
      cases eq
      exact ⟨req, by simp, bound, pass⟩
    · obtain ⟨r, hr, ok⟩ := ih later h
      exact ⟨r, List.mem_cons_of_mem _ hr, ok⟩

theorem checked (cover : Covers st) (pass : check st env requests code = some (groups, out)) :
    Valid st ∧ Separate st ∧ requests.mapM (compile st env) = some groups ∧
    (groups.map Group.slot).Nodup ∧ Protection.check (groups.map Group.slot) st code = some out := by
  by_cases entry : (checkAll st && separated st) = true
  · obtain ⟨valid, sep⟩ := Bool.and_eq_true_iff.mp entry
    refine ⟨(checkAll_iff cover).mp valid, (separated_iff cover).mp sep, ?_⟩
    simp only [check, entry, guard, ↓reduceIte, pure_bind] at pass
    obtain ⟨gs, built, later⟩ := Option.bind_eq_some_iff.mp pass
    by_cases unique : (gs.map Group.slot).Nodup
    · simp only [unique, ↓reduceIte, pure_bind] at later
      obtain ⟨last, ready, eq⟩ := Option.bind_eq_some_iff.mp later
      cases eq
      exact ⟨built, unique, ready⟩
    · simp [unique, failure] at later
  · simp [check, entry, guard, failure] at pass

def Confined (mid : State) (g : Group) : Prop :=
  mid.table.live g.slot = true ∧ ∀ e ∈ g.events,
    Owner.Split.Contains (mid.block g.slot) e.addr ∧
      mid.memory e.addr = some (mid.block g.slot).backing

def Apart (g h : Group) : Prop :=
  ∀ e ∈ g.events, ∀ f ∈ h.events, e.addr ≠ f.addr

-- 入口契约可传给下一段，存储分离无需作为每次读写的假设单独提供。
theorem exit_ready (cover : Covers st) (pass : check st env requests code = some (groups, out)) :
    Covers out ∧ Valid out ∧ Separate out := by
  obtain ⟨valid, sep, _, _, ready⟩ := checked cover pass
  have ran := Protection.replay ready
  obtain ⟨inv, safe, _⟩ := run_sound cover valid ran
  obtain ⟨mid, same, disjoint⟩ := separate_prefix cover valid sep ready (List.prefix_refl _)
  rw [ran] at same
  cases same
  exact ⟨inv, safe, disjoint⟩

-- 同一前缀下，所有组的读写仍有存储支撑，且不同组不可能访问同一个字节。
-- 结论不要求同组内的事件地址互异，因而允许共享读取和顺序改写。
theorem distinct_accesses {part : List Proposal} (cover : Covers st)
    (pass : check st env requests code = some (groups, out)) (pre : part <+: Protection.erase code) :
    ∃ mid, run st part = some mid ∧ Separate mid ∧
      (∀ g ∈ groups, Confined mid g) ∧ groups.Pairwise Apart := by
  obtain ⟨valid, sep, built, unique, ready⟩ := checked cover pass
  obtain ⟨mid, ran, disjoint⟩ := separate_prefix cover valid sep ready pre
  obtain ⟨other, same, _, kept⟩ := Protection.all_prefix cover valid ready pre
  rw [ran] at same
  cases same
  have confined (g : Group) (mem : g ∈ groups) : Confined mid g := by
    obtain ⟨r, _, _, body⟩ := compiled built mem
    obtain ⟨live, block, backed⟩ := kept g.slot (List.mem_map_of_mem mem)
    refine ⟨live, fun e he => ?_⟩
    rw [block]
    exact Owner.SharedView.backed backed body e he
  refine ⟨mid, ran, disjoint, confined, ?_⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at unique
  apply unique.imp_of_mem
  intro g h hg hh ne e he f hf eq
  obtain ⟨lg, cg⟩ := confined g hg
  obtain ⟨lh, ch⟩ := confined h hh
  have left := (cg e he).1
  have right := (ch f hf).1
  unfold Owner.Split.Contains at left right
  apply disjoint g.slot h.slot ne lg lh (e.addr - (mid.block g.slot).base) (by omega)
  omega

end SHITalgebra.Storage.Independent
