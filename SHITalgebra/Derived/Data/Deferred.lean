import SHITalgebra.Core.Data.Aggregate
import SHITalgebra.Core.Storage.Independent

/-! 新旧载荷分开存放时的作用域出口。旧值保留独立的内部所有者，
只有当前变体参与交接。这里不把原地覆盖解释为延迟释放。 -/
namespace SHITalgebra.Owner.Deferred
open Aggregate Creation

structure Version where
  tag : Nat
  payload : Value

def Version.value (v : Version) : Value := .variant v.tag v.payload

def unpack : Value → Pattern
  | .plain | .owned _ => .bind
  | .pair a b => .pair (unpack a) (unpack b)
  | .variant t v => .variant t (unpack v)

theorem unpack_visible (v : Value) : visible v (unpack v) = some (leaves v) := by
  induction v <;> simp_all [unpack, visible, leaves]

-- 这是检查器的责任清单。旧值不作为当前枚举的另一个活动变体。
def compile (st : State) (body : List Event) (old current : Version)
    (expected : Nat) (fields : Bundle.Fields) :=
  Aggregate.compile st body (.pair old.value current.value)
    (.pair .ignore (.variant expected (unpack current.payload))) fields

variable {st next : State} {body : List Event} {old current : Version}
  {expected : Nat} {fields : Bundle.Fields} {ops : List Op} {h : Heap}

theorem only_current (pass : compile st body old current expected fields = some (next, ops)) :
    current.tag = expected ∧ ∀ f ∈ fields,
      f.1 ∈ leaves current.payload ∧ f.1 ∉ leaves old.payload := by
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_, _⟩, closed, _⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨layout, ⟨seen, vis, admitted⟩, _⟩ := Aggregate.checked closed
  by_cases tag : current.tag = expected
  · simp [visible, Version.value, tag, unpack_visible] at vis
    subst seen
    have apart := (List.nodup_append.mp layout.1).2.2
    exact ⟨tag, fun f hf => ⟨admitted f hf,
      fun prior => apart f.1 prior f.1 (admitted f hf) rfl⟩⟩
  · simp [visible, Version.value, tag] at vis

-- 创建、读写和移交不产生 F，世代只可能在生成的出口代码里推进。
theorem body_epoch {env last : Env} {before : Heap}
    (ran : evalWith Heap.step env h (body.map Event.instr) = some (last, before)) :
    before.epoch = h.epoch := by
  induction body generalizing env h with
  | nil => simp [evalWith, lower, execute] at ran; exact ran.2.symm ▸ rfl
  | cons i rest ih =>
    rw [List.map_cons, ← List.singleton_append, eval_append] at ran
    obtain ⟨⟨mid, k⟩, first, later⟩ := Option.bind_eq_some_iff.mp ran
    rw [ih later]
    obtain ⟨⟨_, raw⟩, lo, exec⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_, run, eq⟩ := Option.bind_eq_some_iff.mp exec
    cases eq
    cases i with
    | root _ _ _ _ | alloc _ _ _ _ _ =>
      simp [Event.instr, lower, resolve, Option.bind_eq_some_iff] at lo
      grind [execute, Heap.step]
    | move x y =>
      cases hx : env x <;> cases hy : env y <;> simp [Event.instr, lower, resolve, hx, hy] at lo
      obtain ⟨_, rfl⟩ := lo
      cases run
      rfl
    | read x | write x _ =>
      cases hx : env x <;> simp [Event.instr, lower, resolve, hx] at lo
      obtain ⟨_, rfl⟩ := lo
      simp [execute, Heap.step, Heap.lookup, Option.bind_eq_some_iff] at run
      grind [Heap.applyAt]

theorem cleanup_once (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st body old current expected fields = some (next, ops)) :
    ∃ mid before last,
      evalWith Heap.step st.env h (body.map Event.instr) = some (mid, before) ∧
      execute Heap.step h ops = some last ∧
      (∀ x ∈ leaves old.payload, ∃ s, mid x = some s ∧ (before.data s).isSome = true ∧
        before.epoch s = h.epoch s ∧ last.data s = none ∧ last.epoch s = h.epoch s + 1) ∧
      (∀ x y, (x,y) ∈ fields → ∃ s, mid x = some s ∧ next.env y = some s ∧
        last.data s = before.data s ∧ last.epoch s = before.epoch s) := by
  obtain ⟨_, mid, before, last, scanned, ran, done, _, _, freed, kept⟩ :=
    Aggregate.compile_sound ok wf proj pass
  obtain ⟨ready, typed⟩ := scan_sound ok scanned
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, _, same, projectBefore, _⟩ := Owner.sound wf owns typed
  rw [ran] at same
  cases same
  have epoch := body_epoch ran
  refine ⟨mid.env, before, last, ran, done, ?_, ?_⟩
  · intro x hx
    have hidden : x ∉ fields.map Prod.fst := by
      rintro mem
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
      exact ((only_current pass).2 f hf).2 hx
    obtain ⟨s, bound, gone, once⟩ := freed x (List.mem_append_left _ hx) hidden
    have alive := (ready.owns.cover s).mpr ⟨x, bound⟩
    rw [← projectBefore] at alive
    exact ⟨s, bound, alive, congrFun epoch s, gone, by rwa [epoch] at once⟩
  · intro x y field
    obtain ⟨s, bound, _, _, dst, stable⟩ := kept x y field
    exact ⟨s, bound, dst, (stable s .self).2⟩

-- 存储层的一次新建。在申请新槽时，旧载荷的槽仍在保护集合里。
open Storage in
theorem stage_fresh {start finish : Storage.State} {protectedSlots : List Slot}
    {fresh : Slot} {initial : Nat} {block : Block} {after : Memory}
    (cover : Covers start) (valid : Valid start) (sep : Partition.Separate start)
    (pass : Protection.check protectedSlots start
      (.act ⟨.create fresh initial block, after⟩) = some finish) :
    start.table.live fresh = false ∧ finish.table.live fresh = true ∧
    finish.block fresh = block ∧ Partition.Separate finish ∧
    ∀ s ∈ protectedSlots, s ≠ fresh ∧ finish.table.live s = true ∧
      finish.block s = start.block s ∧ (start.block s).valid finish.memory ∧
      Disjoint (start.block s) block := by
  obtain ⟨allowed, created, protectedLive⟩ := Protection.act_iff.mp pass
  have separate := Independent.step_separate cover sep allowed created
  obtain ⟨mid, ran, _, kept⟩ := Protection.all_prefix cover valid pass (List.prefix_refl _)
  rw [Protection.replay pass] at ran
  cases ran
  obtain ⟨_, _, typed, _⟩ := step_sound cover created
  generalize ht : finish.table = t at typed
  obtain ⟨rfl, _⟩ := (step_iff cover typed).mp created
  cases empty : start.table.live fresh <;>
    simp [Fragment, Change.code, execute, Table.step, empty] at typed
  subst t
  refine ⟨rfl, by simp [put], by simp [update, put], separate, ?_⟩
  intro s hs
  obtain ⟨live, same, backed⟩ := kept s hs
  have ne : s ≠ fresh := by
    intro eq
    have prev := protectedLive s hs
    simp [eq, empty] at prev
  refine ⟨ne, live, same, backed, ?_⟩
  have apart := separate s fresh ne live (by simp [update, put])
  simpa [update, put, ne] using apart

end SHITalgebra.Owner.Deferred
