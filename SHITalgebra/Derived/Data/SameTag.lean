import SHITalgebra.Derived.Data.Dispatch
import SHITalgebra.Derived.Data.CommonExit

/-! 两条不同的路径都构造 Ok。按各自的分配依赖检查完毕后，尝试共享清理。
只处理整体忽略的 Result。共享的是逻辑槽操作，具体释放服务仍须按实例选择。 -/
namespace SHITalgebra.Owner.SameTag
open Dispatch

structure Source where
  left : Arm
  right : Arm
  failure : Arm

def Source.path (src : Source) (b : Bool) : Cases Arm :=
  ⟨if b then src.left else src.right, src.failure⟩

structure Plan where
  left : List Op
  right : List Op
  order : List Slot
  failure : Code

def prepare (st : Creation.State) (src : Source) : Option Plan := do
  let l ← emit st src.left .ok .ignore
  let r ← emit st src.right .ok .ignore
  let err ← emit st src.failure .err .ignore
  let slots ← CommonExit.mergeFrees l.exit r.exit
  return ⟨l.build, r.build, slots, err⟩

-- 将选择留在构造端。消费端的代码和输入中都没有来源分支位。
def Plan.path (p : Plan) (b : Bool) : Cases Code :=
  ⟨⟨if b then p.left else p.right, Bundle.frees p.order⟩, p.failure⟩

def Plan.exits (p : Plan) : Cases (List Op) := ⟨Bundle.frees p.order, p.failure.exit⟩

def consume (exits : Cases (List Op)) (value : Tag × Heap) : Option Heap :=
  execute Heap.step value.2 (exits.get value.1)

def consumePlain (exits : Cases (List Op)) (value : Tag × Untagged.State) : Untagged.State :=
  (exits.get value.1).foldl Untagged.step value.2

variable {st : Creation.State} {src : Source} {p : Plan} {h : Heap}

theorem path_checked (pass : prepare st src = some p) (b : Bool) :
    Dispatch.compile st (src.path b) .ignore = some (p.path b) := by
  obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨r, right, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨err, fail, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, shared, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨one, two⟩ := CommonExit.mergeFrees_iff.mp shared
  cases l; cases r
  dsimp only at one two
  cases one; cases two
  cases b <;> simp [Dispatch.compile, Source.path, Plan.path, left, right, fail]

theorem exit_eq (p : Plan) (b : Bool) (tag : Tag) :
    p.exits.get tag = ((p.path b).get tag).exit := by cases tag <;> rfl

theorem sound (ok : Creation.OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st src = some p) (b condition : Bool) :
    let tag := chosen condition
    let a := (src.path b).get tag
    ∃ mid before next k, Creation.scan st a.body = some mid ∧
      produce (p.path b) condition h = some (tag, before) ∧
      consume p.exits (tag, before) = some k ∧
      Creation.OK next ∧ project k = next.table ∧ NoFuture k ∧
      Aggregate.Discharged (.variant tag.index a.payload) [] mid before k ∧
      ∀ part, part <+: p.exits.get tag → ∃ j, execute Heap.step before part = some j ∧
        Bundle.Valid mid.history.links (project j) ∧ NoFuture j := by
  obtain ⟨handler, mid, before, next, k, branch, scanned, init, exit, _, ready,
    same, valid, gone, _, every⟩ := dispatch_sound ok wf proj (path_checked pass b) condition
  have ignored : handler = {} := (Option.some.inj branch).symm
  subst handler
  refine ⟨mid, before, next, k, scanned, init, ?_, ready, same, valid, gone, ?_⟩
  · unfold consume
    rw [exit_eq p b]
    exact exit
  · rw [exit_eq p b]
    exact every

theorem erased (ok : Creation.OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st src = some p) (b condition : Bool) :
    ∃ k, (produce (p.path b) condition h >>= consume p.exits) = some k ∧
      consumePlain p.exits (producePlain (p.path b) condition (Untagged.strip h)) =
        Untagged.strip k := by
  have refs : consume p.exits = Dispatch.consume (p.path b) := by
    funext value
    unfold consume Dispatch.consume
    rw [exit_eq p b]
  unfold consumePlain
  rw [refs, exit_eq p b]
  exact Dispatch.erase_sound ok wf proj (path_checked pass b) condition

-- 清理过程中，释放序列以外的槽（例如两个外层 Arena）保留载荷和世代。
theorem kept {k : Heap} {s : Slot} (ran : consume p.exits (.ok, h) = some k)
    (outside : s ∉ p.order) : k.data s = h.data s ∧ k.epoch s = h.epoch s := by
  change execute Heap.step h (Bundle.frees p.order) = some k at ran
  generalize p.order = xs at ran outside
  induction xs generalizing h with
  | nil => cases ran; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    change execute Heap.step h (.use (.slot x) .free :: Bundle.frees xs) = some k at ran
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.mem_cons, not_or] at outside
    obtain ⟨ne, later⟩ := outside
    obtain ⟨data, epoch⟩ := ih rest later
    cases hx : h.data x <;> simp [Heap.step, Heap.lookup, hx] at step
    subst mid
    simpa [Heap.applyAt, put, ne] using And.intro data epoch

-- 若底层实现将释放服务静态写死为按槽号查表，同一槽不能要求两个不同的实例。
def Routes (links : Bundle.Links) (slots : List Slot) (provider : Slot → Slot) : Prop :=
  ∀ s ∈ slots, ∀ a, (s, a) ∈ links → provider s = a

theorem provider_conflict {left right : Bundle.Links} {s a b : Slot} {order : List Slot}
    (freed : s ∈ order) (one : (s, a) ∈ left) (two : (s, b) ∈ right) (ne : a ≠ b) :
    ¬ ∃ provider, Routes left order provider ∧ Routes right order provider := by
  rintro ⟨provider, l, r⟩
  exact ne ((l s freed a one).symm.trans (r s freed b two))

-- 候选来源只用于公共清理的存活检查。各臂的实际创建记录仍有唯一的父槽。
open Bundle in
theorem candidates_valid (a b : Links) (t : Table) :
    Valid (a ++ b) t ↔ Valid a t ∧ Valid b t := by
  constructor
  · intro both
    exact ⟨fun _ _ edge => both (List.mem_append_left _ edge),
      fun _ _ edge => both (List.mem_append_right _ edge)⟩
  · rintro ⟨left, right⟩ _ _ edge
    exact (List.mem_append.mp edge).elim (fun e => left e) (fun e => right e)

-- 两臂以同一张表进入，只执行同一串 F。逐步检查所有候选等价于两臂分别通过。
open Bundle in
theorem candidates_release (a b : Links) (t u : Table) (slots : List Slot) :
    execute (release (a ++ b)) t (frees slots) = some u ↔
      execute (release a) t (frees slots) = some u ∧
      execute (release b) t (frees slots) = some u := by
  induction slots generalizing t with
  | nil => simp [frees, execute]
  | cons s rest ih =>
    cases step : t.step (.use (.slot s) .free) with
    | none => simp [frees, execute, release, step]
    | some m =>
      have eq : valid (a ++ b) m = true ↔ valid a m = true ∧ valid b m = true := by
        simp only [valid_iff, candidates_valid]
      change execute _ t (.use (.slot s) .free :: frees rest) = _ ↔
        execute _ t (.use (.slot s) .free :: frees rest) = _ ∧
        execute _ t (.use (.slot s) .free :: frees rest) = _
      cases ha : valid a m <;> cases hb : valid b m <;>
        simp [execute, release, step, eq, ha, hb, ih]

end SHITalgebra.Owner.SameTag
