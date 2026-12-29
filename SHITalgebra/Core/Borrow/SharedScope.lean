import SHITalgebra.Core.Storage.Creation

/-! 两个分支在同一作用域内共用一段普通读写。只在这段代码内隐藏分配来源。
交接或清理结束这个范围，必须重新使用各臂自己的创建记录和依赖。 -/
namespace SHITalgebra.Owner.SharedScope
open Creation

abbrev View := List (Name × Slot)

def view (st : State) (visible : List Name) : View :=
  visible.filterMap fun x => do
    let s ← st.env x
    if s ∈ st.history.allocators then none else some (x, s)

def meet (left right : View) : View :=
  left.filter fun pair => pair ∈ right

theorem meet_iff {left right : View} {pair : Name × Slot} :
    pair ∈ meet left right ↔ pair ∈ left ∧ pair ∈ right := by
  simp [meet]

theorem meet_size (left right : View) : (meet left right).length ≤ left.length :=
  List.length_filter_le _ _

-- 每多一个入口就取一次交集。这里只度量公共读写所需的表，不计各出口的完整状态。
theorem fold_size (first : View) (rest : List View) :
    (rest.foldl meet first).length ≤ first.length := by
  induction rest generalizing first with
  | nil => exact Nat.le_refl _
  | cons next rest ih => exact Nat.le_trans (ih (meet first next)) (meet_size first next)

theorem fold_iff (first : View) (rest : List View) (pair : Name × Slot) :
    pair ∈ rest.foldl meet first ↔ ∀ v ∈ first :: rest, pair ∈ v := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest ih =>
    rw [List.foldl_cons, ih]
    simp [meet_iff, and_assoc]

def Covers (st : State) (v : View) : Prop :=
  ∀ ⦃x s⦄, (x, s) ∈ v → st.env x = some s ∧ s ∉ st.history.allocators

variable {st : State} {v : View} {h : Heap} {ops : List Op}

theorem view_covers (st : State) (visible : List Name) : Covers st (view st visible) := by
  intro x s mem
  obtain ⟨z, _, bound⟩ := List.mem_filterMap.mp mem
  obtain ⟨r, found, gate⟩ := Option.bind_eq_some_iff.mp bound
  split at gate
  · contradiction
  · cases gate; exact ⟨found, by assumption⟩

theorem meet_covers {l r : State} {a b : View} (left : Covers l a) (right : Covers r b) :
    Covers l (meet a b) ∧ Covers r (meet a b) :=
  ⟨fun _ _ mem => left (meet_iff.mp mem).1, fun _ _ mem => right (meet_iff.mp mem).2⟩

theorem fold_covers {first : View} {rest : List View} (entry : v ∈ first :: rest)
    (cover : Covers st v) : Covers st (rest.foldl meet first) :=
  fun _ _ mem => cover ((fold_iff first rest _).mp mem v entry)

-- 不允许 reset、重新分配、移动或清理。单独的类型避免把普通写入误用作管理操作。
inductive Access where
  | read (x : Name)
  | write (x : Name) (value : Nat)

def Access.name : Access → Name
  | .read x | .write x _ => x

def Access.action : Access → Action
  | .read _ => .read
  | .write _ n => .write n

def Access.instr : Access → Instr
  | .read x => .read x
  | .write x n => .write x n

def emit (v : View) : List Access → Option (List Op)
  | [] => some []
  | a :: rest => do
    let s ← v.lookup a.name
    let tail ← emit v rest
    return .use (.slot s) a.action :: tail

-- 对同一段指令的每个可能入口，访问名字解析到相同槽，所有祖先仍然存活。
theorem accessible {x : Name} {s : Slot} (ok : OK st) (cover : Covers st v)
    (found : v.lookup x = some s) :
    st.env x = some s ∧ s ∉ st.history.allocators ∧
      ∀ p, Bundle.Needs st.history.links s p → st.table.live p = true := by
  obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp found
  obtain ⟨bound, leaf⟩ := cover (x := x) (s := s) (by simp [split])
  have live := (ok.owns.cover s).mpr ⟨x, bound⟩
  exact ⟨bound, leaf, fun _ path => ok.recorded.valid.ancestors live path⟩

variable {body : List Access}

theorem emit_sound (ok : OK st) (cover : Covers st v) (pass : emit v body = some ops)
    (wf : NoFuture h) (proj : project h = st.table) :
    lower st.env (body.map Access.instr) = some (st.env, ops) ∧
    ∃ k, execute Heap.step h ops = some k ∧ project k = st.table ∧ NoFuture k ∧
      k.epoch = h.epoch ∧ ∀ p ∈ st.history.allocators, k.data p = h.data p := by
  induction body generalizing ops h with
  | nil => cases pass; exact ⟨rfl, h, rfl, proj, wf, rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨s, found, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨tail, emitted, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨bound, leaf, ancestors⟩ := accessible ok cover found
    have live := ancestors s .self
    rw [← proj] at live
    obtain ⟨value, present⟩ := Option.isSome_iff_exists.mp live
    let mid := h.applyAt s value a.action
    have step : h.step (.use (.slot s) a.action) = some mid := by
      simp [Heap.step, Heap.lookup, present, mid]
    have same : project mid = st.table := by
      unfold mid
      rw [project_apply h wf s value a.action present]
      cases a <;> exact proj
    obtain ⟨lo, k, ran, final, safe, epoch, data⟩ :=
      ih emitted (noFuture_apply h wf s value a.action) same
    refine ⟨?_, k, ?_, final, safe, ?_, ?_⟩
    · cases a <;> simp [Access.name] at bound <;>
        simp [Access.instr, Access.action, lower, resolve, bound, lo]
    · rw [execute, step]; exact ran
    · rw [epoch]; cases a <;> rfl
    · intro p mem
      have ne : p ≠ s := fun eq => leaf (eq ▸ mem)
      rw [data p mem]
      cases a <;> simp [Access.action, Heap.applyAt, put, ne]

structure Arm where
  code : List Event
  fields : Bundle.Fields

def Arm.run (a : Arm) (entry : State) := compile entry a.code a.fields

abbrev Path := State × List Op

structure Plan where
  branch : Bool → Path
  shared : List Op

-- 每臂先检查局部退出。只发射一次公共段，不选取任意一臂的依赖作为公共状态。
def join (entry : State) (arms : Bool → Arm) (visible : List Name) (tail : List Access) :
    Option Plan := do
  let l ← (arms true).run entry
  let r ← (arms false).run entry
  let code ← emit (meet (view l.1 visible) (view r.1 visible)) tail
  return ⟨fun b => if b then l else r, code⟩

variable {arms : Bool → Arm} {visible : List Name} {plan : Plan}

theorem join_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : join st arms visible body = some plan) (b : Bool) :
    let (out, branch) := plan.branch b
    (arms b).run st = some (out, branch) ∧ OK out ∧
    lower out.env (body.map Access.instr) = some (out.env, plan.shared) ∧
    ∃ k, execute Heap.step h (branch ++ plan.shared) = some k ∧
      project k = out.table ∧ NoFuture k := by
  obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨r, right, tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, shared, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have chosen : (arms b).run st = some (if b then l else r) := by
    cases b
    · exact right
    · exact left
  obtain ⟨bothL, bothR⟩ := meet_covers (view_covers l.1 visible) (view_covers r.1 visible)
  have cover : Covers (if b then l else r).1 (meet (view l.1 visible) (view r.1 visible)) := by
    cases b
    · exact bothR
    · exact bothL
  obtain ⟨ready, _, mid, ran, same, safe⟩ := compile_sound ok wf proj chosen
  obtain ⟨lo, k, done, final, wf', _⟩ := emit_sound ready cover shared safe same
  refine ⟨chosen, ready, lo, k, ?_, final, wf'⟩
  rw [execute_append, ran]
  exact done

-- 清理与向外返回都要重新看真实来源。任一臂失败，整个出口就不可用。
def Plan.exitArm (p : Plan) (locals : List Name) (fields : Bundle.Fields) (b : Bool) :
    Option Path := do
  let (out, branch) := p.branch b
  let (last, frees) ← finish out locals fields
  return (last, branch ++ p.shared ++ frees)

def Plan.close (p : Plan) (locals : List Name) (fields : Bundle.Fields) :
    Option (Bool → Path) := do
  let l ← p.exitArm locals fields true
  let r ← p.exitArm locals fields false
  return fun b => if b then l else r

theorem Plan.closed_arm {locals : List Name} {fields : Bundle.Fields} {paths : Bool → Path}
    {p : Plan} (closed : p.close locals fields = some paths) (b : Bool) :
    p.exitArm locals fields b = some (paths b) := by
  obtain ⟨_, left, rest⟩ := Option.bind_eq_some_iff.mp closed
  obtain ⟨_, right, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases b
  · exact right
  · exact left

theorem close_sound {locals : List Name} {fields : Bundle.Fields} {paths : Bool → Path}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : join st arms visible body = some plan)
    (closed : plan.close locals fields = some paths) (b : Bool) :
    let (last, code) := paths b
    OK last ∧ ∃ k, execute Heap.step h code = some k ∧ project k = last.table ∧ NoFuture k := by
  obtain ⟨_, ready, _, mid, ran, same, safe⟩ := join_sound ok wf proj pass b
  obtain ⟨⟨_, _⟩, exit, eq⟩ := Option.bind_eq_some_iff.mp (Plan.closed_arm closed b)
  obtain ⟨valid, _, k, done, final, wf', _⟩ := finish_sound ready safe same exit
  dsimp only
  rw [← Option.some.inj eq]
  refine ⟨valid, k, ?_, final, wf'⟩
  rw [execute_append, ran]
  exact done

end SHITalgebra.Owner.SharedScope
