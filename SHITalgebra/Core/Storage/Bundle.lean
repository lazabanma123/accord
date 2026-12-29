import SHITalgebra.Core.Control.Scope

/-! 复合返回只改变持有者，依赖边仍以槽位为端点。本段只允许移动和清理，
不复用槽位、不重置父资源。边表由入口提供，方向为子资源到父资源。 -/
namespace SHITalgebra.Owner.Bundle

abbrev Links := List (Slot × Slot)
abbrev Fields := List (Name × Name)

def Valid (links : Links) (t : Table) : Prop :=
  ∀ ⦃child parent⦄, (child, parent) ∈ links → t.live child = true → t.live parent = true

def valid (links : Links) (t : Table) : Bool :=
  links.all fun (child, parent) => !t.live child || t.live parent

theorem valid_iff (links : Links) (t : Table) : valid links t = true ↔ Valid links t := by
  simp only [valid, List.all_eq_true, Prod.forall, Valid]
  constructor
  · intro ok child parent edge live
    simpa [live] using ok child parent edge
  · intro ok child parent edge
    cases live : t.live child
    · rfl
    · simpa [live] using ok edge live

-- 从子槽出发沿零条或多条边到达任一依赖，包括本身。
inductive Needs (links : Links) (s : Slot) : Slot → Prop where
  | self : Needs links s s
  | parent {c p} : Needs links s c → (c, p) ∈ links → Needs links s p

variable {links : Links} {env mid last : Env} {locals : List Name} {fields : Fields}
  {h k : Heap} {t u : Table} {ops : List Op} {x y : Name} {s : Slot}

theorem Valid.ancestors {s p : Slot} (v : Valid links t) (live : t.live s = true)
    (path : Needs links s p) : t.live p = true := by
  induction path with
  | self => exact live
  | parent _ edge ih => exact v edge ih

-- 每释放一项就检查，防止先释放父再释放子、最终恰好全空的错误顺序。
def release (links : Links) (t : Table) : Op → Option Table
  | .use (.slot s) .free => do
    let next ← t.step (.use (.slot s) .free)
    if valid links next then some next else none
  | _ => none

theorem release_sound (ran : execute (release links) t ops = some u) (v : Valid links t) :
    Fragment t ops u ∧ Valid links u := by
  induction ops generalizing t with
  | nil => cases ran; exact ⟨rfl, v⟩
  | cons op rest ih =>
    obtain ⟨m, step, tail⟩ := Option.bind_eq_some_iff.mp ran
    have pair : t.step op = some m ∧ Valid links m := by
      unfold release at step
      split at step
      · obtain ⟨next, eq, gate⟩ := Option.bind_eq_some_iff.mp step
        split at gate
        · cases gate; exact ⟨eq, (valid_iff _ _).mp (by assumption)⟩
        · contradiction
      · contradiction
    obtain ⟨done, safe⟩ := ih tail pair.2
    exact ⟨by simpa [Fragment, execute, pair.1] using done, safe⟩

-- 出口的每个底层指令前缀都能在参考堆上执行，且没有活子槽依赖死父槽。
theorem prefix_sound {tail : List Op} (wf : NoFuture h) (v : Valid links (project h))
    (ran : execute (release links) (project h) (ops ++ tail) = some u) :
    ∃ before, execute Heap.step h ops = some before ∧ Valid links (project before) ∧
      NoFuture before := by
  rw [execute_append] at ran
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨typed, safe⟩ := release_sound first v
  obtain ⟨before, run, eq, wf'⟩ := fragment_sound wf typed
  exact ⟨before, run, eq.symm ▸ safe, wf'⟩

-- 字段是已消除遮蔽的局部所有者名与调用者结果名。交接期间不执行清理。
def moveAll (env : Env) (locals : List Name) : Fields → Option Env
  | [] => some env
  | (src, dst) :: rest =>
    if src ∈ locals ∧ dst ∉ locals then
      (resolve env (.move src dst)).bind fun (next, _) => moveAll next locals rest
    else none

def moves (fields : Fields) : List Instr := fields.map fun (x, y) => .move x y

theorem moveAll_sound (ok : OwnOK env t) (moved : moveAll env locals fields = some mid) :
    lower env (moves fields) = some (mid, []) ∧ OwnOK mid t ∧
    (∀ z s, z ∉ locals → env z = some s → mid z = some s) ∧
    (∀ z ∈ locals, mid z = if z ∈ fields.map Prod.fst then none else env z) ∧
    ∀ x y, (x, y) ∈ fields → x ∈ locals ∧ y ∉ locals ∧
      ∃ s, env x = some s ∧ env y = none ∧ mid y = some s := by
  induction fields generalizing env with
  | nil =>
    cases moved
    exact ⟨rfl, ok, fun _ _ _ hz => hz, by simp, by simp⟩
  | cons pair rest ih =>
    obtain ⟨src, dst⟩ := pair
    rw [moveAll] at moved
    split at moved
    · obtain ⟨inside, outside⟩ := ‹src ∈ locals ∧ dst ∉ locals›
      obtain ⟨⟨_, _⟩, step, tail⟩ := Option.bind_eq_some_iff.mp moved
      obtain ⟨⟨s, bound⟩, fresh⟩ := (move_iff env src dst).mp (by rw [step]; rfl)
      obtain ⟨eq, owns, old, new, other⟩ := move_spec ok bound fresh
      rw [eq] at step
      cases step
      obtain ⟨lo, final, keep, localNames, spec⟩ := ih owns tail
      refine ⟨?_, final, ?_, ?_, ?_⟩
      · change lower env (.move src dst :: moves rest) = _
        simp [lower, eq, lo]
      · intro z r out hz
        have ne : z ≠ dst := by rintro rfl; simp [fresh] at hz
        exact keep z r out ((other z (fun h => out (h.symm ▸ inside)) ne).trans hz)
      · intro z zin
        rw [localNames z zin]
        by_cases same : z = src
        · simp [same, old]
        · simp only [List.map_cons, List.mem_cons, same, false_or,
            other z same (fun eq => outside (eq ▸ zin))]
      · intro x y mem
        rcases List.mem_cons.mp mem with eq | later
        · cases eq
          exact ⟨inside, outside, s, bound, fresh, keep _ _ outside new⟩
        obtain ⟨xin, yout, r, hx, hy, hz⟩ := spec x y later
        have nx : x ≠ src := by rintro rfl; simp [old] at hx
        have ny : y ≠ dst := by rintro rfl; simp [new] at hy
        rw [other x nx (fun h => outside (h ▸ xin))] at hx
        rw [other y (fun h => yout (h.symm ▸ inside)) ny] at hy
        exact ⟨xin, yout, r, hx, hy, hz⟩
    · contradiction

-- 先交接所有结果，再按给定的从内到外顺序清理。空字段列表也可用于调用者退出。
def handoff (links : Links) (env : Env) (t : Table) (locals : List Name) (fields : Fields) :
    Option (Env × List Op) := do
  if valid links t then
    let mid ← moveAll env locals fields
    let (last, ops) ← lower mid (cleanup mid locals)
    let _ ← execute (release links) t ops
    return (last, ops)
  else none

-- 整个局部包都已移出时，无论依赖深度如何，出口没有任何底层操作。
theorem whole_bundle (ok : OwnOK env t) (v : Valid links t)
    (moved : moveAll env locals fields = some mid)
    (all : ∀ z ∈ locals, env z ≠ none → z ∈ fields.map Prod.fst) :
    handoff links env t locals fields = some (mid, []) := by
  obtain ⟨_, _, _, names, _⟩ := moveAll_sound ok moved
  have gone (z : Name) (mem : z ∈ locals) : mid z = none := by
    rw [names z mem]
    by_cases free : env z = none
    · simp [free]
    · simp [all z mem free]
  have empty (xs : List Name) (absent : ∀ z ∈ xs, mid z = none) : cleanup mid xs = [] := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      rw [cleanup, absent z (by simp)]
      exact ih (fun y hy => absent y (List.mem_cons_of_mem _ hy))
  simp [handoff, (valid_iff _ _).mpr v, moved, empty locals gone, lower, execute]

private theorem accepted (pass : handoff links env t locals fields = some (last, ops)) :
    Valid links t ∧ ∃ mid u, moveAll env locals fields = some mid ∧
      lower mid (cleanup mid locals) = some (last, ops) ∧ execute (release links) t ops = some u := by
  unfold handoff at pass
  split at pass
  · obtain ⟨m, moved, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, _⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨u, ran, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨(valid_iff _ _).mp (by assumption), m, u, moved, lo, ran⟩
  · contradiction

theorem handoff_prefix {tail : List Op} (wf : NoFuture h)
    (pass : handoff links env (project h) locals fields = some (last, ops ++ tail)) :
    ∃ before, execute Heap.step h ops = some before ∧ Valid links (project before) ∧
      NoFuture before := by
  obtain ⟨v, _, _, _, _, ran⟩ := accepted pass
  exact prefix_sound wf v ran

-- 原槽及其任意层依赖都必须保留原实例。检查最终存活还不够，故同时比较世代。
def Returned (links : Links) (env : Env) (h : Heap) (last : Env) (k : Heap)
    (x y : Name) : Prop :=
  ∃ s, env x = some s ∧ env y = none ∧ last x = none ∧ last y = some s ∧
    ∀ p, Needs links s p → (project k).live p = true ∧
      k.data p = h.data p ∧ k.epoch p = h.epoch p

private theorem survives (exit : Exit locals mid h last k) (v : Valid links (project k))
    (owns : OwnOK last (project k)) (inside : x ∈ locals) (outside : y ∉ locals)
    (bound : env x = some s) (fresh : env y = none) (new : mid y = some s) :
    Returned links env h last k x y := by
  have dst : last y = some s := by rw [exit.names, ite_eq_right outside, new]
  have live := (owns.cover s).mpr ⟨y, dst⟩
  refine ⟨s, bound, fresh, by simp [exit.names, inside], dst, ?_⟩
  intro p path
  have parent := v.ancestors live path
  refine ⟨parent, exit.kept p ?_⟩
  intro localP
  have gone := (exit.freed p localP).1
  simp [project, gone] at parent

theorem handoff_sound (wf : NoFuture h) (ok : OwnOK env (project h))
    (pass : handoff links env (project h) locals fields = some (last, ops)) :
    ∃ mid k, moveAll env locals fields = some mid ∧
      evalWith Heap.step env h (moves fields ++ cleanup mid locals) = some (last, k) ∧
      execute Heap.step h ops = some k ∧ execute Table.step (project h) ops = some (project k) ∧
      Exit locals mid h last k ∧ OwnOK last (project k) ∧ NoFuture k ∧ Valid links (project k) ∧
      ∀ x y, (x, y) ∈ fields → Returned links env h last k x y := by
  obtain ⟨v, m, u, moved, lo, checked⟩ := accepted pass
  obtain ⟨erased, midOK, _, _, spec⟩ := moveAll_sound ok moved
  obtain ⟨typed, validEnd⟩ := release_sound checked v
  obtain ⟨e, after, _, ran, exit, owns, safe⟩ := cleanup_spec locals wf midOK
  obtain ⟨k, exec, proj, _⟩ := fragment_sound wf typed
  have same := ran
  simp [evalWith, lo, exec] at same
  obtain ⟨rfl, rfl⟩ := same
  subst u
  refine ⟨m, k, moved, ?_, exec, typed, exit, owns, safe, validEnd, ?_⟩
  · have moveRun : evalWith Heap.step env h (moves fields) = some (m, h) := by
      simp [evalWith, erased, execute]
    rw [eval_append, moveRun]
    exact ran
  · intro x y mem
    obtain ⟨inside, outside, _, bound, fresh, new⟩ := spec x y mem
    exact survives exit validEnd owns inside outside bound fresh new

-- 返回字段需要的父资源若归即将退出的作用域所有，它也必须被交接。
theorem must_export {z : Name} {p : Slot} (wf : NoFuture h) (ok : OwnOK env (project h))
    (pass : handoff links env (project h) locals fields = some (last, ops))
    (field : (x, y) ∈ fields) (src : env x = some s) (path : Needs links s p)
    (parent : env z = some p) (inside : z ∈ locals) : z ∈ fields.map Prod.fst := by
  obtain ⟨_, _, moved, _, _, _, exit, _, _, _, returned⟩ := handoff_sound wf ok pass
  obtain ⟨_, bound, _, _, _, kept⟩ := returned x y field
  rw [src] at bound
  cases bound
  obtain ⟨_, _, _, names, _⟩ := moveAll_sound ok moved
  by_cases mem : z ∈ fields.map Prod.fst
  · exact mem
  · have gone := (exit.freed p ⟨z, inside, by rw [names z inside, ite_eq_right mem, parent]⟩).1
    have live := (kept p path).1
    simp [project, gone] at live

end SHITalgebra.Owner.Bundle
