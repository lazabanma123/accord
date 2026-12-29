import SHITalgebra.Derived.L1.L1TaskScope
import SHITalgebra.Derived.L1.L1Metadata

/-! 任务清理使用实际执行者的权限。位置由启动、失败和交回协议确定。
    成功启动后，所有可能使用的已知区间保留到等待为止。 -/
namespace SHITalgebra.L1.TaskContracts
open Owner
open TaskScope (Script Schedule Entry Pending)
open E.Capability (Key)
open Metadata (Decl Info)
open Storage (Block)

abbrev Blocks := List Block

def apart (xs ys : Blocks) := xs.all fun x => ys.all (Storage.Partition.apart x)

def resolve (ds : List Decl) (live : Blocks) (x : Name) (s : Slot) (old : Option Key) :
    Option Info := do
  let info ← (Metadata.Policy.declared ds).lookup x s
  guard (old.isNone || old == info.release)
  guard (apart info.layout.toList live)
  return info

-- 词法作用域退出后临时布局可以复用。原有显式契约与清单必须一致。
def stmt (ds : List Decl) (live : Blocks) : Stmt → Option Stmt
  | .scope x s n k b => do
    let info ← resolve ds live x s k
    return .scope x s n info.release (← stmt ds (info.layout.toList ++ live) b)
  | .seq a b => return .seq (← stmt ds live a) (← stmt ds live b)
  | .branch x a b => return .branch x (← stmt ds live a) (← stmt ds live b)
  | .loop x b => return .loop x (← stmt ds live b)
  | .lend x y b => return .lend x y (← stmt ds live b)
  | a => some a

def task (ds : List Decl) (t : TaskScope.Task) : Option TaskScope.Task := do
  let j := t.job
  let info ← resolve ds [] j.x j.slot j.onDrop
  let bind := stmt ds info.layout.toList
  let work ← bind j.work
  let failed ← bind j.failed
  let after ← j.afterJoin.mapM bind
  return {t with job := {j with onDrop := info.release,work,failed,afterJoin := after}}

def script (ds : List Decl) : Script → Option Script
  | .exit t => some (.exit t)
  | .spawn h t yes no => return .spawn h (← task ds t) (← script ds yes) (← script ds no)
  | .move x y b => return .move x y (← script ds b)
  | .join h b => return .join h (← script ds b)
  | .peek h b => return .peek h (← script ds b)

-- 沿用 TaskScope 的槽集合上界，同一槽的不同创建点保留所有可能布局。
def blocks (ds : List Decl) (t : TaskScope.Task) : Blocks :=
  ds.filterMap fun d => if t.slotsUsed.contains d.slot then d.info.layout else none

abbrev Active := List (Nat × Blocks)

def available (ds : List Decl) (pending : Active) (t : TaskScope.Task) :=
  pending.all fun b => apart (blocks ds t) b.2

def advance (ds : List Decl) (pending : Active) : TaskScope.Action → Option Active
  | .start e => do
    guard (available ds pending e.task)
    return (e.id,blocks ds e.task) :: pending
  | .failed t => do
    guard (available ds pending t)
    return pending
  | .peek _ => some pending
  | .wait e _ => do
    guard (pending.lookup e.id == some (blocks ds e.task))
    return pending.filter fun b => b.1 != e.id

def verify (ds : List Decl) (pending : Active) : Schedule → Bool
  | .done _ => pending.isEmpty
  | .branch a b => verify ds pending a && verify ds pending b
  | .step a b => (advance ds pending a).any fun next => verify ds next b

def prepare (parent child : List Key) (defs : Option (List Decl)) (s : Script) :
    Option Schedule := do
  match defs with
  | none => TaskScope.prepare parent child s
  | some ds =>
    let tree ← TaskScope.prepare parent child (← script ds s)
    guard (verify ds [] tree)
    return tree

variable {ds : List Decl} {tree : Schedule} {s : Script} {parent child : List Key}
  {t t' : TaskScope.Task} {ps : Active} {xs : List TaskScope.Action} {tag : Dispatch.Tag}

theorem bound (pass : task ds t = some t') :
    ∃ info, (Metadata.Policy.declared ds).lookup t.job.x t.job.slot = some info ∧
      t'.job.onDrop = info.release ∧ t'.job.x = t.job.x ∧ t'.job.slot = t.job.slot ∧
      t'.job.afterJoin.isSome = t.job.afterJoin.isSome := by
  obtain ⟨info,got,h⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,mapped,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_,decl,z⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,z⟩ := Option.bind_eq_some_iff.mp z
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp z
  cases eq
  refine ⟨_,decl,rfl,rfl,rfl,?_⟩
  cases j : t.job.afterJoin <;> rw [j] at mapped
  · cases mapped; rfl
  · rename_i after
    cases h : stmt ds info.layout.toList after <;> simp [Option.mapM,h] at mapped
    subst_vars; rfl

theorem valid (pass : prepare parent child (some ds) s = some tree) :
    ∃ resolved, script ds s = some resolved ∧
      TaskScope.prepare parent child resolved = some tree ∧ verify ds [] tree := by
  obtain ⟨_,source,h⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,built,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  refine ⟨_,source,built,?_⟩
  unfold guard at gate
  split at gate
  · assumption
  · contradiction

theorem prepared {defs} (pass : prepare parent child defs s = some tree) :
    ∃ resolved, TaskScope.prepare parent child resolved = some tree := by
  cases defs with
  | none => exact ⟨s,pass⟩
  | some => obtain ⟨_,_,h,_⟩ := valid pass; exact ⟨_,h⟩

theorem released (ok : verify ds ps tree) (path : TaskScope.Path tree xs tag) :
    xs.foldlM (advance ds) ps = some [] := by
  induction path generalizing ps with
  | done => cases ps <;> first | rfl | contradiction
  | yes _ ih => exact ih (Bool.and_eq_true _ _ |>.mp ok).1
  | no _ ih => exact ih (Bool.and_eq_true _ _ |>.mp ok).2
  | @step _ _ _ a _ ih =>
    rw [verify] at ok
    cases h : advance ds ps a with
    | none => simp [h] at ok
    | some next =>
      rw [List.foldlM_cons,h]
      exact ih (by simpa [h] using ok)

def Separated (pending : Active) :=
  pending.Pairwise fun x y => ∀ a ∈ x.2, ∀ b ∈ y.2, Storage.Disjoint a b

theorem separated {next : Active} {a : TaskScope.Action} (pre : Separated ps)
    (step : advance ds ps a = some next) : Separated next := by
  cases a with
  | start e =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    have ok : available ds ps e.task := by
      unfold guard at h
      split at h
      · assumption
      · contradiction
    refine List.pairwise_cons.mpr ⟨?_,pre⟩
    intro y m b active c held
    have pair := List.all_eq_true.mp ok y m
    exact (Storage.Partition.apart_iff _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp pair b active) c held)
  | failed =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq; exact pre
  | peek => cases step; exact pre
  | wait =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq; exact List.Pairwise.filter _ pre

theorem prefix_separated {ys : List TaskScope.Action}
    (ok : verify ds [] tree) (path : TaskScope.Path tree xs tag)
    (cut : ys <+: xs) :
    ∃ active, ys.foldlM (advance ds) [] = some active ∧ Separated active := by
  obtain ⟨tail,rfl⟩ := cut
  have h := released ok path
  rw [List.foldlM_append] at h
  obtain ⟨active,steps,_⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨_,steps,?_⟩
  suffices full : ∀ (zs : List TaskScope.Action) (start finish : Active),
      Separated start → zs.foldlM (advance ds) start = some finish → Separated finish from
    full _ _ _ List.Pairwise.nil steps
  intro zs
  induction zs with
  | nil =>
    intro start finish pre hit
    cases hit; exact pre
  | cons _ _ ih =>
    intro start finish pre hit
    rw [List.foldlM_cons] at hit
    obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp hit
    exact ih _ _ (separated pre one) more

-- 不论成功时由谁清理，启动失败总得能在父侧清理。
theorem authority {e : TaskScope.Entry} {k : Key}
    (ok : TaskScope.prepare parent child s = some tree) (path : TaskScope.Path tree xs tag)
    (wait : e ∈ TaskScope.waits xs) (key : e.task.job.onDrop = some k) :
    k ∈ parent ∧ (e.task.job.afterJoin = none → k ∈ child) := by
  obtain ⟨_,built,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨yes,no⟩ := TaskScope.wait_authority built path wait
  constructor
  · simp [Spawn.Job.allowed,key] at no
    exact no.2
  · intro h
    simp [Spawn.Job.allowed,h,key] at yes
    exact yes.2

end SHITalgebra.L1.TaskContracts
