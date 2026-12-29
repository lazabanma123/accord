import SHITalgebra.Derived.Concurrency.ForkBatch
import SHITalgebra.Core.Control.Scope

/-! 同步完成后的词法子帧退出。嵌套借用先归还，只撤回本层引入的共享。
    父侧正在使用的所有者环境来自实际出口。 -/
namespace SHITalgebra.ForkExit
open ForkBatch (Layout State input mode slot)
open Owner (Name Env OwnOK cleanup evalWith)
open Owner.SharedRows (WellFormed free root)
open ForkTree (Cut)

variable {d : Layout} {ids : List Nat} {k : Cut} {a b now : State} {t : Table}
    {h last : Heap} {next : Env}

-- a 和 b 是同一次 check 的入口与输出。行尚未归位时不能直接退这一层。
-- 实验按列表精确核对，故等价但顺序不同的读者也可能被拒绝。
def close (d : Layout) (ids : List Nat) (a b now : State) (h : Heap) :
    Option (State × Heap) := do
  guard (now.2 = b.2)
  let (e,out) ← evalWith Heap.step now.1 h (cleanup now.1 (ids.map d.dst))
  return ((e,a.2),out)

theorem pending (diff : now.2 ≠ b.2) : close d ids a b now h = none := by
  simp [close,guard,diff,failure]

-- 即使父侧已把保留项移走，也能用同一个实际出口计算 resume。
theorem resume (own : OwnOK a.1 t) (wf : WellFormed a.2)
    (pass : ForkBatch.check d ids k a = some b) (rows : now.2 = b.2)
    (exit : Owner.Exit (ids.map d.dst) now.1 h next last) (i : Nat) (mem : i ∈ ids) :
    slot (next,a.2) (d.src i) = slot now (d.src i) ∧
    mode (next,a.2) (d.src i) = k.resume (input d a) (input d now) i := by
  obtain ⟨ready,ok⟩ := (ForkBatch.check_iff (d := d) (ids := ids) (k := k) own wf).mp
    (by rw [pass]; rfl)
  have post := (ForkBatch.checked own wf pass).1
  obtain ⟨origin,gate⟩ := post.frame i mem
  have same : root now.2 (d.src i) = root a.2 (d.src i) := by simp [root,rows,origin]
  rw [rows] at same
  have kept := exit.names (root a.2 (d.src i))
  rw [ite_eq_right (ready.outside wf mem)] at kept
  refine ⟨by simp [slot,rows,same,kept],?_⟩
  by_cases sh : i ∈ k.shared
  · have held := (post.fields i mem).1.trans ((ForkTree.grants ok).2.1 i sh).1
    have busy : free b.2 (d.src i) = false := by
      cases bad : free b.2 (d.src i)
      · rfl
      unfold mode ScopeKeys.access at held
      simp [bad] at held
    have live : (a.1 (root a.2 (d.src i))).isSome = true := by
      simp only [Cut.ok,Bool.and_eq_true,List.all_eq_true] at ok
      have present := ok.2 i sh
      unfold input mode ScopeKeys.access at present
      split at present
      · assumption
      · contradiction
    simp only [Cut.resume,input,mode,ScopeKeys.access,same,kept,rows,busy,live]
    cases now.1 (root a.2 (d.src i)) <;> simp [sh]
  · simp [Cut.resume,sh,input,mode,ScopeKeys.access,same,kept,rows,gate sh]

-- 接上普通 Scope 的两种执行。清理的是本层子名仍持有的槽，
-- 已经移交给返回名的槽不在其中。每个子名退出后连读权限也没有。
theorem close_spec (own : OwnOK a.1 t) (wf : WellFormed a.2)
    (pass : ForkBatch.check d ids k a = some b) (rows : now.2 = b.2)
    (safe : NoFuture h) (valid : OwnOK now.1 (project h)) :
    ∃ e out, close d ids a b now h = some ((e,a.2),out) ∧
      evalWith Table.step now.1 (project h) (cleanup now.1 (ids.map d.dst)) =
        some (e,project out) ∧
      Owner.Exit (ids.map d.dst) now.1 h e out ∧ OwnOK e (project out) ∧ NoFuture out ∧
      ∀ i ∈ ids, mode (e,a.2) (d.dst i) = none ∧
        slot (e,a.2) (d.src i) = slot now (d.src i) ∧
        mode (e,a.2) (d.src i) = k.resume (input d a) (input d now) i := by
  obtain ⟨e,out,typed,ran,exit,kept,future⟩ := Owner.cleanup_spec (ids.map d.dst) safe valid
  refine ⟨e,out,by simp [close,rows,guard,ran],typed,exit,kept,future,?_⟩
  intro i mem
  refine ⟨?_,resume own wf pass rows exit i mem⟩
  have ready := ((ForkBatch.check_iff (d := d) (ids := ids) (k := k) own wf).mp
    (by rw [pass]; rfl)).1
  have vacant := (ready.2.2 i mem).2
  simp [free] at vacant
  simp [mode,ScopeKeys.access,root,vacant.1,exit.names,List.mem_map_of_mem mem]

-- 按最内层在前的顺序退出已同步的帧。各层可有不同布局和入口表。
structure Frame where
  layout : Layout
  keys : List Nat
  cut : Cut
  entry : State
  started : State

def Linked : Owner.SharedRows.Rows → List Frame → Prop
  | _, [] => True
  | rs, f :: fs =>
    rs = f.started.2 ∧ WellFormed f.entry.2 ∧ (∃ t, OwnOK f.entry.1 t) ∧
    ForkBatch.check f.layout f.keys f.cut f.entry = some f.started ∧ Linked f.entry.2 fs

def unwind : List Frame → State → Heap → Option (State × Heap)
  | [], st, h => some (st,h)
  | f :: fs, st, h => do
    let (mid,out) ← close f.layout f.keys f.entry f.started st h
    unwind fs mid out

-- 多层连续退出也只会删除现有绑定。返回名若在所有清单之外，原槽保持。
theorem unwind_spec (fs : List Frame) (chain : Linked now.2 fs)
    (safe : NoFuture h) (valid : OwnOK now.1 (project h)) :
    ∃ st out, unwind fs now h = some (st,out) ∧ OwnOK st.1 (project out) ∧ NoFuture out ∧
      ∀ x, st.1 x = if x ∈ fs.flatMap (fun f => f.keys.map f.layout.dst) then none else now.1 x := by
  induction fs generalizing now h with
  | nil => exact ⟨now,h,rfl,valid,safe,by simp⟩
  | cons f fs ih =>
    obtain ⟨rows,wf,⟨t,own⟩,pass,rest⟩ := chain
    obtain ⟨e,mid,ran,_,exit,ok,good,_⟩ := close_spec own wf pass rows safe valid
    obtain ⟨st,out,done,owns,future,names⟩ :=
      ih (now := (e,f.entry.2)) rest good ok
    refine ⟨st,out,by simp [unwind,ran,done],owns,future,?_⟩
    intro x
    rw [names]
    simp only [List.flatMap_cons,List.mem_append,exit.names]
    grind

end SHITalgebra.ForkExit
