import Accord.Proof.SlotInvoke

/-! 在同一条已执行路径上组合活槽来源和默认堆保持。没有假设每个
    子帧能看到外层的整张表，也不要求调用的返回路径已成功。 -/
namespace Accord.Run.Entry
open NameBalance Physical Projection SHITalgebra

variable {a f g : Frame} {code : CheckedProcedures} {d n : Nat} {p : Procedure}

def Service (f : Frame) (xs : List Op) :=
  f.env 0 = some 0 ∧ ∀ op ∈ xs, Lower.respects [] [0] op

private theorem root_step {op : Op} (allowed : Lower.respects [] [0] op) :
    FrameInputs.root true op := by
  unfold FrameInputs.root
  split
  · rfl
  exact allowed

theorem walk_coverage {xs : List Op} {ms} {u v : Replay.Cursor} {ys}
    (sub : ChildTasks code n (d+1))
    (w : Walk code.items d (Access.Verified code n (d+1)) a f xs g)
    (valid : Access.Valid ms f) (allowed : ∀ op ∈ xs, Lower.respects ms [] op)
    (fit : ∀ op ∈ xs, op.exactHandoff)
    (replay : Replay.run u (xs.flatMap Op.effects) = some (v,ys))
    (ready : Ready f u xs) :
    Covers f g (Service f xs) ∧ (Service f xs → g.env 0 = some 0) := by
  induction w generalizing u ys with
  | nil => exact ⟨.same rfl rfl rfl rfl,fun h => h.1⟩
  | clock _ clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock
    obtain ⟨h,last⟩ := ih ⟨valid.live,valid.unique,valid.outputs⟩ allowed fit replay
      (ready.unobserved (fun _ => rfl))
    exact ⟨⟨h.hidden,h.jobs,h.root⟩,last⟩
  | test _ test _ ih =>
    unfold popCond at test
    obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok test
    cases eq
    rw [popInt_shape hit] at ih
    obtain ⟨h,last⟩ := ih ⟨valid.live,valid.unique,valid.outputs⟩ allowed fit replay
      (ready.unobserved (fun _ => rfl))
    exact ⟨⟨h.hidden,h.jobs,h.root⟩,last⟩
  | @one f op g xs last bound r ok tail ih =>
    rw [List.flatMap_cons] at replay
    obtain ⟨mid,_,_,first,rest,_⟩ := Replay.cut replay
    have single := route_covers sub bound valid (allowed op (.head _)) (fit op (.head _))
      r ok ready.head first
    have step := instruction bound ok (fit op (.head _)) first ready.head
    have access := (Access.route Access.reuse bound valid r (allowed op (.head _))).2 ok
    obtain ⟨after,done⟩ := ih access.valid (fun _ m => allowed _ (.tail _ m))
      (fun _ m => fit _ (.tail _ m)) rest (ready.next first step)
    have keep (h : Service f (op::xs)) : Service g xs := by
      have change := (completed bound r ok).ifPost child_returns
      exact ⟨change.heap true (fun _ => h.1) (root_step (h.2 _ (.head _))),
        fun _ m => h.2 _ (.tail _ m)⟩
    exact ⟨(single.restrict fun h : Service f (op::xs) => ⟨h.1,h.2 _ (.head _)⟩).trans
      (after.restrict keep),fun h => done (keep h)⟩

theorem coverage (proof : Access.Verified code n d p a)
    (ran : executeCode code.items d p.code a = .ok g) :
    Tracked a g ∧ (∀ ⦃s⦄, Hidden g s → Hidden a s) ∧
    (Tasks a → Tasks g) ∧
    (a.env 0 = some 0 → p.code.allOps (Lower.respects [] [0]) →
      g.env 0 = some 0 ∧ g.heap.data 0 = a.heap.data 0 ∧ g.heap.epoch 0 = a.heap.epoch 0) := by
  induction n generalizing d p a g with
  | zero => rw [Access.Verified] at proof; contradiction
  | succ n ih =>
    have sub : ChildTasks code n (d+1) := fun _ _ _ checked run => (ih checked run).2.2.1
    obtain ⟨last,ops,_,pre,walk,ready,_,_,exit⟩ := proof.path
    rcases exit with ⟨_,ok,eq,_⟩|⟨_,bad,_⟩
    case inr => rw [ran] at bad; contradiction
    rw [ran] at ok; cases ok
    obtain ⟨_,_,replay,_⟩ := pre.safe (code.projected _ proof.member)
    have valid := proof.entry.2.1
    obtain ⟨stable,base⟩ := walk_coverage sub walk.walk valid
      (pre.allOps (Access.allowed proof.member)) walk.ports replay ready
    rw [eq]
    refine ⟨walk.walk.last.same rfl rfl rfl rfl rfl rfl,stable.hidden,stable.jobs,?_⟩
    intro start guard
    have service : Service a ops := ⟨start,pre.allOps guard⟩
    exact ⟨base service,stable.root service (valid.live start)⟩

end Accord.Run.Entry
