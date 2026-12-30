import Accord.Proof.ProcedureSound

/-! 在指令的特定出现位置（包括循环第 n 次访问）同时切开实际执行和资源回放。
    不丢弃扣费与弹条件。前者划入该步之前，后者划入实际发生的那一侧。 -/
namespace Accord
open SHITalgebra Projection Run

theorem Projection.Replay.cut {a c : Replay.Cursor} {xs ys ws}
    (ok : Replay.run a (xs ++ ys) = some (c,ws)) :
    ∃ b us vs, Replay.run a xs = some (b,us) ∧ Replay.run b ys = some (c,vs) ∧ ws = us ++ vs := by
  induction xs generalizing a ws with
  | nil => exact ⟨a,[],ws,rfl,ok,rfl⟩
  | cons i xs ih =>
    rw [List.cons_append,Replay.run] at ok
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨b,us,vs,l,r,rfl⟩ := ih tail
    exact ⟨b,Replay.select a i :: us,vs,by simp [Replay.run,step,l],r,rfl⟩

variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {root f g last : Frame}
    {ops pre post : List Op} {op : Op} {ys : List Owner.Instr}

theorem Run.Walk.head (w : Walk ps d sub root f ops g) (eq : ops = op :: post) :
    ∃ m n, Walk ps d sub root f [] m ∧ Route ps d sub m op ∧
      Acceptance.step ps d m op = .ok n ∧ Walk ps d sub root n post g := by
  induction w with
  | nil => contradiction
  | clock h t _ ih =>
    obtain ⟨_,_,silent,rest⟩ := ih eq
    exact ⟨_,_,.clock h t silent,rest⟩
  | test h t _ ih =>
    obtain ⟨_,_,silent,rest⟩ := ih eq
    exact ⟨_,_,.test h t silent,rest⟩
  | one h r s w _ =>
    cases eq
    exact ⟨_,_,.nil h,r,s,w⟩

namespace Acceptance

/-- 一个具体执行位置的前后帧和前后游标。只有 E 的创建槽号可以重选。 -/
structure Site (ps : Array Procedure) (d : Nat) (sub : ChildProof) (root last : Frame)
    (pre : List Op) (op : Op) (post : List Op) (ys : List Owner.Instr)
    (f g : Frame) (a b : Replay.Cursor) : Prop where
  left : Walk ps d sub root root pre f
  route : Route ps d sub f op
  ran : step ps d f op = .ok g
  right : Walk ps d sub root g post last
  ports : op.exactHandoff
  replay : ∃ us vs, Replay.run {} (pre.flatMap Op.effects) = some (a,us) ∧
    Replay.run a op.effects = some (b,vs) ∧
    vs.map Replay.eraseHint = op.effects.map Replay.eraseHint ∧
    us ++ vs <+: ys ∧ Owner.SafeRun us ∧ Owner.SafeRun (us ++ vs)

theorem Paired.locate (h : Paired ps d sub root last ops ys) (atOp : ops = pre ++ op :: post) :
    ∃ f g a b, Site ps d sub root last pre op post ys f g a b := by
  obtain ⟨_,_,_,left,right,_,prefixRun,_,_,safe⟩ := h.split pre (op :: post) atOp
  obtain ⟨f,g,silent,route,ran,tail⟩ := right.head rfl
  have start : Walk ps d sub root root pre f := by simpa using left.append silent
  have cut : ops = (pre ++ [op]) ++ post := by simp [atOp]
  obtain ⟨_,b,_,_,_,_,allRun,sublist,_,full⟩ := h.split _ _ cut
  rw [List.flatMap_append,List.flatMap_singleton] at allRun
  obtain ⟨a,us,vs,x,y,rfl⟩ := Replay.cut allRun
  have first := Prod.mk.inj (Option.some.inj (x.symm.trans prefixRun))
  exact ⟨f,g,a,b,start,route,ran,tail,h.ports op (by simp [atOp]),
    us,vs,x,y,Replay.same_ops y,sublist,first.2.symm ▸ safe,full⟩

end Acceptance
end Accord