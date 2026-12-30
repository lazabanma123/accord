import Accord.Proof.FrameWalk
import Accord.Proof.Handoff

/-! 同一次执行的计算路径、实际帧和 E 回放。子调用在自己的入口上重新起证，
    父帧只在交接成功后才把调用记入已完成前缀。 -/
namespace Accord
open SHITalgebra Projection Run

theorem ExecutionPath.asPrefix {p ops d} (path : ExecutionPath p ops d) : ExecutionPrefix p ops := by
  induction path with
  | block => exact .block (by simp)
  | exit => exact .exit
  | next x _ _ ih => exact .next x ih
  | skip _ ih => exact .first ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | done => exact .test (by simp)
  | stop _ ih | ret _ ih => exact .body ih
  | again d x _ _ ih => exact .again d x ih

namespace Acceptance

/-- 在同一条实际路径的任意指令边界截断。前半段有对应的实际中间帧和
    资源回放前缀，后半段仍从这个中间帧继续。一个 Op 可以投影成多条指令。 -/
structure Paired (ps : Array Procedure) (depth : Nat) (sub : ChildProof) (s last : Frame)
    (ops : List Op) (ys : List Owner.Instr) : Prop where
  walk : Walk ps depth sub s s ops last
  ports : ∀ op ∈ ops, op.exactHandoff
  split : ∀ pre post, ops = pre ++ post →
    ∃ mid d zs, Walk ps depth sub s s pre mid ∧ Walk ps depth sub s mid post last ∧
      Tracked s mid ∧ Replay.run {} (pre.flatMap Op.effects) = some (d,zs) ∧
      zs <+: ys ∧ zs.map Replay.eraseHint = (pre.flatMap Op.effects).map Replay.eraseHint ∧
      Owner.SafeRun zs

variable {code : CheckedProcedures} {depth : Nat} {sub : ChildProof}
  {s last : Frame} {p : Procedure} {xs : List Op} {ys : List Owner.Instr}

private theorem pair {d} (member : p ∈ code.items) (pre : ExecutionPrefix p.code xs)
    (w : Walk code.items depth sub s s xs last)
    (replay : Replay.run {} (xs.flatMap Op.effects) = some (d,ys))
    (safe : ∀ zs, zs <+: ys → Owner.SafeRun zs) :
    Paired code.items depth sub s last xs ys := by
  refine ⟨w,CheckedProcedures.handoff_prefix member pre,?_⟩
  intro front tail eq
  obtain ⟨m,u,v⟩ := w.split eq
  rw [eq,List.flatMap_append] at replay
  obtain ⟨b,zs,hit,sublist⟩ := Replay.run_prefix replay (List.prefix_append _ _)
  exact ⟨m,b,zs,u,v,u.last,hit,sublist,Replay.same_ops hit,safe zs sublist⟩

/-- 成功时资源路径闭合，解释器的最终帧由实际最后一帧填上出口字段得到。
    闭合指本帧义务已经交接，允许实际子帧携带有主的返回对象。 -/
def Normal (ps : Array Procedure) (depth : Nat) (sub : ChildProof)
    (p : Procedure) (s t : Frame) : Prop :=
  ∃ last ops d ys,
    Drive.run tick popCond (step ps depth) s.exec.fuel p.code s = .ok (last,t.exit) ∧
    t = {last with exit := t.exit} ∧
    Drive.Trace tick popCond (step ps depth) p.code s last ops t.exit ∧
    ExecutionPath p.code ops t.exit ∧
    Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
    (E.check [] (.part (.core (.block ys)))).isSome = true ∧
    Owner.ClosedRun ys ∧ (∀ zs, zs <+: ys → Owner.SafeRun zs) ∧
    Paired ps depth sub s last ops ys ∧ Tracked s t

def Aborted (ps : Array Procedure) (depth : Nat) (sub : ChildProof)
    (p : Procedure) (s : Frame) (err : String) : Prop :=
  ∃ last ops d ys,
    Drive.Failure tick popCond (step ps depth) true s.exec.fuel p.code s ops err ∧
    ExecutionPrefix p.code ops ∧
    Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
    (∀ zs, zs <+: ys → Owner.SafeRun zs) ∧
    Paired ps depth sub s last ops ys ∧ Stop ps depth sub s last p.code ops err

/-- n 为包含当前层在内的剩余调用深度。第 128 层仍有一份本层证明，
    此时调用指令只能失败或保存部分应用，不能使用空的子证明。 -/
def Sound (code : CheckedProcedures) : Nat → Nat → ChildProof
  | 0, _, _, _ => False
  | n+1, d, p, s =>
    p ∈ code.items ∧ Tracked s s ∧
    match executeCode code.items d p.code s with
    | .ok t => Normal code.items d (Sound code n (d+1)) p s t
    | .error e => Aborted code.items d (Sound code n (d+1)) p s e

theorem procedure_sound (member : p ∈ code.items) (start : Tracked s s)
    (room : depth ≤ 128) :
    Sound code (129-depth) depth p s ∧ Keeps s (executeCode code.items depth p.code s) := by
  generalize budget : 129-depth = n
  induction n generalizing depth p s with
  | zero => omega
  | succ n ih =>
    have next : Route.Children code.items depth (Sound code n (depth+1)) :=
      fun _ mem enough _ hs => ih mem hs (by omega) (by omega)
    rw [Sound]
    cases ran : executeCode code.items depth p.code s with
    | ok t =>
      obtain ⟨last,ops,d,ys,hit,eq,trace,path,replay,_,pass,closed,allSafe⟩ :=
        executeCode_safe (code := code) member ran
      have w := Walk.trace next start trace
      have tracked : Tracked s t := by rw [eq]; exact w.last.same rfl rfl rfl rfl rfl rfl
      exact ⟨⟨member,start,last,ops,d,ys,hit,eq,trace,path,replay,pass,closed,allSafe,
        pair member path.asPrefix w replay allSafe,tracked⟩,fun _ h => by cases h; exact tracked⟩
    | error err =>
      obtain ⟨ops,d,ys,cut,_,pre,replay,_,_,allSafe⟩ :=
        executeCode_error_safe (code := code) member room ran
      obtain ⟨_,scan⟩ := Option.isSome_iff_exists.mp (code.stack p member)
      obtain ⟨last,w,stop⟩ := Walk.failure next start cut (Nat.zero_le _) scan
      exact ⟨⟨member,start,last,ops,d,ys,cut,pre,replay,allSafe,
        pair member pre w replay allSafe,stop⟩,fun _ h => by contradiction⟩

end Acceptance
end Accord
