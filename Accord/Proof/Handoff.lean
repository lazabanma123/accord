import Accord.IR.Plan
import Accord.Proof.ExecutionPath

/-! 在已检查过程的任意执行前缀里，交接指令不得遗漏接收列或改变列顺序。
    这里比较当前帧的名字。进入容器的对象仍然存在，移出本帧不表示物理释放。 -/
namespace Accord
open SHITalgebra

theorem ExecutionPath.allOps {p ops d} {ok : Op → Bool} (path : ExecutionPath p ops d)
    (all : p.allOps ok) : ops.all ok := by
  induction path <;> simp only [Control.allOps, List.all_append, Bool.and_eq_true] at * <;> grind

private theorem names {ids slots : List Nat} (fit : ids.length = slots.length) :
    (ResultPorts.creates ids slots).map Projection.Replay.eraseHint =
      ids.map (fun x => Owner.Instr.create x 0 0) := by
  induction ids generalizing slots with
  | nil => rfl
  | cons x xs ih =>
    cases slots with
    | nil => simp at fit
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at fit
      exact congrArg (List.cons (.create x 0 0)) (ih fit)

theorem ResultPorts.owners_eq (fields : List (Nat × Ty)) :
    ResultPorts.owners fields = (fields.filter (·.2.resource)).map Prod.fst := by
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨id,ty⟩ := f
    unfold ResultPorts.owners at *
    cases h : ty.resource <;> simp [h,ih]

-- 独立列出交接的目标。普通列不消耗槽号，调用的移出必须在结果接收之前。
def Op.exactHandoff (op : Op) : Prop :=
  let effects := op.effects.map Projection.Replay.eraseHint
  match op with
  | .invoke _ args target fields _ =>
    effects = (args.filterMap Passing.effect).map Projection.Replay.eraseHint ++
      (target.toList ++ ((fields.getD []).filter (·.2.resource)).map Prod.fst).map (fun x => .create x 0 0)
  | .seal _ fields => effects = ((fields.filter (·.2.resource)).map Prod.fst).map Owner.Instr.free
  | .openCell _ fields _ => effects = ((fields.filter (·.2.resource)).map Prod.fst).map (fun x => .create x 0 0)
  | .elements (.append _ x ty) _ => effects = if ty.resource then [.free x] else []
  | .elements (.take _ x ty _) _ => effects = if ty.resource then [.create x 0 0] else []
  | _ => True

private theorem exactOfFit (op : Op) (fit : op.hintsFit) : op.exactHandoff := by
  cases op with
  | invoke =>
    simp only [Op.hintsFit, beq_iff_eq] at fit
    simp only [Op.exactHandoff, Op.effects, List.map_append, names fit]
    simp only [ResultPorts.targets,ResultPorts.owners_eq,List.map_append]
  | openCell =>
    simp only [Op.hintsFit, beq_iff_eq] at fit
    simpa only [Op.exactHandoff, Op.effects, ResultPorts.owners_eq] using names fit
  | «seal» => simp [Op.exactHandoff, Op.effects, ResultPorts.owners_eq, Function.comp_def, Projection.Replay.eraseHint]
  | elements action =>
    cases action <;> simp [Op.exactHandoff, Op.effects] <;> split <;> rfl
  | _ => trivial

theorem ExecutionPrefix.allOps {p ops} {ok : Op → Bool} (pre : ExecutionPrefix p ops)
    (all : p.allOps ok) : ∀ op ∈ ops, ok op := by
  obtain ⟨tail,d,path⟩ := pre.extend
  intro op mem
  exact List.all_eq_true.mp (path.allOps all) op (List.mem_append_left _ mem)

theorem CheckedProcedures.handoff_prefix {code : CheckedProcedures} {p ops}
    (member : p ∈ code.items) (pre : ExecutionPrefix p.code ops) :
    ∀ op ∈ ops, op.exactHandoff := by
  exact fun op mem => exactOfFit op (pre.allOps (code.handoffs p member) op mem)

end Accord
