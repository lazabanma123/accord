import Accord.IR.OperandSafetyCalls
import Accord.IR.TaskSafety

/-! 只复核将实际执行的整份过程表。候选表留在静态检查中，交给
    Executable 的证明不保存表，也不改变解释器与 C 后端的指令。 -/
namespace Accord.ResourceCheck

/-- 0 是默认堆，创建和释放它不计入额度。投影中的 create/free 还能表示
    移入和移出，不能据此把普通对象改成免计费的根，反向也一样。 -/
def reserved : Op → Bool
  | .seal _ fields | .openCell _ fields _ => !(ResultPorts.owners fields).contains 0
  | .elements (.append _ x ty) _ | .elements (.take _ x ty _) _ => !ty.resource || x != 0
  | op@(.invoke ..) => Lower.respects [] [0] op
  | .mem (.move x y) _ => x != 0 && y != 0
  | _ => true

structure Certified (ps : Array Procedure) : Prop where
  active : Active.check ps
  clear : ∀ p ∈ ps, (Active.report (Active.infer ps) p).unresolved = []
  operands : OperandSafety.Calls.check ps
  tasks : TaskSafety.check ps
  roots : ∀ p ∈ ps, p.code.allOps reserved
  present : ∀ p ∈ ps, Presence.checkOne ps p

private def failed (ps : Array Procedure) (accept : Procedure → Bool) :=
  ((ps.find? fun p => !accept p).map (·.name)).getD "?"

-- 只在报错时查找具体的过程和出错的资源名。
private def accesses (ps : Array Procedure) (table : Active.Table) : String :=
  match ps.find? (fun p => !(Active.report table p).unresolved.isEmpty) with
  | some p =>
    let names := (Active.report table p).unresolved.eraseDups
    s!"RESOURCE_INACTIVE: {p.name} 未能排除对未激活资源列 {names} 的读写"
  | none => "RESOURCE_INACTIVE: 未能排除对未激活资源列的读写"

private def operandError (ps : Array Procedure) (t : OperandSafety.Calls.Table) : String :=
  open OperandSafety.Calls in
    let ok := fun p => (sites ps t p).all fun (s,op) => need s op
    if ps.all ok then "RESOURCE_INPUT: 整槽操作的字段或跨调用操作数缺少有效来源"
    else s!"RESOURCE_INPUT: {failed ps ok} 未能保证整槽操作的标量或固定槽条件"

private def confirm (ok : Bool) (why : Unit → String) : Check (PLift (ok = true)) :=
  if pass : ok then .ok ⟨pass⟩ else .error (why ())

def certify (ps : Array Procedure) : Check (PLift (Certified ps)) := do
  let keeps := fun (p : Procedure) => p.code.allOps reserved
  let ⟨r⟩ ← confirm (ps.all keeps) fun _ =>
    s!"RESOURCE_ROOT: {failed ps keeps} 不能用默认堆的 0 号名字移交对象"
  let ⟨m⟩ ← confirm (ps.all (Presence.checkOne ps)) fun _ =>
    s!"RESOURCE_PRESENCE: {failed ps (Presence.checkOne ps)} 的资源列未绑定、缺少独占权限或与移交对象重叠"
  let table := Active.infer ps
  let ⟨a⟩ ← confirm (ps.all (Active.checkOne ps table)) fun _ =>
    s!"RESOURCE_RETURN: {failed ps (Active.checkOne ps table)} 未能保证资源实参、写回或返回列始终有效"
  let ⟨u⟩ ← confirm (ps.all fun p => (Active.report table p).unresolved.isEmpty)
    (fun _ => accesses ps table)
  let t := OperandSafety.Calls.guess ps
  let ⟨b⟩ ← confirm (OperandSafety.Calls.valid ps t) (fun _ => operandError ps t)
  let jobs := TaskSafety.infer ps
  let ⟨c⟩ ← confirm (ps.all (TaskSafety.validate jobs)) fun _ =>
    s!"RESOURCE_TASK: {failed ps (TaskSafety.validate jobs)} 未能保证任务等待和输入的借读期限"
  return ⟨⟨a,fun p mem => List.isEmpty_iff.mp (Array.all_eq_true_iff_forall_mem.mp u p mem),
    b,c,Array.all_eq_true_iff_forall_mem.mp r,Array.all_eq_true_iff_forall_mem.mp m⟩⟩

end Accord.ResourceCheck
