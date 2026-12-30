import Accord.IR.FrameInputs
import Accord.IR.CallCheck
import Accord.IR.ReturnControl
import Accord.IR.ReturnCheck
import Accord.IR.ExitPorts

namespace Accord

-- 为最终过程生成证明。包括插入的清理、回调前缀和分配器依赖引起的重排。
-- 证明属于 Prop，执行时不保留另一套计划或检查表。
structure CheckedProcedures where
  items : Array Procedure
  projected : ∀ p ∈ items, p.code.project.check = true
  handoffs : ∀ p ∈ items, p.code.allOps Op.hintsFit = true
  ports : PortScan.audit items = true
  access : ∀ p ∈ items, p.accessOK = true
  calls : ∀ p ∈ items, p.code.allOps (CallCheck.check items) = true
  closures : ∀ p ∈ items, p.code.allOps (CallCheck.closure items) = true
  inputs : ∀ p ∈ items, FrameInputs.check items p = true
  stack : ∀ p ∈ items, CallStack.check p = true
  control : ∀ p ∈ items, ReturnControl.check p = true
  exits : ∀ p ∈ items, ExitPorts.check p = true
  results : ∀ p ∈ items, p.code.allOps (ReturnCheck.check (items.map ReturnCheck.view)) = true

-- 正常路径只做一次 all，失败时再查找需要报告的过程名。
private def certify (ps : Array Procedure) (test : Procedure → Bool) (err : String → String) :
    Check (PLift (ps.all test = true)) :=
  if h : ps.all test then .ok ⟨h⟩
  else .error (err (((ps.find? (fun p => !test p)).map (·.name)).getD "?"))

def checkProcedures (ps : Array Procedure) : Check CheckedProcedures := do
  let ⟨project⟩ ← certify ps (fun p => p.code.project.check)
    (fun n => s!"E: {n} 的最终资源投影未通过检查")
  let ⟨hints⟩ ← certify ps (fun p => p.code.allOps Op.hintsFit)
    (fun n => s!"E: {n} 的交接槽号与资源列不匹配")
  let ⟨ports⟩ ← certify ps (PortScan.checkOne ps)
    (fun n => s!"E: {n} 的实际资源操作与端口不匹配")
  let ⟨access⟩ ← certify ps Procedure.accessOK
    (fun n => s!"ACCESS: {n} 的资源读写或交接超出形参权限")
  let ⟨calls⟩ ← certify ps (fun p => p.code.allOps (CallCheck.check ps))
    (fun n => s!"CALL: {n} 的直接调用目标、参数契约或独占实参不匹配")
  let ⟨closures⟩ ← certify ps (fun p => p.code.allOps (CallCheck.closure ps))
    (fun n => s!"CALL_CLOSURE: {n} 的函数值缺少目标或需要跨帧交接资源")
  let ⟨inputs⟩ ← certify ps (FrameInputs.check ps)
    (fun n => s!"CALL_INPUT: {n} 的默认堆、写回变量、返回列或装入字段未就绪")
  let ⟨stack⟩ ← certify ps CallStack.check
    (fun n => s!"CALL_STACK: {n} 的调用缺少函数值、捕获值或普通值实参")
  let views := ps.map ReturnCheck.view
  let ⟨results⟩ ← certify ps (fun p => p.code.allOps (ReturnCheck.check views))
    (fun n => s!"CALL_RESULT: {n} 调用的过程未在所有出口提供约定的返回列")
  let ⟨exits⟩ ← certify ps ExitPorts.check
    (fun n => s!"CALL_PORT: {n} 的共享堆、形参或返回对象未满足归还约定")
  let ⟨control⟩ ← certify ps ReturnControl.check
    (fun n => s!"CALL_EXIT: {n} 未保证到达返回出口、提供结果并清空值栈")
  return ⟨ps,Array.all_eq_true_iff_forall_mem.mp project,Array.all_eq_true_iff_forall_mem.mp hints,
    ports,Array.all_eq_true_iff_forall_mem.mp access,Array.all_eq_true_iff_forall_mem.mp calls,
    Array.all_eq_true_iff_forall_mem.mp closures,
    Array.all_eq_true_iff_forall_mem.mp inputs,Array.all_eq_true_iff_forall_mem.mp stack,
    Array.all_eq_true_iff_forall_mem.mp control,Array.all_eq_true_iff_forall_mem.mp exits,
    Array.all_eq_true_iff_forall_mem.mp results⟩

end Accord
