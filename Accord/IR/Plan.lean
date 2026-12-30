import Accord.IR.PortScan

namespace Accord

-- 为最终过程生成证明。包括插入的清理、回调前缀和分配器依赖引起的重排。
-- 证明属于 Prop，执行时不保留另一套计划或检查表。
structure CheckedProcedures where
  items : Array Procedure
  projected : ∀ p ∈ items, p.code.project.check = true
  handoffs : ∀ p ∈ items, p.code.allOps Op.hintsFit = true
  ports : PortScan.audit items = true

def checkProcedures (ps : Array Procedure) : Check CheckedProcedures := do
  if h : ps.all (fun p => p.code.project.check) then
    if hints : ps.all (fun p => p.code.allOps Op.hintsFit) then
      if ports : PortScan.audit ps then
        return ⟨ps,Array.all_eq_true_iff_forall_mem.mp h,Array.all_eq_true_iff_forall_mem.mp hints,ports⟩
      let name := (ps.find? (fun p => !PortScan.checkOne ps p)).map (·.name) |>.getD "?"
      throw s!"E: {name} 的入口资源与调用端口不匹配"
    let name := (ps.find? (fun p => !p.code.allOps Op.hintsFit)).map (·.name) |>.getD "?"
    throw s!"E: {name} 的交接槽号与资源列不匹配"
  let name := (ps.find? (fun p => !p.code.project.check)).map (·.name) |>.getD "?"
  throw s!"E: {name} 的最终资源投影未通过检查"

end Accord
