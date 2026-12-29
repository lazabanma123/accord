import Lean
import SHITalgebra
import SHITalgebra.Examples
import Accord.Proof.PrefixSafety

open Lean

-- 按声明来源筛选，保留 Lean 自动生成的条目，排除导入的依赖库。
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot != `SHITalgebra then continue
    modules := modules + 1
    for name in data.constNames do
      declarations := declarations + 1
      if let some (.thmInfo _) := env.find? name then
        theorems := theorems + 1
      for ax in (← collectAxioms name) do
        used := used.insert ax
  if theorems == 0 then throwError "No SHITalgebra theorems found"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := used.toList.filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwError "Unexpected axiom dependencies in SHITalgebra: {extra}"
  logInfo m!"SHITalgebra: {modules} modules, {declarations} declarations, {theorems} theorem entries. Axioms: {used.toList}"

-- 两条解释器连接定理属于 Accord，单独报告，不计入上述统计。
#print axioms Accord.Acceptance.runSource_safe
#print axioms Accord.Acceptance.runSource_error_safe
