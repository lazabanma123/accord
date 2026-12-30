import Accord.Interpreter
import Accord.Source
import Accord.Proof.TaskSafety

/-! 对真实降解后的跨过程任务借读做变异测试。
    运行 lake env lean --run Tests/Checks/CheckTaskSafety.lean。 -/
open Accord

private inductive Damage where
  | overwrite | move | release | discard | launch
  deriving Repr, BEq

-- 只在 launch 的调用者中插入操作。名字来自传参和接收列，不固定分配序号。
private def inject (damage : Damage) : Op → List Op
  | op@(.invoke t [(.shared,x)] (some h) _ slots) =>
    if t.text != "launch" then [op] else
    let label := "early"
    let fresh := max x h + 1
    match damage with
    | .launch => [op,.launch h (some x)]
    | .overwrite => [op,.push 40,.mem (.write x 0) label]
    | .move => [op,.mem (.move x fresh) label,.mem (.move fresh x) label]
    | .release | .discard =>
      let i := if damage == .discard then h else x
      let hint := if damage == .discard then slots.headD h else x
      [op,.mem (.free i) label,.push 40,.mem (.create i hint 0) label]
  | op => [op]

private def change (damage : Damage) : Code → Code
  | .block ops => .block (ops.flatMap (inject damage))
  | .seq a b => .seq (change damage a) (change damage b)
  | c => c

def main : IO Unit := do
  let src ← SourceText.load "examples/tasks.ac"
  let program ← IO.ofExcept (checkProgram src (grants := ["Thread"]))
  let ps := program.code.items
  let out ← IO.ofExcept (program.run true)
  unless TaskSafety.check ps && out.value == 42 &&
      out.events.countP (·.startsWith "Start") == 2 && out.events.countP (·.startsWith "Join") == 2 do
    throw (IO.userError s!"缺少双重借读或等待 {out.events}")

  -- 漏掉 launch 的返回义务或 result 的接收义务都不能通过复核。
  let table := TaskSafety.infer ps
  if ps.all (TaskSafety.validate {table with rows := table.rows.filter (·.1 != "launch")}) ||
      ps.all (TaskSafety.validate {table with consumers := table.consumers.erase "result"}) then
    throw (IO.userError "遗漏任务的摘要通过了复核")

  for damage in [Damage.overwrite,.move,.release,.discard,.launch] do
    let bad := ps.map fun p => if p.name == "main" then {p with code := change damage p.code} else p
    if TaskSafety.check bad then throw (IO.userError s!"{repr damage} 未被拒绝")
    let _ ← IO.ofExcept (checkProcedures bad)
    let .error err := interpret bad true 1000000 none ["Thread"]
      | throw (IO.userError s!"{repr damage} 没有触发解释器错误")
    let expected := match damage with
      | .launch => "TASK: 重复启动"
      | .discard => "TASK: 任务尚未等待"
      | _ => "TASK_BUSY: early"
    unless err == expected do throw (IO.userError s!"{repr damage} {err}")
  IO.println "TaskSafety: two readers, two forged summaries and five premature operations checked"
