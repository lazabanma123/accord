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
      -- 重建时令解释器选择空槽，让反例只破坏任务义务。
      [op,.mem (.free i) label,.push 40,.fresh i hint label]
  | op => [op]

private def change (damage : Damage) : Code → Code
  | .block ops => .block (ops.flatMap (inject damage))
  | .seq a b => .seq (change damage a) (change damage b)
  | c => c

private def inputName : Code → Option Nat
  | .block ops => ops.findSome? fun
    | .invoke t [(.shared,x)] .. => if t.text == "launch" then some x else none
    | _ => none
  | .seq a b => inputName a <|> inputName b
  | _ => none

-- 使用真实的两层转交。把写入放到归还之后、等待之前，避开前端的借读诊断。
private def premature (x : Nat) : Code → Code
  | .block ops => .block (ops.flatMap fun op =>
    match op with
    | .invoke t .. => if t.text == "forward" then [op,.push 9,.mem (.write x 0) "early"] else [op]
    | _ => [op])
  | .seq a b => .seq (premature x a) (premature x b)
  | c => c

private def rejected (ps : Array Procedure) : IO Unit := do
  let .error msg := ResourceCheck.certify ps | throw (IO.userError "任务冲突通过整表复核")
  unless msg.startsWith "RESOURCE_TASK: main" do throw (IO.userError msg)

private def relay : IO Unit := do
  let src ← SourceText.load "Tests/fixtures/task-forward.ac"
  let program ← IO.ofExcept (checkProgram src (grants := ["Thread"]))
  let ps := program.code.items
  let out ← IO.ofExcept (program.run true)
  unless out.value == 42 && out.events.countP (·.startsWith "Join") == 1 do
    throw (IO.userError s!"转交后未能正确等待 {out.events}")
  let some p := ps.find? (·.name == "main") | throw (IO.userError "缺少主过程")
  let some x := inputName p.code | throw (IO.userError "缺少借读参数")
  let bad := ps.map fun q => if q.name == "main" then {q with code := premature x q.code} else q
  let _ ← IO.ofExcept (checkProcedures bad)
  if TaskSafety.check bad then throw (IO.userError "转交时丢失借读义务")
  rejected bad
  let .error err := interpret bad true 1000000 none ["Thread"] | throw (IO.userError "提前写入未被发现")
  unless err == "TASK_BUSY: early" do throw (IO.userError err)
  let table := TaskSafety.infer ps
  if ps.all (TaskSafety.validate {table with rows := table.rows.filter (·.1 != "forward")}) then
    throw (IO.userError "缺少转交摘要时仍允许交接")

def main : IO Unit := do
  relay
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
    rejected bad
    let .error err := interpret bad true 1000000 none ["Thread"]
      | throw (IO.userError s!"{repr damage} 没有触发解释器错误")
    let expected := match damage with
      | .launch => "TASK: 重复启动"
      | .discard => "TASK: 任务尚未等待"
      | _ => "TASK_BUSY: early"
    unless err == expected do throw (IO.userError s!"{repr damage} {err}")
  IO.println "TaskSafety: two readers, nested forwarding, three forged summaries and six premature operations checked"
