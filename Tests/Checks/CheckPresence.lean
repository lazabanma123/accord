import Accord.Interpreter

/-! 对照空字段记录、任务输入与移交目标。端口不等于物理绑定，
    只有字段上的 free/create 也不能证明外层容器存在。 -/
open Accord

private def layout : CellLayout := {size := 1,alignment := 1}

private def mainIR (ops : List Op) : Array Procedure :=
  #[⟨"main",0,[],[],none,.seq (.block (ops ++ [.push 42,.ret])) (.exit .returned),#[],[],{}⟩]

private def rejected (ops : List Op) (diagnostic raw : String) : Bool := Id.run do
  let ps := mainIR ops
  unless (checkProcedures ps).isOk && (ExitPorts.main ps).isOk do return false
  let .error original := interpret ps false 1000 none | return false
  let .error checked := ResourceCheck.certify ps | return false
  return original.startsWith raw && checked.startsWith diagnostic

private def missing : List (List Op) :=
  [[.seal 9 []], [.openCell 9 [] []], [.push 64,.elements (.get 9 1 2) layout,.drop],
   [.launch 9 none]]

#guard missing.all fun ops => rejected ops "RESOURCE_PRESENCE: main" "TASK: 任务或输入未绑定"

private def heap : List Op := [.push 0,.mem (.create 0 0 0) "heap"]
private def parent := heap ++ [.push 7,.fresh 1 1 "box"]
private def finish : List Op := [.mem (.free 1) "box",.mem (.free 0) "heap"]

#guard rejected (parent ++ [.seal 1 [(1,.cell .i32)],.mem (.free 0) "heap"])
  "RESOURCE_PRESENCE: main" "RESOURCE: 所有权环"
#guard rejected (parent ++ [.launch 1 (some 9)] ++ finish)
  "RESOURCE_PRESENCE: main" "TASK: 任务或输入未绑定"

-- 不读取的目标列可以没有绑定。真正的容器仍需存在。
private def emptyBox := mainIR (parent ++ [.seal 1 [],.openCell 1 [] []] ++ finish)
#guard (ResourceCheck.certify emptyBox).isOk
#guard (interpret emptyBox false 1000 none).isOk

#guard [Op.elements (.relocate 1 1) layout,.elements (.take 1 1 (.cell .i32) 1) layout,
  .elements (.append 1 1 (.cell .i32)) layout,.launch 1 (some 1),.seal 0 [],
  .openCell 1 [(1,.cell .i32)] [1]].all fun op => !Presence.valid op

def main : IO Unit := IO.println "presence: empty box, unbound roots, task source and overlapping transfer OK"
