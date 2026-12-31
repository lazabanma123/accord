import Accord.Interpreter
import Accord.Source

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

-- 空投影也可能缺少普通字段。保持控制流和目标不变，单独切换初始化。
private def scalarInput (op : List Op) : Bool := Id.run do
  let bad := mainIR (parent ++ op ++ finish)
  let .error raw := interpret bad false 1000 none | return false
  let .error msg := checkProcedures bad | return false
  let good := mainIR (parent ++ [.push 7,.set 9] ++ op ++ finish)
  let .ok result := interpret good false 1000 none | return false
  return raw == "RESOURCE: 缺少字段值" && msg.startsWith "CALL_INPUT: main" &&
    (checkProcedures good).isOk && (ResourceCheck.certify good).isOk && result.value == 42

#guard scalarInput [.seal 1 [(9,.i32)]]
#guard scalarInput [.push 64,.elements (.append 1 9 .i32) layout,.drop]

private def vacantParent (op : Op) := heap ++ [.vacant 1 1,op] ++ finish
#guard [Op.seal 1 [],.openCell 1 [] [],.launch 1 none].all fun op =>
  rejected (vacantParent op) "RESOURCE_INACTIVE: main" "TASK: 任务或输入未绑定"

-- 同一棵树有空列和普通值。只弹出追加的资源不会越过普通值。
-- 若先弹走普通值、交换尾部和空列，或直接追加空列，再读出的就会是占位。
private def envelope (pre : List Op) : List Op :=
  parent ++ [.vacant 2 2, .push 1,.set 5, .seal 1 [(2,.cell .i32),(5,.i32)]] ++ pre ++
    [.push 256,.elements (.take 1 4 (.cell .i32) 2) layout,.drop,
     .mem (.read 4) "value",.drop,.mem (.free 4) "value"] ++ finish

private def attach : List Op := [.push 7,.fresh 3 2 "value",.push 256,
  .elements (.append 1 3 (.cell .i32)) layout,.drop]
private def eraseEnd : List Op := [.push 256,.elements (.take 1 6 .i32 0) layout,.drop]
private def reorderEnd : List Op := [.push 0,.set 8,.push 256,.elements (.swapLast 1 8) layout,.drop]
private def appendGap : List Op := [.vacant 3 2,.push 256,.elements (.append 1 3 (.cell .i32)) layout,.drop]

private def nested := mainIR (envelope attach)
#guard (checkProcedures nested).isOk && (ExitPorts.main nested).isOk
#guard (Active.infer nested).rule == some .barrier
#guard (ResourceCheck.certify nested).isOk
#guard match interpret nested false 1000 (some 2) with
  | .ok out => out.value == 42
  | _ => false

#guard [eraseEnd,reorderEnd,appendGap].all fun ops =>
  rejected (envelope ops) "RESOURCE_INACTIVE: main" "RESOURCE: 无法执行"

private def attachChild (op : Op) (setup : List Op := [.push 7,.fresh 2 2 "child"]) :=
  parent ++ setup ++ [op,.mem (.free 2) "child"] ++ finish
private def link : Op := .storage (.child 2 1)

#guard rejected (parent ++ [.storage (.child 9 1)] ++ finish) "RESOURCE_PRESENCE" "ARENA: 子块未绑定"
#guard rejected (parent ++ [.storage (.child 1 9)] ++ finish) "RESOURCE_PRESENCE" "ARENA: 分配器未绑定"
#guard rejected (attachChild link [.vacant 2 2]) "RESOURCE_INACTIVE" "ARENA: 子块未绑定"
#guard rejected (attachChild (.storage (.child 1 2)) [.vacant 2 2]) "RESOURCE_INACTIVE" "ARENA: 分配器未绑定"
#guard !Presence.childOwner [.shared] (.storage (.child 1 2))
#guard !Presence.childOwner [] (.storage (.child 2 2))
#guard Presence.childOwner [.shared] link

private def arenaChild := mainIR (attachChild link)
#guard (checkProcedures arenaChild).isOk && (ExitPorts.main arenaChild).isOk
#guard (ResourceCheck.certify arenaChild).isOk
#guard match interpret arenaChild true 1000 (some 2) with
  | .ok out => out.value == 42 && out.events.contains "Depend slot=2 parent=1"
  | _ => false

-- 非活动分支需要一项真实的名字责任，不能用不存在的名字伪造空列。
#guard rejected [.inactive [9]] "RESOURCE_PRESENCE" "MATCH: 非活动分支含有效资源"

private def inactiveVacant := mainIR (vacantParent (.inactive [1]))
private def inactiveLive := mainIR (parent ++ [.inactive [1]] ++ finish)
#guard (ResourceCheck.certify inactiveVacant).isOk && (interpret inactiveVacant false 1000 none).isOk
#guard (ResourceCheck.certify inactiveLive).isOk
#guard match interpret inactiveLive false 1000 none with
  | .error msg => msg == "MATCH: 非活动分支含有效资源"
  | _ => false

-- 分组只能提出候选。直接调用双方必须使用相同规则，动态入口不能
-- 私换存储规则，孤立过程也仍然复核自身。
private def tk : Token := {text := "other",line := 1,col := 1}

private def splitTable : Active.Table :=
  {bound := none, profiles := [("main",⟨none,none⟩),("other",⟨some 0,none⟩)]}

private def boundary (ops : List Op) (rev : Bool := false) (t := splitTable) : Bool :=
  let p : Procedure := ⟨"main",0,[],[],none,.block (if rev then [] else ops),#[],[],{}⟩
  let q : Procedure := {p with name := "other", code := .block (if rev then ops else [])}
  let ps := #[p,q]
  ps.all (Active.checkOne ps t)

#guard boundary []
#guard !boundary [.invoke tk [] none none []]
#guard !boundary [.invoke {tk with text := "main"} [] none none []] true
#guard !boundary [.function "other" 0]
#guard !boundary [.worker tk "other"]
#guard !boundary [] false {splitTable with profiles := splitTable.profiles.take 1}

-- 另一组里的空槽读取仍会阻止交付。
private def isolated :=
  (mainIR (parent ++ [.push 64,.elements (.get 1 9 10) layout,.drop] ++ finish)).push
    ⟨"other",0,[],[],none,.block (vacantParent (.seal 1 [])),#[],[],{}⟩

#guard !(Active.infer isolated).profiles.isEmpty
#guard match ResourceCheck.certify isolated with
  | .error msg => msg.startsWith "RESOURCE_INACTIVE: other"
  | _ => false

-- 仅把末节点上“没有后继”的标签改成“有后继”，不改载荷和投影。
private def mutate : Code → Code
  | .block ops => .block (ops.map fun | .push 1 => .push 0 | op => op)
  | .seq x y => .seq (mutate x) (mutate y)
  | c => c
def main : IO Unit := do
  let src ← SourceText.load "examples/owned-list.ac"
  let p ← IO.ofExcept (checkProgram src)
  let ps := p.code.items
  let t := Active.infer ps
  unless t.bound == some 3 && t.tag == some 1 &&
      !(ps.all (Active.validate {t with rule := some (.marker 0)})) do
    throw (IO.userError "未验证内嵌标签")
  let out ← IO.ofExcept (p.run true 1000)
  unless out.value == 42 do throw (IO.userError "递归链表结果错误")
  let bad := ps.map fun q => if q.name == "main" then {q with code := mutate q.code} else q
  unless (checkProcedures bad).isOk && (ExitPorts.main bad).isOk do
    throw (IO.userError "没有单独覆盖活跃性检查")
  let .error raw := interpret bad false 1000 none | throw (IO.userError "未触发空列访问")
  let .error msg := ResourceCheck.certify bad | throw (IO.userError "未发现未激活列")
  unless raw.startsWith "TASK: 任务或输入未绑定" && msg.startsWith "RESOURCE_INACTIVE: sum" do
    throw (IO.userError s!"{raw} / {msg}")
  let control ← IO.ofExcept (checkProgram (← SourceText.load "examples/control-flow.ac"))
  let result ← IO.ofExcept (control.run true 1000000)
  unless result.value == 42 do throw (IO.userError "循环回边丢失有效资源")
  IO.println "presence: physical roots, packed scalars, vacant input, recursive tag, protected tail, call groups, child dependency, inactive, task, loop back edge OK"
