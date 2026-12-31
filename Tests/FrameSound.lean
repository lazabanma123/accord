import Accord.Proof.AccessProjection

/-! 对跨帧证明的前提逐个构造可区分样例。手工帧不要求可由源码生成。 -/
namespace Accord.Tests.FrameSound
open Run

-- 2 和 7 是不同名字，但同指槽 3。两次访问之间还隔着普通值、写回、未激活列等。
private def caller : Frame :=
  {exec := ⟨some 0,10,none,none,none⟩
   env := fun x => if x == 0 then some 0 else if x == 2 || x == 7 then some 3
     else if x == 4 then some 4 else if x == 5 then some 5 else none
   heap.data := fun x => if [0,3,4,5].contains x then some 21 else none
   stack := [.scalar 1]
   vars := ({} : Std.HashMap Nat Value).insert 8 (.scalar 9)
   vacant := [6], width := 8}

private def mixed (l r : Passing) :=
  enter caller [(l,2),(.value,0),(.update,8),(.owned,4),(.taken,5),(.owned,6),(r,7)] true

#guard match mixed .shared .shared with
  | .ok (c,b) => c.stack.isEmpty && b.env 1 == some 3 && b.env 7 == some 3 &&
      b.env 4 == some 4 && b.env 5 == some 5 && b.vacant == [6] && b.env 6 == none
  | _ => false

private def alias (l r : Passing) : Bool :=
  match mixed l r with
  | .error e => e.startsWith "ALIAS:"
  | _ => false

#guard [Passing.taken,.owned].all fun m => alias m .shared && alias .shared m && alias m m

-- 相同数据和地址不足以归还共享参数。实际清理又重建的记录必须挡住返回。
private def restoreShared (release : Bool) :=
  let child : Frame := {caller with
    env := fun x => if x == 0 then some 0 else if x == 1 then some 3 else none
    released := if release then ({} : Std.HashSet Nat).insert 3 else {}
    heap.epoch := fun i => if release && i == 3 then 1 else 0
    stack := [],vacant := [],exit := some .returned,result := some (.scalar 0)}
  leave caller child [(.shared,2)] none none none

#guard (restoreShared false).toOption.isSome
#guard match restoreShared true with
  | .error e => e.startsWith "RESOURCE:"
  | _ => false

-- 非对象字段、占位均不占配额。耗尽最后一步后仍须收完工作表。
private def cascade (fuel : Nat) :=
  let tree := #[Stored.owned 7 [.vacant,.owned 8 [],.value (.scalar 0)],.owned 9 []]
  let f : Frame := {caller with
    exec := ⟨some 0,fuel,some #[],none,none⟩
    trees := ({} : Std.HashMap Nat (Array Stored)).insert 3 tree}
  releaseChildren f 2 "xs"

#guard match cascade 3 with
  | .ok f => f.exec.remaining == some 3 && f.exec.fuel == 0 && f.heap.data 3 == some 21 &&
    f.trees.isEmpty && f.exec.events == some #["F xs child depth=2","F xs child depth=1","F xs child depth=1"]
  | _ => false
#guard match cascade 2 with
  | .error e => e.startsWith "LIMIT:"
  | _ => false

-- 单独核对执行器的前提。任务占用的是槽，句柄换名不等于等待完成。
private def waiting : Frame :=
  {exec := ⟨some 0,8,none,none,none⟩
   env := fun x => if x == 1 then some 4 else if x == 2 then some 6 else none
   heap.data := fun s => if s == 4 || s == 6 then some 7 else none
   pending := [(4,some 6)], vacant := [3], width := 7, stack := [.scalar 7]}

private def failing (f : Frame) (op : Op) (message : String) : Bool :=
  match Acceptance.step #[] 1 f op with
  | .error e => e.startsWith message
  | _ => false

#guard match Acceptance.step #[] 1 waiting (.mem (.move 1 8) "handle") with
  | .ok next => next.env 8 == some 4 && next.env 1 == none && next.pending == waiting.pending &&
      failing next (.mem (.free 8) "handle") "TASK:"
  | _ => false
#guard failing waiting (.mem (.move 2 8) "input") "TASK_BUSY:"
#guard failing waiting (.mem (.write 2 0) "input") "TASK_BUSY:"
#guard failing waiting (.mem (.free 2) "input") "TASK_BUSY:"
#guard (Acceptance.step #[] 1 waiting (.mem (.read 2) "input")).toOption.isSome

-- 同一个零配额帧上，复制占位只留下另一个占位。复制活对象需要新槽。
#guard match Acceptance.step #[] 1 waiting (.duplicate 3 8 8 "empty" "copy") with
  | .ok g => g.vacant.contains 8 && g.env 8 == none && g.exec.remaining == some 0
  | _ => false
#guard failing waiting (.duplicate 2 8 8 "input" "copy") "OOM:"
#guard failing waiting (.fresh 8 6 "x") "OOM:"

private def room : Frame := {waiting with exec.remaining := some 1}
#guard failing room (.mem (.create 8 6 0) "x") "RESOURCE:"
#guard match Acceptance.step #[] 1 room (.fresh 8 6 "x") with
  | .ok g => (g.env 8).isSome && g.env 8 != some 6 && g.exec.remaining == some 0
  | _ => false
#guard failing {room with stack := []} (.acquire 8 6 "x") "内部错误：缺少操作数"
#guard failing {room with stack := [.record #[]]} (.fresh 8 6 "x") "内部错误：需要标量"

private def compacting := "fn spin = (x: mut Owned(i32), a: ref Owned(i32), b: ref Owned(i32)) -> () {
    let i = 0;
    while i < 135 {
        let z = heap.new(a.read() + b.read());
        i = i + 1;
        if i < 135 { continue; }
        x = z;
    }
    ()
}
fn main = () -> i32 {
    let x = heap.new(0);
    let y = heap.new(21);
    spin(x, y, y);
    x.read()
}"
#guard (runSource compacting false 100000 (some 3)).toOption.map (·.value) == some 42
#guard match runSource compacting false 100000 (some 2) with
  | .error e => e.contains "OOM:"
  | _ => false
#guard match runSource compacting false 450 (some 3) with
  | .error e => e.contains "LIMIT:"
  | _ => false

-- E 用不同的提示槽表示同槽共享的两个名字。未激活列也有一项责任。
open NameBalance
private def enterNames : List Op :=
  [0,2,4,5,6,7].map fun i => .port (.create i i 0)

private def suspendName : Op := .port (.free 6)
private def restoreName : Op := .port (.create 6 19 0)

#guard match Projection.Replay.run {} (enterNames.flatMap Op.effects) with
  | some (a,_) =>
    caller.env 2 == caller.env 7 && a.frame.env 2 != a.frame.env 7 &&
    [0,1,2,3,4,5,6,7].all fun i => count caller i == mark a.frame.env i && offset caller {} enterNames i == 0
  | none => false

#guard count caller 6 == 1 && count {caller with vacant := [6,6]} 6 == 2 &&
  count {caller with vacant := [2,6]} 2 == 2
#guard match Acceptance.step #[] 1 caller suspendName,
    Projection.Replay.run {} ((enterNames ++ [suspendName]).flatMap Op.effects) with
  | .ok f, some (a,_) => count f 6 == 1 && mark a.frame.env 6 == 0 &&
    offset caller {} (enterNames ++ [suspendName]) 6 == 1 &&
    offset caller {} (enterNames ++ [suspendName,restoreName]) 6 == 0
  | _,_ => false

-- 先接管 5 再交还给 5 合法，覆盖只读实参或者重复接收 5 均应失败。
private def handoff (mode : Passing) (again : Bool) : Op :=
  .invoke default [(.shared,2),(.shared,7),(.owned,6),(mode,5)] none
    (some (if again then [(5,.ownedI32),(5,.ownedI32)] else [(5,.ownedI32)]))
    (if again then [17,18] else [17])
private def acceptHandoff (m : Passing) (again : Bool) :=
  (Projection.Replay.run {} ((enterNames ++ [handoff m again]).flatMap Op.effects)).isSome
#guard acceptHandoff .taken false && !acceptHandoff .shared false && !acceptHandoff .taken true

-- 同样的列数不代表返回布局一致，类型比较要深入函数的参数和结果。
private def deep (x : Ty) : Ty := .arrow [.applied "Pair" [.bool,.cell x]] (.cell (.named "R"))
#guard ResultPorts.compatible (some [(1,deep .str)]) (some [(17,deep .str)])
#guard !ResultPorts.compatible (some [(1,deep .str)]) (some [(17,deep .bool)])
#guard !ResultPorts.compatible (some [(1,.ownedI32)]) (some [(17,.i32)])

-- 人工 IR。只有投影登记了 6，空入口并未收到 6。
-- 同一段指令在含第六个资源形参的子帧中成立。
private def useSix := Op.invoke {text := "read_six",line := 1,col := 1} [(.shared,6)] none none []
private def readSix : Procedure := {(default : Procedure) with
  name := "read_six", arity := 1, modes := [.shared]
  code := .seq (.block [.port (.create 0 0 0),.port (.create 1 1 0),
    .mem (.read 1) "input",.ret,.port (.free 1),.port (.free 0)]) (.exit .returned)}
private def borrowed : Code :=
  .seq (.block [.port (.create 0 0 0),restoreName,useSix,.ret,suspendName,.port (.free 0)])
    (.exit .returned)
private def six := PortScan.inputs [.value,.value,.value,.value,.value,.shared] true
private def emptyStart (_ : Nat) : Int := 0

#guard borrowed.project.check
#guard PortScan.check six borrowed && !PortScan.check emptyStart borrowed

-- 零次迭代或任意次回边都必须保留入口差额。提前返回的分支无需汇入后继。
private def guardedLoop (jump : Exit) (back : Bool) : Code :=
  let leave : Code := .seq (.block (if back then [suspendName,restoreName] else [suspendName]))
    (.exit jump)
  .seq (.loop [] (.branch leave (.block []))) (.block [useSix])

#guard [Exit.again,.stop].all fun e =>
  PortScan.check emptyStart (guardedLoop e true) && !PortScan.check emptyStart (guardedLoop e false)
#guard PortScan.check emptyStart (guardedLoop .returned false)
#guard !PortScan.check emptyStart (.loop [suspendName] (.block [useSix]))
#guard !PortScan.check emptyStart
  (.seq (.branch (.block []) (.block [suspendName])) (.block [useSix]))

-- 直接调用通过的过程，不一定适用于闭包的空帧入口。
private def child : Procedure := { (default : Procedure) with
  name := "child", code := borrowed, modes := [.value,.value,.value,.value,.value,.shared]}
private def producer (op : Op) : Procedure :=
  {(default : Procedure) with name := "main", code := .seq (.block [op,.drop,.push 0,.ret]) (.exit .returned)}

#guard PortScan.audit #[child]
#guard !PortScan.audit #[child,producer (.function "child" 0)]
#guard !PortScan.audit #[child,producer (.worker default "child")]
#guard !PortScan.audit #[{child with name := "main"}]

-- 检查实际接受入口，而非单独调用核对器。投影、提示槽和调用签名都通过。
private def portRejected (ps : Array Procedure) : Bool :=
  ps.all (fun p => p.code.project.check && p.code.allOps Op.hintsFit && p.code.allOps (CallCheck.check ps)) &&
    match checkProcedures ps with
    | .ok _ => false
    | .error msg => msg.contains "实际资源操作与端口不匹配"

#guard (checkProcedures #[child,readSix]).toOption.isSome
#guard portRejected #[child,readSix,producer (.function "child" 0)]
#guard portRejected #[child,readSix,producer (.worker default "child")]
#guard portRejected #[{child with name := "main"},readSix]

-- 只有投影做了创建和撤销，真实解释器没有分配对象。入口、出口净差额相同，
-- 只看出口会漏掉中间的读取。正例仅将两个端口改为真实分配和释放。
private def readDuring (actual : Bool) : Procedure :=
  let build := if actual then [Op.push 42,.fresh 1 1 "x"] else [.port (.create 1 1 0)]
  let close := if actual then Op.mem (.free 1) "x" else .port (.free 1)
  {(default : Procedure) with
    name := "main"
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap"] ++ build ++
      [.mem (.read 1) "x",.ret,close,.mem (.free 0) "heap"])) (.exit .returned)}

#guard (checkProcedures #[readDuring true]).toOption.isSome &&
  (interpret #[readDuring true] false 64 none []).toOption.map (·.value) == some 42
#guard portRejected #[readDuring false] && ExitPorts.check (readDuring false) &&
  match interpret #[readDuring false] false 64 none [] with
  | .error msg => msg.contains "RESOURCE:"
  | _ => false

-- 默认堆来自真实的调用入口或本地创建。空帧不能仅凭端口取得它。
private def replaceHeap : Procedure := {(default : Procedure) with
  name := "main"
  code := .seq (.block [.port (.create 0 0 0),.mem (.free 0) "heap",.push 0,
    .mem (.create 0 0 0) "heap",.push 42,.ret,.port (.free 0)]) (.exit .returned)}

#guard ExitPorts.check replaceHeap && portRejected #[replaceHeap]
#guard PortScan.check (PortScan.inputs [] true) replaceHeap.code &&
  !PortScan.check emptyStart replaceHeap.code

-- 不仅查源名。投影里刚撤销了 6，物理帧仍保留它，不能再用作目标。
#guard [Op.mem (.read 6) "x",.mem (.write 6 1) "x",.mem (.free 6) "x",
  .mem (.move 6 2) "x",.duplicate 6 2 1 "x" "y",.seal 1 [(6,.ownedI32)],
  .elements (.append 1 6 .ownedI32) default].all fun op =>
    !PortScan.check emptyStart (.block [restoreName,op])
#guard [Op.mem (.move 2 6) "x",.fresh 6 1 "x",.acquire 6 1 "x",.vacant 6 1,
  .duplicate 2 6 1 "x" "y",.openCell 1 [(6,.ownedI32)] [2],
  .elements (.take 1 6 .ownedI32 2) default].all fun op =>
    !PortScan.check emptyStart (.block [suspendName,op])
-- 槽号提示即便与暂时失配的名字相同，也不能被当作这个名字来核对。
#guard PortScan.check emptyStart (.block [suspendName,.fresh 2 6 "x"])

-- 入口名字能通过空帧检查，仍不足以证明有构造该闭包的指令。
private def literals : Array Procedure := #[producer (.function "child" 0),
  {(default : Procedure) with name := "child", code := .seq (.block [.push 1,.ret]) (.exit .returned)}]

#guard (checkProcedures literals).toOption.isSome
#guard (literals.find? (·.name == "main")).isSome && PortScan.usesEmpty literals "main"

private theorem literal : Origin.Source literals "child" :=
  ⟨producer (.function "child" 0),by simp [literals],rfl⟩

private theorem noMain : ¬ Origin.Source literals "main" := by
  rintro ⟨p,mem,missing⟩
  simp [literals] at mem
  rcases mem with rfl | rfl <;> contradiction

-- 同一棵拥有树的最深处只换一个捕获目标，第一份通过，第二份不通过。
private def nested (name : String) : Stored :=
  .owned 1 [.owned 2 [.value (.record #[.closure "child" [.closure name []]])]]

private theorem nested_iff (name : String) : Origin.Safe literals (nested name) ↔ Origin.Source literals name := by
  constructor
  · intro safe
    cases safe with
    | owned sub =>
      cases sub _ (List.mem_cons_self) with
      | owned leaf =>
        cases leaf _ (List.mem_cons_self) with
        | value record =>
          cases record with
          | record fields _ =>
            cases fields _ (Array.mem_singleton.mpr rfl) with
            | closure _ captures =>
              cases captures _ (List.mem_cons_self) with
              | closure src _ => exact src
  · intro src
    unfold nested
    apply Origin.Safe.owned
    simp only [List.mem_singleton,forall_eq]
    apply Origin.Safe.owned
    simp only [List.mem_singleton,forall_eq]
    apply Origin.Safe.value
    apply Origin.Known.record
    · simp only [Array.mem_singleton,forall_eq]
      exact .closure literal (by simpa using Origin.Known.closure src (xs := []) (by simp))
    · intro _ _ impossible; contradiction

example : Origin.Safe literals (nested "child") := (nested_iff _).mpr literal
example : ¬ Origin.Safe literals (nested "main") := fun h => noMain ((nested_iff _).mp h)

-- 对返回的部分应用再施加参数，只有真正调用时才计算除法。
private def deferred (d : Nat) := s!"fn divide = d: i32 -> n: i32 -> i32 \{ n / d }
fn make = d: i32 -> (i32 -> i32) \{ divide(d) }
fn main = () -> i32 \{ let f = make({d}); f(84) }"
#guard (runSource (deferred 2)).toOption.map (·.value) == some 42
#guard match runSource (deferred 0) with
  | .error e => e.contains "DIV_ZERO"
  | _ => false

-- 人工过程只换一条操作。投影、槽号和端口都通过，
-- 共享根上的写入仍应由最终过程权限检查拒绝。
private def via (mode : Passing) (op : Op) : Procedure :=
  {(default : Procedure) with
   name := "use", modes := [mode], arity := 1
   code := .seq (.block [.port (.create 0 0 0), .port (.create 1 1 0),
     .push 0,.set 2,.push 42,.set 3,.push 64,op,.drop,.push 0,.ret,
     .port (.free 1),.port (.free 0)]) (.exit .returned)}

private def denied (p : Procedure) :=
  p.code.project.check && p.code.allOps Op.hintsFit && PortScan.audit #[p] &&
    match checkProcedures #[p] with
    | .error e => e.startsWith "ACCESS:"
    | _ => false

private def readItem := Op.elements (.get 1 3 2) {size := 1, alignment := 1}
private def writeItem := Op.elements (.set 1 2 3) {size := 1, alignment := 1}

#guard (checkProcedures #[via .shared readItem]).toOption.isSome
#guard (checkProcedures #[via .owned writeItem]).toOption.isSome
#guard [writeItem,.elements (.swapLast 1 2) default,.elements (.relocate 4 1) default,
  .elements (.relocate 1 4) default,.elements (.append 1 2 .i32) default,
  .elements (.take 1 3 .i32 0) default,.gather [(1,.ownedI32)],.gather [(0,.ownedI32)],
  .seal 1 [],.openCell 1 [] []].all (fun op => denied (via .shared op))
#guard denied {via .shared readItem with output := some 1}
#guard denied {via .shared readItem with output := some 0}
#guard !Lower.respects [] [] (.invoke default [(.shared,0)] none none [])
#guard !Lower.respects [.shared] [] (.mem (.move 2 1) "dst")
#guard !Lower.respects [.shared] [] (.invoke default [] none (some [(1,.ownedI32)]) [3])
#guard Lower.respects [.shared] [] (.gather [(1,.i32)])

-- 不通过 checkProcedures，直接执行该手工过程。整槽地址、载荷和世代
-- 完全相同，但写入已经改变对象内部，故只核对整槽不足以保护共享实参。
private def unchecked (op : Op) : Check Nat := do
  let base : Frame := {caller with
    exec.fuel := 100
    stack := [], vacant := []
    env := fun i => if i == 0 then some 0 else if i == 2 then some 3 else none
    heap.data := fun s => if s == 0 || s == 3 then some 64 else none
    trees := ({} : Std.HashMap Nat (Array Stored)).insert 3 #[.value (.scalar 7)]}
  let (outer,kid) ← enter base [(.shared,2)] true
  let done ← executeCode #[] 2 (via .shared op).code kid
  let out ← leave outer done [(.shared,2)] none none none
  unless out.env 2 == some 3 && out.heap.data 3 == base.heap.data 3 &&
      out.heap.epoch 3 == base.heap.epoch 3 do throw "slot"
  let some parts := (out.trees[(3 : Nat)]? : Option (Array Stored)) | throw "empty"
  let some (Stored.value (Value.scalar v)) := (parts[0]? : Option Stored) | throw "field"
  return v.toNat

#guard (unchecked readItem).toOption == some 7
#guard (unchecked writeItem).toOption == some 42

-- 同一拥有者借给两个只读参数，跨一层再转借。返回后调用者继续写入。
private def reborrow := include_str "fixtures/reborrow.ac"
#guard (runSource reborrow true (heapLimit := some 2)).toOption.any fun out =>
  out.value == 42 && out.events == #[
    "C heap", "C x = 7", "C y = 0", "Call relay", "Call add_reads", "R a = 7", "R b = 7",
    "Return add_reads", "W dst = 14", "Return relay", "R x = 7", "W x = 28", "R y = 14",
    "R x = 28", "F y", "F x", "F heap"]
-- 除零发生在已进入的子调用里，别名冲突必须在执行前就拒绝。
#guard match checkProgram (reborrow.replace "x, 1);" "x, 0);") with
  | .ok p => match p.run with
    | .error e => e.contains "DIV_ZERO"
    | _ => false
  | _ => false
#guard match checkProgram (reborrow.replace "relay(x, y," "relay(x, x,") with
  | .error e => e.contains "ALIAS"
  | _ => false

end Accord.Tests.FrameSound
