import Accord.Interpreter
import Accord.IR.ActiveCalls

/-! 直接调用和归还的正反例。保持同一指令顺序，只变更形参权限、实参或过程表。 -/
namespace Accord.Tests.CallEntry
open Run

private def token : Token := {text := "pair", line := 1, col := 1}

private def callee (first second : Passing) : Procedure :=
  {(default : Procedure) with
    name := "pair", arity := 2, modes := [first,second]
    code := .seq (.block [.port (.create 0 0 0),.port (.create 1 1 0),.port (.create 2 2 0),
      .mem (.read 1) "a",.ret,.port (.free 2),.port (.free 1),.port (.free 0)]) (.exit .returned)}

private def caller (first second : Passing) (x : Nat) : Procedure :=
  {(default : Procedure) with
    name := "main"
    code := .seq (.block [.push 0,.mem (.create 0 0 0) "heap",
      .push 42,.fresh 1 1 "x",.push 7,.fresh 2 2 "y",
      .invoke token [(first,1),(second,x)] none none [],.ret,
      .mem (.free 2) "y",.mem (.free 1) "x",.mem (.free 0) "heap"]) (.exit .returned)}

private def trial (a b : Passing) (x : Nat) :=
  #[caller a b x,callee a b]

private def earlier (ps : Array Procedure) :=
  ps.all (fun p => p.code.project.check && p.code.allOps Op.hintsFit && p.accessOK) &&
    PortScan.audit ps

private def run (ps : Array Procedure) : Check Value := do
  let f : Frame := {exec := {fuel := 256,events := none,grants := some []}}
  let done ← executeCode ps 1 ps[0]!.code f
  finish done

private def rejected (ps : Array Procedure) (why : String) : Bool :=
  earlier ps && match checkProcedures ps, run ps with
  | .error check, .error physical => check.startsWith "CALL:" && physical.contains why
  | _, _ => false

private def accepted (ps : Array Procedure) : Bool :=
  (checkProcedures ps).toOption.isSome && match run ps with
  | .ok (.scalar n) => n == 42
  | _ => false

#guard accepted (trial .shared .shared 1)
#guard accepted (trial .owned .shared 2)
#guard rejected (trial .shared .owned 1) "ALIAS:"
#guard rejected (trial .owned .shared 1) "ALIAS:"
#guard rejected (trial .owned .owned 1) "ALIAS:"
#guard rejected #[caller .shared .shared 1,callee .shared .owned] "调用点与函数契约不一致"
#guard rejected #[caller .shared .shared 1] "函数不存在"

-- 没有资源列的复合返回也要交接默认堆。port 只改变投影。
private def bundle : Procedure := {(default : Procedure) with
  name := "pair", code := .seq (.block [.port (.create 0 0 0),
    .push 0,.ret,.gather [],.port (.free 0)]) (.exit .returned)}

private def services (real : Bool) : Array Procedure :=
  let init : List Op := if real then [.push 0,.mem (.create 0 0 0) "heap"]
    else [.port (.create 0 0 0)]
  let done := if real then Op.mem (.free 0) "heap" else Op.port (.free 0)
  let main : Procedure := {(default : Procedure) with
    name := "main", code := .seq (.block (init ++
      [.invoke token [] none (some []) [],.push 42,.ret,done])) (.exit .returned)}
  #[main,bundle]

private def inputRejected (ps : Array Procedure) (why : String) : Bool :=
  earlier ps && ps.all (fun p => p.code.allOps (CallCheck.check ps)) &&
    match checkProcedures ps, run ps with
    | .error check, .error physical => check.startsWith "CALL_INPUT:" && physical.contains why
    | _, _ => false

#guard accepted (services true)
#guard inputRejected (services false) "缺少默认堆服务"

private def writer : Procedure := {(default : Procedure) with
  name := "pair", modes := [.update], arity := 1,
  code := .seq (.block [.get 1,.ret]) (.exit .returned)}

private def assign : Code := .block [.push 42,.set 1]
private def empty : Code := .block []
private def writeback (setup : Code) : Array Procedure :=
  let main : Procedure := {(default : Procedure) with
    name := "main", code := .seq setup (.seq (.block [.invoke token [(.update,1)] none none [],.ret])
      (.exit .returned))}
  #[main,writer]

private def branch (other : Code) : Code := .seq (.block [.push 0]) (.branch assign other)
#guard accepted (writeback (branch assign))
#guard inputRejected (writeback (branch empty)) "缺少写回实参"
#guard inputRejected (writeback (.loop [.push 0] assign)) "缺少写回实参"
#guard accepted (writeback (.seq assign (.loop [.push 0] empty)))
#guard accepted (writeback (branch (.seq (.block [.push 42,.ret]) (.exit .returned))))
-- 条件在解释器的控制流中弹出，不属于显式的 Op。两条分支都必须留下实参。
private def scalar (setup : Code) : Array Procedure :=
  let p : Procedure := {writer with modes := [.value]}
  let main : Procedure := {(default : Procedure) with
    name := "main", code := .seq setup (.seq (.block [.invoke token [(.value,0)] none none [],.ret])
      (.exit .returned))}
  #[main,p]

private def stackRejected (ps : Array Procedure) : Bool :=
  earlier ps && ps.all (fun p => p.code.allOps (CallCheck.check ps) && FrameInputs.check ps p) &&
    match checkProcedures ps, run ps with
    | .error check, .error physical => check.startsWith "CALL_STACK:" && physical.contains "缺少操作数"
    | _, _ => false

private def arg : Code := .block [.push 42]
private def choice (b : Code) : Code := .seq (.block [.push 0]) (.branch arg b)

#guard accepted (scalar arg)
#guard accepted (scalar (choice arg))
#guard stackRejected (scalar empty)
#guard stackRejected (scalar (choice empty))
#guard stackRejected (scalar (.loop [.push 0] arg))

-- 子过程的普通列编号和接收变量可以不同。两端单独通过旧检查并不能保证布局一致。
private def invocation (body : Code) (ty : Ty) : Array Procedure :=
  let main : Procedure := {(default : Procedure) with
    name := "main", code := .seq (.block [.push 0,.mem (.create 0 0 0) "heap",
      .invoke token [] none (some [(3,ty)]) [],.get 3,.ret,.mem (.free 0) "heap"]) (.exit .returned)}
  let done : Code := .seq (.block [.push 0,.ret,.port (.free 0)]) (.exit .returned)
  let callee := {bundle with code := .seq (.block [.port (.create 0 0 0)]) (.seq body done)}
  #[main,callee]

private def full : Code := .block [.push 42,.set 2,.gather [(2,.i32)]]
private def missingValue : Code := .block [.gather [(2,.i32)]]
private def missingBranch : Code := .seq (.block [.push 0]) (.branch full empty)

private def resultRejected (ps : Array Procedure) : Bool :=
  earlier ps && ps.all (fun p => p.code.allOps (CallCheck.check ps) &&
    FrameInputs.check ps p && CallStack.check p) &&
    match checkProcedures ps, run ps with
    | .error check, .error physical =>
      check.startsWith "CALL_RESULT:" && physical.contains "复合返回布局不一致"
    | _, _ => false

#guard accepted (invocation full .i32)
#guard resultRejected (invocation full .bool)
#guard resultRejected (invocation empty .i32)
#guard resultRejected (invocation missingBranch .i32)
#guard resultRejected (invocation (.loop [.push 0] full) .i32)
#guard inputRejected (invocation missingValue .i32) "返回字段缺少值"
#guard accepted (invocation (.seq (.loop [.push 0] empty) full) .i32)
#guard accepted (invocation (.seq (.block [.push 1]) (.branch full full)) .i32)

-- 第一臂提供正确布局时，第二臂的类型仍须检查。
private def mixedLayout : Code :=
  .seq (.block [.push 0]) (.branch full (.block [.push 1,.set 2,.gather [(2,.bool)]]))

#guard resultRejected (invocation mixedLayout .i32)

-- port 与 mem 的资源投影相同，后者实际释放对象。
private def damaged : Array Procedure :=
  let body : List Op := [.port (.create 0 0 0),.port (.create 1 1 0),.port (.create 2 2 0),
    .push 42,.ret,.port (.free 2),.mem (.free 1) "x",.port (.free 0)]
  #[caller .owned .shared 2,
    {(callee .owned .shared) with code := .seq (.block body) (.exit .returned)}]

private def delivered (body : List Op) (many : Bool) (direct : Bool := false) : Array Procedure :=
  let targets := if many then [(3,Ty.ownedI32),(4,Ty.ownedI32)] else [(3,Ty.ownedI32)]
  let fields := if direct then none else some targets
  let slots := if many then [1,2] else [1]
  let target := if direct then some 3 else none
  let clear := if many then [Op.mem (.free 4) "other"] else []
  let main : Procedure := {(default : Procedure) with
    name := "main"
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap",.invoke token [] target fields slots,
      .push 42,.ret] ++ clear ++ [.mem (.free 3) "out",.mem (.free 0) "heap"])) (.exit .returned)}
  let child : Procedure := {bundle with
    output := if direct then some 1 else none
    code := .seq (.block ([.port (.create 0 0 0)] ++ body ++ [.push 0,.ret,.port (.free 0)])) (.exit .returned)}
  #[main,child]

private def alloc : List Op := [.push 5,.fresh 1 1 "r"]
private def sendOne : List Op := [.gather [(1,.ownedI32)],.port (.free 1)]
private def twice : List Op := [.gather [(1,.ownedI32),(1,.ownedI32)],.port (.free 1)]

-- 此前的过程、调用及布局检查都接受这些过程。只检查最后一项会掩盖回归。
private def exitRejected (ps : Array Procedure) (why : String) : Bool :=
  let views := ps.map ReturnCheck.view
  earlier ps && ps.all (fun p => p.code.allOps (CallCheck.check ps) && FrameInputs.check ps p &&
    CallStack.check p && p.code.allOps (ReturnCheck.check views)) &&
    match checkProcedures ps, run ps with
    | .error check, .error physical =>
      check.startsWith "CALL_PORT:" && physical.contains why
    | _, _ => false

#guard exitRejected damaged "形参未归还"
#guard exitRejected (delivered [] false true) "缺少结果对象"
#guard exitRejected (delivered [.gather [(1,.ownedI32)]] false) "返回字段缺少所有者"
#guard exitRejected (delivered (alloc ++ twice) true) "重复归还同一对象"
#guard exitRejected (delivered (alloc ++ [.port (.free 1),.gather [(2,.ownedI32)]]) false)
  "返回字段缺少所有者"
#guard accepted (delivered (alloc ++ sendOne) false)
#guard accepted (delivered (alloc ++ [.port (.free 1)]) false true)
#guard accepted (delivered ([.vacant 1 1] ++ sendOne) false)
#guard accepted (delivered (alloc ++ [.vacant 2 2,.gather [(1,.ownedI32),(2,.ownedI32)],
  .port (.free 2),.port (.free 1)]) true)

-- 未绑定外部函数在第一个 host 停住。可执行的模型和可能跳过的清理仍核对出口。
private def hostFirst (model : String) (live : Option Nat) : Array Procedure :=
  let ps := delivered [] false true
  let child := ps[1]!
  let host := Op.host {(default : External) with symbol := "test",model} live
  #[ps[0]!,{child with code := .seq (.block [host]) child.code}]

#guard (checkProcedures (hostFirst "" none)).toOption.isSome
#guard (match run (hostFirst "" none) with
  | .error msg => msg.startsWith "UNBOUND_FFI:"
  | _ => false)
#guard exitRejected (hostFirst "const" none) "缺少结果对象"
#guard !(checkProcedures (hostFirst "" (some 1))).toOption.isSome

-- 同一槽释放后再创建，名字和物理编号看起来都没变，所有权历史却已破坏。
private def replaceService (ops : List Op) :=
  invocation (.seq (.block (.mem (.free 0) "root" :: ops)) full) .i32

#guard exitRejected (replaceService [.push 0,.mem (.create 0 0 0) "replacement"])
  "调用改动了未移交的对象"
#guard exitRejected (replaceService [.vacant 0 0]) "被调者遗留非活跃位置"

-- 占位只表示这一列没有活载荷。单个结果必须是对象，原始解释器在交接后拒绝。
#guard (match run (delivered [.vacant 1 1,.port (.free 1)] false true) with
  | .error msg => msg.contains "被调者遗留非活跃位置"
  | _ => false)

-- 两个 mut 交换槽，调用者读取的是交换后的 y。未移交的 z 仍须保持。
private def swapped : Array Procedure :=
  let main : Procedure := {(default : Procedure) with
    name := "main"
    code := .seq (.block [.push 0,.mem (.create 0 0 0) "heap",.push 8,.fresh 3 3 "z",
      .push 42,.fresh 1 1 "x",.push 7,.fresh 2 2 "y",
      .invoke token [(.owned,1),(.owned,2)] none none [],.set 4,.mem (.read 2) "y",.ret,
      .mem (.free 1) "x",.mem (.free 2) "y",.mem (.free 3) "z",.mem (.free 0) "heap"]) (.exit .returned)}
  let body : List Op := [.port (.create 0 0 0),.port (.create 1 1 0),.port (.create 2 2 0),
    .mem (.move 1 3) "tmp",.mem (.move 2 1) "x",.mem (.move 3 2) "y",
    .push 0,.ret,.port (.free 2),.port (.free 1),.port (.free 0)]
  #[main,{(callee .owned .owned) with code := .seq (.block body) (.exit .returned)}]

-- 调用者可以把已经移交的名字再次用作结果名。
private def reuse : Array Procedure :=
  let main : Procedure := {(default : Procedure) with
    name := "main"
    code := .seq (.block [.push 0,.mem (.create 0 0 0) "heap",.push 42,.fresh 1 1 "x",
      .invoke token [(.taken,1)] (some 1) none [1],.mem (.read 1) "x",.ret,
      .mem (.free 1) "x",.mem (.free 0) "heap"]) (.exit .returned)}
  let body : List Op := [.port (.create 0 0 0),.port (.create 1 1 0),.push 0,.ret,
    .port (.free 1),.port (.free 0)]
  let child := {bundle with arity := 1, modes := [.taken], output := some 1, code := .seq (.block body) (.exit .returned)}
  #[main,child]

#guard accepted swapped
#guard accepted reuse

-- E 已经闭合，但 main 没有可以接走返回槽的外层调用者。
private def orphanMain (out : Bool) : Array Procedure :=
  let items : List Op := if out then [] else [.gather [(1,.ownedI32)]]
  let p := {(default : Procedure) with
    name := "main"
    output := if out then some 1 else none
    code := .seq (.block ([.port (.create 0 0 0)] ++ alloc ++ items ++
      [.port (.free 1),.port (.free 0),.push 42,.ret])) (.exit .returned)}
  #[p]

private def refusedAtMain (ps : Array Procedure) : Bool :=
  (checkProcedures ps).toOption.isSome &&
    match ExitPorts.main ps, run ps with
    | .error check, .error err => check.startsWith "MAIN_PORT:" && err.startsWith "LEAK:"
    | _,_ => false

#guard refusedAtMain (orphanMain true)
#guard refusedAtMain (orphanMain false)
#guard (ExitPorts.main swapped).toOption.isSome
#guard (ExitPorts.main #[]).toOption.isNone

-- 旧检查接受同样的空资源投影。每个错误都要由原始执行复现。
private def flow (body : Code) : Array Procedure :=
  #[{(default : Procedure) with name := "main", code := body}]

private def badExit (body : Code) (why : String) : Bool :=
  let ps := flow body
  earlier ps && match checkProcedures ps, run ps with
  | .error check, .error err => check.startsWith "CALL_EXIT:" && err.contains why
  | _,_ => false

private def returns : Code := .seq (.block [.push 42,.ret]) (.exit .returned)

-- 缺失整个返回出口的顺序块已经会被 E 拒绝。单独核对控制检查本身也会拒绝。
#guard !(flow (.block [.push 42,.ret])).all ReturnControl.check
#guard badExit (.exit .returned) "函数没有返回值"
#guard badExit (.seq (.block [.push 1]) returns) "值栈非空"
#guard badExit (.seq (.block [.push 0]) (.branch returns (.exit .returned))) "函数没有返回值"
#guard badExit (.seq (.loop [.push 1] (.seq (.block [.push 1]) (.exit .stop))) returns) "值栈非空"
#guard accepted (flow (.seq (.loop [.push 1] (.exit .stop)) returns))
#guard accepted (flow (.seq (.loop [.push 1] (.seq (.block [.push 1])
    (.branch returns (.exit .again)))) returns))
#guard accepted (flow (.seq (.block [.push 1]) (.branch returns returns)))

-- x 与 y 交换。返回换出前的 x，只有第一个形参有活跃性要求。
private def exchange (xEmpty yEmpty : Bool) : Array Procedure :=
  let x : List Op := if xEmpty then [.vacant 1 1] else [.push 42,.fresh 1 1 "x"]
  let y : List Op := if yEmpty then [.vacant 2 2] else [.push 7,.fresh 2 2 "y"]
  let main : Procedure := {(default : Procedure) with
    name := "main"
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap"] ++ x ++ y ++
      [.invoke token [(.owned,1),(.taken,2)] (some 3) none [2],.mem (.read 3) "old",.ret,
       .mem (.free 1) "x",.mem (.free 3) "old",.mem (.free 0) "heap"])) (.exit .returned)}
  let body : List Op := [.port (.create 0 0 0),.port (.create 1 1 0),.port (.create 2 2 0),
    .mem (.move 2 5) "y",.mem (.move 1 4) "x",.mem (.move 5 1) "x",.mem (.move 4 3) "old",
    .push 0,.ret,.port (.free 3),.port (.free 1),.port (.free 0)]
  #[main,{(callee .owned .taken) with output := some 3, code := .seq (.block body) (.exit .returned)}]

#guard Activation.inspect (exchange false true)[1]! == some [1]
#guard accepted (exchange false true)
#guard Active.check (exchange false true)
#guard !(Active.check (exchange true false))
#guard !(Active.check (delivered [.vacant 1 1,.port (.free 1)] false true))
#guard (match checkProcedures (exchange true false),run (exchange true false) with
  | .ok _,.error msg => msg.contains "被调者遗留非活跃位置"
  | _,_ => false)
#guard !(Activation.checked (delivered [.vacant 1 1,.port (.free 1)] false true)[1]!)
#guard Activation.checked (delivered ([.vacant 1 1] ++ sendOne) false)[1]!

-- 两条路径按各自的来源提出要求。候选名经循环回边后仍须满足条件。
private def branchResult (right : Code) : Procedure :=
  let left : Code := .block [.mem (.move 1 3) "x"]
  {bundle with output := some 3, code := .seq (.branch left right) (.exit .returned)}

#guard Activation.inspect (branchResult (.block [.mem (.move 2 3) "y"])) == some [1,2]
#guard !(Activation.checked (branchResult (.block [.vacant 3 1])))
#guard !(Activation.checked (branchResult (.loop [.push 0] (.block [.vacant 3 1]))))
#guard Activation.checked (branchResult (.loop [.push 0] (.block [.duplicate 2 3 1 "y" "out"])))

-- 闭包的双参过程，先暂存实参再完成应用，第二个值必须在 2 号位置。
private def second : Procedure := {(default : Procedure) with
  name := "pair", arity := 2, modes := [.value,.value]
  code := .seq (.block [.get 2,.ret]) (.exit .returned)}

private def dynamicCall (ops : List Op) (p : Procedure := second) : Array Procedure :=
  #[{(default : Procedure) with
     name := "main"
     code := .seq (.block (ops ++ [.ret])) (.exit .returned)},p]

#guard accepted (dynamicCall [.function "pair" 0,.push 3,.apply token 1,.push 42,.apply token 1])
#guard accepted (dynamicCall [.push 3,.function "pair" 1,.push 42,.apply token 1])
#guard accepted (dynamicCall [.worker default "pair",.push 3,.push 42,.apply token 2])
#guard stackRejected (dynamicCall [.function "pair" 1,.push 42,.apply token 1])
#guard stackRejected (dynamicCall [.push 42,.apply token 1])
#guard stackRejected (dynamicCall [.function "pair" 0,.apply token 2])

private def closureRejected (ps : Array Procedure) (why : String) :=
  earlier ps && ps.all (fun p => CallStack.check p && ExitPorts.check p && ReturnControl.check p &&
    p.code.allOps (CallCheck.check ps)) && match checkProcedures ps, run ps with
    | .error check, .error physical => check.startsWith "CALL_CLOSURE:" && physical.contains why
    | _,_ => false

private def wrongFrame : Procedure :=
  (delivered [.vacant 1 1,.port (.free 1)] false true)[1]!

#guard closureRejected (dynamicCall [.function "missing" 0,.apply token 0]) "函数不存在"
#guard closureRejected (dynamicCall [.worker default "missing",.apply token 0]) "函数不存在"
#guard closureRejected (dynamicCall [.function "pair" 0,.apply token 0] wrongFrame) "遗留非活跃位置"
#guard closureRejected (dynamicCall [.worker default "pair",.apply token 0] wrongFrame) "遗留非活跃位置"

-- 手写 IR 仍可以把整数当成函数，或多传值。两者属于进入子帧前的值错误。
private def wrongValue (ops : List Op) (why : String) :=
  let ps := dynamicCall ops
  (checkProcedures ps).toOption.isSome && Active.check ps && match run ps with
    | .error e => e.contains why
    | _ => false

#guard wrongValue [.push 1,.apply token 0] "调用目标不是函数"
#guard wrongValue [.function "pair" 0,.push 1,.push 2,.push 3,.apply token 3] "ARITY:"

-- 只把第一个形参改成占位。调用处刻意颠倒名字，防止把形参号当成实参名。
private def afterCall (which : Nat) (writing : Bool) : Array Procedure :=
  let use := if writing then [Op.push 7,.mem (.write which 0) "use",.push 42]
    else [.mem (.read which) "use"]
  let main : Procedure := {(caller .owned .owned 2) with
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap",
      .push 42,.fresh 1 1 "x",.push 7,.fresh 2 2 "y",
      .invoke token [(.owned,2),(.owned,1)] none none [],.drop] ++ use ++
      [.ret,.mem (.free 2) "y",.mem (.free 1) "x",.mem (.free 0) "heap"])) (.exit .returned)}
  let pair : Procedure := {(callee .owned .owned) with
    code := .seq (.block [.port (.create 0 0 0),.port (.create 1 1 0),.port (.create 2 2 0),
      .mem (.free 1) "y",.vacant 1 1,.push 0,.ret,
      .port (.free 2),.port (.free 1),.port (.free 0)]) (.exit .returned)}
  #[main,pair]

private def accessSample (x : Nat) (writing : Bool) : Bool :=
  let ps := afterCall x writing
  let t := Active.infer ps
  (checkProcedures ps).toOption.isSome && Active.check ps && t.writebacks == [("pair",1)] &&
    !(ps.all (Active.validate {t with writebacks := []})) &&
    (Active.report t ps[0]!).unresolved == (if x == 1 then [] else [2]) &&
    match run ps with
    | .ok (.scalar n) => x == 1 && n == 42
    | .error e => x == 2 && e.startsWith "RESOURCE:" &&
        e.contains (if writing then "write 2" else "read 2")
    | _ => false

#guard [1,2].all fun x => accessSample x false && accessSample x true

-- 占位名直接读写和真正有值的同一段代码作对照。
private def checkName (live : Bool) (writing : Bool) : Procedure :=
  let new := if live then [Op.push 42,.fresh 1 1 "x"] else [.vacant 1 1]
  let use := if writing then [Op.push 7,.mem (.write 1 0) "x",.push 42] else [.mem (.read 1) "x"]
  {(default : Procedure) with
    name := "main"
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap"] ++ new ++ use ++
      [.ret,.mem (.free 1) "x",.mem (.free 0) "heap"])) (.exit .returned)}

private def localAccess (live writing : Bool) : Bool :=
  let p := checkName live writing
  let ps := #[p]
  (checkProcedures ps).toOption.isSome && Active.check ps &&
    (Active.report (Active.infer ps) p).unresolved == (if live then [] else [1]) &&
    match run ps with
    | .ok (.scalar n) => live && n == 42
    | .error e => !live && e.startsWith "RESOURCE:" &&
        e.contains (if writing then "write 1" else "read 1")
    | _ => false

#guard [true,false].all fun live => localAccess live true && localAccess live false
-- 提前退出可以在返回前遇到空列，只有另一条分支能走到后续的同名读取。
private def armRead (early unsafeRead : Bool) : Array Procedure :=
  let read : List Op := if unsafeRead then [.mem (.read 1) "early"] else [.push 42]
  let leave := fun (ops : List Op) => show Code from .seq (.block (ops ++
    [.ret,.mem (.free 1) "x",.mem (.free 0) "heap"])) (.exit .returned)
  let yes := leave (.vacant 1 1 :: read)
  let no : Code := .block []
  flow (.seq (.block [.push 0,.mem (.create 0 0 0) "heap",.push (if early then 1 else 0)])
    (.seq (.branch yes no) (leave [.push 42,.fresh 1 1 "x",.mem (.read 1) "late"])))

-- 第一圈就能把空列转移到 2。如果沿用没有核对移动闭包的集合，就会漏掉该读。
private def loopRead (live : Bool) : Array Procedure :=
  let init := if live then [Op.push 42,.fresh 1 1 "x"] else [.vacant 1 1]
  let body : Code := .block [.mem (.move 1 2) "y",.mem (.read 2) "y",.drop,.mem (.move 2 1) "x"]
  let done : Code := .block [.push 42,.ret,.mem (.free 1) "x",.mem (.free 0) "heap"]
  flow (.seq (.block ([.push 0,.mem (.create 0 0 0) "heap"] ++ init))
    (.seq (.loop [.push 1] (.seq body (.exit .stop))) (.seq done (.exit .returned))))

private def reports (ps : Array Procedure) (gaps : List Nat) : Bool :=
  (checkProcedures ps).toOption.isSome && Active.check ps &&
    (Active.report (Active.infer ps) ps[0]!).unresolved == gaps &&
    match run ps, gaps with
    | .ok (.scalar 42), [] => true
    | .error e, [x] => e.startsWith "RESOURCE:" && e.contains s!"read {x} "
    | _, _ => false

#guard reports (armRead false false) []
#guard reports (armRead true false) []
#guard reports (armRead true true) [1]
#guard reports (loopRead true) []
#guard reports (loopRead false) [2]

-- 外层读两次，内层只在第一次读后换槽。第二次必须看见内层的实际影响，
-- 无论内层正常结束、break 还是 continue。两种换槽的资源投影相同。
private def nestedRead (live : Bool) (jump : Option Exit) : Array Procedure :=
  let init : Code := .block [.push 0,.mem (.create 0 0 0) "heap",.push 42,.fresh 1 1 "x",
    .push 1,.set 2,.push 1,.set 3]
  let read : Code := .block [.mem (.read 1) "x",.drop,.get 2,.set 3]
  let next := if live then [Op.push 42,.fresh 1 1 "x"] else [.vacant 1 1]
  let swap : Code := .block ([.push 0,.set 2,.mem (.free 1) "x"] ++ next)
  let inner : Code := .loop [.get 2] (match jump with
    | some d => .seq swap (.exit d)
    | none => swap)
  let outer : Code := .loop [.get 3] (.seq read inner)
  let done : Code := .block [.push 42,.ret,.mem (.free 1) "x",.mem (.free 0) "heap"]
  flow (.seq init (.seq outer (.seq done (.exit .returned))))

#guard [none, some .stop, some .again].all fun jump => Id.run do
  let good := nestedRead true jump
  let bad := nestedRead false jump
  let .error err := ResourceCheck.certify bad | return false
  return reports good [] && (ResourceCheck.certify good).isOk &&
    reports bad [1] && err.startsWith "RESOURCE_INACTIVE: main" && err.contains "[1]"

-- 深层循环只在复核时递归，不应在候选试算阶段重复分析子树。
#guard (Active.roundPost {} {} ((List.range 24).foldl
  (fun code _ => Control.loop [.push 0] code) (.block []))).isSome

-- 循环调用只把形参 1 写成占位，对应反序实参 2。另一实参必须仍可读。
private def loopBack (x : Nat) : Array Procedure :=
  let main : Procedure := {(caller .owned .owned 2) with
    code := .seq (.block [.push 0,.mem (.create 0 0 0) "heap",
      .push 42,.fresh 1 1 "x",.push 7,.fresh 2 2 "y"])
      (.seq (.loop [.push 1] (.seq (.block [.invoke token [(.owned,2),(.owned,1)] none none [],
        .drop]) (.exit .stop)))
      (.seq (.block [.mem (.read x) "use",.ret,.mem (.free 2) "y",.mem (.free 1) "x",
        .mem (.free 0) "heap"]) (.exit .returned)))}
  #[main,(afterCall x false)[1]!]

#guard reports (loopBack 1) []
#guard reports (loopBack 2) [2]

-- 两次独立解包。后一组结果不能覆盖前一组标签，也不能沿用被写回的旧标签。
private def laterResult (writes : Bool) : Bool :=
  let a : Active.State := {cases := [{facts := [(1,0)]},{holes := [2],facts := [(1,1)]}]}
  let op := Op.invoke token (if writes then [(.update,1)] else []) none none []
  let b := Active.incoming a op [{holes := [5],facts := [(4,1)]},{facts := [(4,0)]}] []
  let c := Active.choose {b with top := .decision 1 0} true
  c.possible.contains 2 == writes && c.possible.contains 5

#guard laterResult true && laterResult false

-- 同一段独占写回，调用方只在标签为 0 时读取。
-- 活对象、未激活的良性分支、伪造的标签三者必须能区分。
private def tagged (live : Bool) (tag : Int) : Array Procedure :=
  let old := if live then [Op.vacant 2 2] else [.push 42,.fresh 2 2 "x"]
  let new := if live then [Op.push 42,.fresh 2 2 "x"] else [.vacant 2 2]
  let left : Code := .block [.mem (.read 2) "payload"]
  let right : Code := .block [.push 42]
  let root : Procedure := {(caller .update .owned 2) with
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap",.push 0,.set 4] ++ old ++
      [.invoke token [(.update,4),(.owned,2)] none none [],.drop,
       .get 4,.push 0,.binary token .eq (IntTarget.range {} .i32)]))
      (.seq (.branch left right) (.seq (.block [.ret,.mem (.free 2) "x",.mem (.free 0) "heap"])
        (.exit .returned)))}
  let child : Procedure := {(callee .update .owned) with
    code := .seq (.block ([.port (.create 0 0 0),.port (.create 2 2 0),.mem (.free 2) "x"] ++ new ++
      [.push tag,.set 1,.push 0,.ret,.port (.free 2),.port (.free 0)])) (.exit .returned)}
  #[root,child]

#guard reports (tagged true 0) []
#guard reports (tagged false 1) []
#guard reports (tagged false 0) [2]
#guard let ps := tagged false 1
       let t := Active.infer ps
       !ps.all (Active.validate {t with replies := []})

-- 写回目标重复，或者它同时又接收一个结果，旧事实都必须撤销。
#guard (Active.updateFields [] [(1,1),(2,7)] [] 1 [(.update,5),(.update,5)]).facts == [(5,7)]
#guard (Active.updateFields [] [(1,1)] [5] 1 [(.update,5)]).facts.isEmpty

end Accord.Tests.CallEntry
