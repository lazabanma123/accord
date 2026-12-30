import Accord.Interpreter

/-! 调用入口的正反例。保持同一指令顺序，只变更形参权限、实参或过程表。 -/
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
  let f : Frame := {exec := {fuel := 256,events := none}}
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

end Accord.Tests.CallEntry
