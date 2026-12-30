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

end Accord.Tests.CallEntry
