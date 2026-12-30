import Accord.Interpreter

/-! 模拟手写最终 IR。两条路径都通过旧的端口和投影检查，区别只在于
    将活子对象拆回普通列，还是伪装成不计额度的默认堆。 -/
open Accord

private def unbox (asRoot : Bool) : Array Procedure :=
  let fields := [(2,Ty.cell .i32)]
  let take : List Op := if asRoot then
      [.port (.free 1),.mem (.free 0) "heap",.openCell 1 [(0,.cell .i32)] [0],
       .port (.create 1 1 0),.mem (.free 1) "box",.mem (.free 0) "child"]
    else [.openCell 1 fields [2],.mem (.free 2) "child",.mem (.free 1) "box",.mem (.free 0) "heap"]
  let ops : List Op := [.push 0,.mem (.create 0 0 0) "heap",.push 0,.fresh 1 1 "box",
    .push 7,.fresh 2 2 "child",.seal 1 fields] ++ take ++ [.push 42,.ret]
  #[⟨"main",0,[],[],none,.seq (.block ops) (.exit .returned),#[],[],{}⟩]

private def refused {α} (r : Check α) (kind : String) : Bool :=
  match r with
  | .error e => e.startsWith kind
  | .ok _ => false

private def good (tr : Bool) (limit : Option Nat) : Bool :=
  match interpret (unbox false) tr 1000 limit with
  | .ok out => out.value == 42
  | _ => false

#guard [false,true].all fun b =>
  (checkProcedures (unbox b)).isOk && (ExitPorts.main (unbox b)).isOk
#guard (ResourceCheck.certify (unbox false)).isOk
#guard [false,true].all fun tr => good tr (some 2) && good tr none
#guard refused (interpret (unbox false) false 1000 (some 1)) "OOM:"
#guard refused (interpret (unbox true) false 1000 (some 2)) "LEAK: 分配预算未恢复"
#guard refused (ResourceCheck.certify (unbox true)) "RESOURCE_ROOT: main"

private def layout : CellLayout := { size := 8, alignment := 8 }
private def callee : Token := { text := "child", line := 1, col := 1 }

#guard [Op.seal 1 [(0,.cell .i32)],.openCell 1 [(0,.cell .i32)] [0],
  .elements (.append 1 0 (.cell .i32)) layout,.elements (.take 1 0 (.cell .i32) 1) layout,
  .invoke callee [] (some 0) none [0],.invoke callee [] none (some [(0,.cell .i32)]) [0],
  .mem (.move 0 1) "src",.mem (.move 1 0) "dst"].all (fun op => !ResourceCheck.reserved op)
#guard [Op.seal 1 [(0,.i32)],.openCell 1 [(0,.i32)] [],.mem (.create 0 0 0) "heap",
  .elements (.append 1 0 .i32) layout,.mem (.free 0) "heap"].all ResourceCheck.reserved

def main : IO Unit := IO.println "quota: nested transfer, exact limit, OOM and reserved root OK"
