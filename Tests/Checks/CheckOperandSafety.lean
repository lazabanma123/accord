import Accord.Proof.OperandSafety
import Accord.Source

/-! 运行 lake env lean --run Tests/Checks/CheckOperandSafety.lean。
    投影相同、栈高相同的记录不能冒充标量。每个反例都直接检查 IR。 -/
open Accord

private def program (code : Code) : Array Procedure :=
  #[⟨"main",0,[],[],none,code,#[],[],{}⟩]

private def checked (xs : List Op) : Bool := OperandSafety.Calls.check (program (.block xs))

private def newRoot := Op.mem (.create 0 0 0) "heap"
private def write := Op.mem (.write 1 0) "a"
private def create := Op.fresh 1 1 "a"

#guard checked [.push 0,newRoot,.push 7,create,.push 42,write]
#guard checked [.push 7,.acquire 1 1 "a"]
#guard !checked [.pack 0,newRoot]
#guard !checked [.push 0,newRoot,.push 0,newRoot]
#guard !checked [.push 0,newRoot,.push 7,.mem (.create 1 0 0) "alias"]
#guard !checked [.pack 0,create]
#guard !checked [.text (.literal "bad"),write]
#guard !checked [.push 1,.set 2,.pack 0,.set 2,.get 2,.acquire 1 1 "a"]
#guard !checked [.push 3,.set 2,.push 0,.set 2,.get 2,write,write]
#guard !OperandSafety.Calls.check (program (.seq (.block [.push 7]) (.branch (.block [create]) (.block []))))
#guard !OperandSafety.Calls.check (program (.seq (.block [.push 7]) (.loop [.push 1] (.block [write]))))

private def tk : Token := {text := "target",line := 1,col := 1}

-- 故意伪造代码生成提示。仅第一列普通实参和实际返回语句才能影响验收。
private def target (arity : Nat) (body : List Op) : Procedure :=
  { name := "target", arity, widths := List.replicate arity 1
    modes := List.replicate arity .value, output := none, warnings := #[]
    code := .seq (.block body) (.exit .returned)
    numbers := {result := true, ids := .ofList [1,2]} }

private def sends (arg : Op) := OperandSafety.Calls.check <|
  (program (.block [arg,.push 2,.invoke tk [(.value,0),(.value,0)] none none []])).push
    (target 2 [.get 1,create,.push 0,.ret])

private def receives (v : Op) := OperandSafety.Calls.check <|
  (program (.block [.invoke tk [] none none [],create])).push (target 0 [v,.ret])

private def curried (v : Op) := OperandSafety.Calls.check <|
  (program (.block [.function "target" 0,v,.apply tk 1,.push 2,.apply tk 1,create])).push
    (target 2 [.get 1,.ret])

private def callback (v : Op) := OperandSafety.Calls.check <|
  (program (.block [.worker tk "target",.push 2,.apply tk 1,create])).push (target 1 [v,.ret])

#guard sends (.push 1)
#guard !sends (.pack 0)
#guard receives (.push 1)
#guard !receives (.pack 0)
#guard curried (.push 1)
#guard !curried (.pack 0)
#guard callback (.get 1)
#guard !callback (.pack 0)

-- main 经 relay 把 target 传给 apply。每轮按更新后的参数标记重新计算调用点的栈状态。
-- 最终返回标量可以创建资源，返回同栈高的记录则必须拒绝。
private def relayChain (value : Op) : Array Procedure :=
  let send := fun name => Op.invoke {tk with text := name} [(.value,0)] none none []
  let relay := {target 1 [.get 1,send "apply",.ret] with name := "relay"}
  let applyFn := {target 1 [.get 1,.push 7,.apply tk 1,.ret] with name := "apply"}
  program (.block [.function "target" 0,send "relay",create]) ++
    #[relay,applyFn,target 1 [value,.ret]]

#guard OperandSafety.Calls.check (relayChain (.get 1))
#guard !OperandSafety.Calls.check (relayChain (.pack 0))

-- 循环条件中的函数值和任务入口都必须计入间接调用目标。
private def loopCallback (entry arg : Op) :=
  let root := program (.loop [entry,arg,.apply tk 1] (.block []))
  OperandSafety.Calls.check <| root.push (target 1 [.get 1,create,.push 0,.ret])

#guard loopCallback (.function "target" 0) (.push 1)
#guard !loopCallback (.function "target" 0) (.pack 0)
#guard loopCallback (.worker tk "target") (.push 1)
#guard !loopCallback (.worker tk "target") (.pack 0)

-- 两个不同种类的实参。每次调用、分两次调用、建闭包时先捕获一项，都按同一顺序装入。
private def pickArg (position : Nat) (xs : List Op) :=
  OperandSafety.Calls.check <| (program (.block (xs ++ [create]))).push
    (target 2 [.get position,.ret])

private def together := [Op.function "target" 0,.push 7,.function "target" 0,.apply tk 2]
private def gradual := [Op.function "target" 0,.push 7,.apply tk 1,.function "target" 0,.apply tk 1]
private def closing := [Op.push 7,.function "target" 1,.function "target" 0,.apply tk 1]
#guard pickArg 1 together
#guard !pickArg 2 together
#guard pickArg 1 gradual
#guard !pickArg 2 gradual
#guard pickArg 1 closing
#guard !pickArg 2 closing
#guard !checked [.function "target" 0,create]
#guard !pickArg 1 [.function "target" 0,.push 7,.apply tk 1]

private def returnedFn (value : Op) :=
  let producer : Procedure := {target 0 [value,.function "target" 1,.ret] with name := "maker"}
  OperandSafety.Calls.check <|
    ((program (.block [.function "maker" 0,.apply tk 0,.apply tk 0,create])).push
      producer).push (target 1 [.get 1,.ret])

#guard returnedFn (.push 7)
#guard !returnedFn (.function "maker" 0)
#guard !returnedFn (.pack 0)

-- 第三列由所有实际 pack 决定，不能只采信读取点的字段编号。
private def record (field : Op) :=
  checked [.push 1,.pack 0,field,.push 4,.pack 4,.field 2,write]

#guard record (.push 3)
#guard !record (.pack 0)
#guard !checked [.push 1,.pack 1,.field 0,write,.pack 0,.pack 1]

-- 标签不匹配的记录占位可安全跳过。测试前重写任一列、返回时覆盖或重名都要拒绝。
private def conditional (tag : Int) (value : Op) (later : List Op := [])
    (outputs : List (Nat × Ty) := [(3,.i32),(4,.i32)]) (after : List Op := []) (read : Nat := 4) :=
  let ops : List Op := [.invoke tk [] none (some outputs) []] ++ later ++
    [.get 3,.push 0,.binary tk .eq ⟨-99,99⟩]
  let body : List Op := [.push tag,.set 1,value,.set 2,.gather [(1,.i32),(2,.i32)]] ++ after ++
    [.push 0,.ret]
  OperandSafety.Calls.check <|
    (program (.seq (.block ops) (.branch (.block [.get read,write]) (.block [])))).push
      (target 0 body)

#guard conditional 0 (.push 1)
#guard conditional 1 (.pack 0)
#guard !conditional 0 (.pack 0)
#guard !conditional 1 (.pack 0) [.push 0,.set 3]
#guard !conditional 0 (.push 1) [.pack 0,.set 4]
#guard !conditional 0 (.push 1) (outputs := [(3,.i32),(3,.i32)]) (read := 3)
#guard !conditional 0 (.push 1) (outputs := [(3,.i32),(4,.i32),(4,.i32)])
#guard !conditional 0 (.push 1) (after := [.pack 0,.set 2])

private def variant (value : Op) : Array Procedure :=
  program (.seq (.block [.push 0,newRoot,value,create,.mem (.free 1) "a",.mem (.free 0) "heap",
    .push 42,.ret]) (.exit .returned))

-- 第一轮把下一个载荷写入变量 2，第二轮再从同一个名字创建。
-- 仅改写回值的种类。投影、变量名、调用深度和值栈高度都相同。
private def carried (value : Op) : Array Procedure :=
  let finish : Code := .seq (.block [.mem (.free 0) "heap",.push 42,.ret]) (.exit .returned)
  let update : Code := .block [value,.set 2,.push 0,.set 3]
  let body : Code := .seq (.block [.get 2,create,.mem (.free 1) "a",.get 3])
    (.branch update finish)
  program (.seq (.block [.push 0,newRoot,.push 7,.set 2,.push 1,.set 3])
    (.seq (.loop [.push 1] body) finish))

private def verifyLoop : IO Unit := do
  let good ← IO.ofExcept (checkProcedures (carried (.push 3)))
  let _ ← IO.ofExcept (ResourceCheck.certify good.items)
  let run ← IO.ofExcept (interpret good.items true 200 none)
  unless run.value == 42 && run.events == #["C heap","C a = 7","F a","C a = 3","F a","F heap"] do
    throw (IO.userError "第二轮创建未使用第一轮写回的标量")
  let bad ← IO.ofExcept (checkProcedures (carried (.pack 0)))
  let .error msg := ResourceCheck.certify bad.items | throw (IO.userError "回边记录冒充了标量")
  let .error raw := interpret bad.items | throw (IO.userError "未触发第二轮操作数错误")
  unless msg.startsWith "RESOURCE_INPUT: main" && raw.contains "需要标量" do
    throw (IO.userError s!"{msg} / {raw}")

-- 分支只有两边都提供标量时才能继续创建。
private def merged (value : Op) : Array Procedure :=
  program (.seq (.block [.push 0,newRoot,.push 1])
    (.seq (.branch (.block [.push 7,.set 2]) (.block [value,.set 2]))
      (.seq (.block [.get 2,create,.mem (.free 1) "a",.mem (.free 0) "heap",.push 42,.ret])
        (.exit .returned))))

#guard OperandSafety.Calls.check (merged (.push 3))
#guard !OperandSafety.Calls.check (merged (.pack 0))

def main : IO Unit := do
  verifyLoop
  let good ← IO.ofExcept (checkProcedures (variant (.push 7)))
  let bad ← IO.ofExcept (checkProcedures (variant (.pack 0)))
  unless OperandSafety.Calls.check good.items && !OperandSafety.Calls.check bad.items do
    throw (IO.userError "栈高相同的空记录与标量没有区分")
  let _ ← IO.ofExcept (ResourceCheck.certify good.items)
  let .error msg := ResourceCheck.certify bad.items | throw (IO.userError "记录通过整表复核")
  unless msg.startsWith "RESOURCE_INPUT: main" do throw (IO.userError msg)
  let result ← IO.ofExcept (interpret good.items)
  unless result.value == 42 do throw (IO.userError "标量样本结果错误")
  let .error why := interpret bad.items | throw (IO.userError "记录载荷未触发解释器中断")
  unless why.contains "需要标量" do throw (IO.userError why)
  for name in ["bump","allocator","arena","vec","vec-owned","try-new","owned-list","move",
      "tasks","ffi-device","positive","primitives/counted","primitives/atomic-slot"] do
    let p ← IO.ofExcept (checkProgram (← SourceText.load s!"examples/{name}.ac")
      (grants := ["Audio","Thread","IO"]))
    unless OperandSafety.Calls.check p.code.items do throw (IO.userError s!"标量复核回归 {name}")
    discard (IO.ofExcept p.run)
  for name in ["apply-frame","calls-owned","f64","math-task","parallel88-fold","parallel88-group"] do
    let p ← IO.ofExcept (checkProgram (← SourceText.load s!"Tests/fixtures/{name}.ac")
      (grants := ["Thread"]))
    let out ← IO.ofExcept (p.run false 1000000)
    unless out.value == 42 do throw (IO.userError s!"{name} 结果错误 {out.value}")
  IO.println "operand safety OK"
