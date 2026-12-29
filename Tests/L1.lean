import SHITalgebra.Derived.Models

namespace SHITalgebra.L1Tests
open L1 L1.Spawn

-- 同一外层资源跨过判断、内层临时资源、独占移交和循环回边。
def body : Stmt :=
  .branch 1
    (.scope 3 11 5 (some 7) (.lend 1 2 (.seq (.invoke 8) (.write 2 0))))
    (.write 1 0)

def sample : Stmt := .scope 1 10 1 (some 9) (.seq (.loop 1 body) (.read 1))
def oneRound : List Owner.Instr :=
  [.create 1 10 1, .read 1, .read 1, .create 3 11 5, .move 1 2,
   .write 2 0, .move 2 1, .free 3, .read 1, .read 1, .free 1]

theorem one_run : Run sample oneRound [8,7,9] := by
  have step : Run body [.read 1,.create 3 11 5,.move 1 2,.write 2 0,.move 2 1,.free 3] [8,7] :=
    .left (.scope (.lend (.seq .invoke .write)))
  exact .scope (.seq (.again step .stop) .read)

def replay := do
  let (_,h) ← Owner.run oneRound
  return (h.acc,h.epoch 10,h.epoch 11,h.data 10,h.data 11)

#guard accepts [7,8,9] sample
#guard (E.Capability.check [7,8,9] (lower sample)).isSome
#guard (E.check [] (.part (.core (lower sample).resources))).isSome
#guard replay == some (0,1,1,none,none)
example := L1.closed (host := [7,8,9]) (by rfl) one_run

-- 独立运行两套检查。即使只在一个分支上出错也必须拒绝。
def rejected (keys : List E.Capability.Key) (p : Stmt) :=
  !(accepts keys p) && (E.Capability.check keys (lower p)).isNone

#guard rejected [8,9] sample
#guard rejected [7,8] sample
#guard rejected [7,9] sample
#guard rejected [] (.scope 1 0 1 none (.branch 1 .skip (.lend 1 2 (.read 1))))
#guard rejected [] (.scope 1 0 1 none (.lend 1 2 (.scope 1 0 2 none .skip)))
#guard rejected [] (.scope 1 0 1 none (.lend 1 1 .skip))
#guard rejected [] (.loop 1 .skip)
#guard rejected [] (.seq (.scope 1 0 1 none .skip) (.read 1))
#guard accepts [] (.scope 1 0 1 none (.lend 1 2 (.scope 1 3 2 none (.read 2))))

-- 子任务只获 8，父任务只获 9。只有父任务可以清理原资源。
def returned : Job :=
  ⟨1,10,1,some 9,.seq (.invoke 8) (.write 1 2),some (.read 1),.read 1⟩
def dropped : Job := { returned with afterJoin := none }

#guard checkBoth returned [9] [8]
#guard !checkBoth dropped [9] [8]
#guard checkBoth dropped [9] [8,9]
#guard !checkBoth returned [8,9] []
#guard !checkBoth { returned with work := .scope 2 11 1 (some 9) .skip } [9] [8]
-- 只在启动失败时漏授权。仅检查启动成功会错误地放行。
#guard (E.Capability.check (grants [] [8,9]) (lower (dropped.path true))).isSome
#guard !checkBoth dropped [] [8,9]
-- 直接给未标位置的程序做授权并集会放行，作为对照。
#guard (E.Capability.check [8,9] (lower (.scope 1 10 1 (some 9) dropped.work))).isSome

theorem success : Run (returned.path true)
    [.create 1 10 1,.write 1 2,.read 1,.free 1] [mark .child 8,mark .parent 9] :=
  .scope (.seq (.seq .invoke .write) .read)
theorem failure : Run (returned.path false)
    [.create 1 10 1,.read 1,.free 1] [mark .parent 9] := .scope .read
example := path_closed (parent := [9]) (child := [8]) (by rfl) success
example := path_closed (parent := [9]) (child := [8]) (by rfl) failure

end SHITalgebra.L1Tests

namespace SHITalgebra.L1ResultTests
open Owner L1.Result

-- 两种条件输入。失败立即返回，成功才改写载荷。外层按标签分派。
def call (initial : Nat) : Call :=
  ⟨1,2,10,initial,some 7,⟨.seq (.invoke 8) (.read 2),.invoke 9⟩⟩
def body : Tail := .branch 1 (.ret .err) (.step (.write 1 42) (.ret .ok))
def yes : List Instr := [.read 1,.write 1 42]
def no : List Instr := [.read 1]
theorem ok_path : Reaches body .ok yes [] := .right (.step .write .ret)
theorem err_path : Reaches body .err no [] := .left .ret

def keys := [7,8,9]
example := checked (host := keys) (c := call 0) (p := body) (by rfl)
example := at_return (host := keys) (c := call 0) (by rfl) ok_path
example := at_return (host := keys) (c := call 1) (by rfl) err_path
example := closed (host := keys) (c := call 0) (by rfl) ok_path (.seq .invoke .read)
example := closed (host := keys) (c := call 1) (by rfl) err_path .invoke

-- 观察顺序依次为旧名、返回名、槽内容、世代。Err 不产生空载荷的假槽。
def observe (c : Call) (trace : List Instr) (tag : Dispatch.Tag) := do
  let (out,h) ← Owner.run (before c trace ++ [handoff c tag])
  return (out c.src, out c.dst, h.data c.slot, h.epoch c.slot)
#guard observe (call 0) yes .ok == some (none,some 10,some 42,0)
#guard observe (call 1) no .err == some (none,none,none,1)

def finish (c : Call) (trace use : List Instr) (tag : Dispatch.Tag) := do
  let (_,h) ← Owner.run (before c trace ++ suffixOps c use tag)
  return (h.acc,h.data c.slot,h.epoch c.slot)
#guard finish (call 0) yes [.read 2] .ok == some (42,none,1)
#guard finish (call 1) no [] .err == some (1,none,1)
#guard suffixKeys (call 0) [8] .ok == [8,7]
#guard suffixKeys (call 1) [9] .err == [7,9]
#guard (E.Capability.check keys (compile (call 0) body)).isSome

def rejected (host : List Nat) (c : Call) :=
  !(accepts host c body) && (E.Capability.check host (compile c body)).isNone
#guard rejected [8,9] (call 0)
#guard rejected [7,9] (call 1)
#guard rejected [7,8] (call 0)
#guard rejected keys { call 0 with handlers := ⟨.read 1,.skip⟩ }
#guard rejected keys { call 0 with handlers := ⟨.read 2,.read 2⟩ }
#guard rejected keys { call 0 with dst := 1 }
-- 若在调用者处理前强行汇合，两个出口的所有者绑定不同。
def premature (right : Instr) :=
  E.build Frame.start (.seq (.block [.create 1 10 0])
    (.branch (.block [.move 1 2]) (.block [right])))
#guard (premature (.move 1 2)).isSome
#guard (premature (.free 1)).isNone

end SHITalgebra.L1ResultTests

namespace SHITalgebra.L1UnwindTests
open Owner L1.Unwind
open Owner.Creation (Event)
open Owner.Dispatch (Cases)

-- 外层 Arena，中层 Pool，内层 Buffer。临时对象 4 也使用 Pool。
-- 字段顺序刻意与安全清理顺序不同，Err 交回独立的错误缓冲区。
def outer : List Event := [.root 1 10 10 .allocator,.root 5 50 99 .value]
def middle : List Event := [.alloc 2 20 20 .allocator 1]
def inner (flag : Nat) : List Event :=
  [.alloc 3 30 42 .value 2,.alloc 4 40 flag .value 2]
def caller : Cases Handler :=
  ⟨⟨.pair (.owned 11) (.pair (.owned 13) (.owned 12)), .seq (.invoke 7) (.read 13)⟩,
   ⟨.owned 15,.read 15⟩⟩
def payload : Aggregate.Value := .pair (.owned 1) (.pair (.owned 3) (.owned 2))
def fnBody (flag : Nat) (v : Aggregate.Value := payload) : Body :=
  .scope outer (.scope middle (.scope (inner flag)
    (.branch 4 (.ret .err (.owned 5)) (.ret .ok v))))

def passes (hs : Cases Handler) (b : Body) : Bool :=
  match compile [7] hs b with
  | none => false
  | some p => (E.Capability.check [7] p.code).isSome

-- 从 E 返回的计划提取所选路径。该例仅有一个条件，两个处理器均无内部分支。
def blocks (failed : Bool) : E.Plan → Option (List (List Instr))
  | .block ops => some [ops]
  | .seq l r => return (← blocks failed l) ++ (← blocks failed r)
  | .branch l r => if failed then blocks failed l else blocks failed r
  | _ => none

def selectedBlocks (failed : Bool) := do
  let piece ← compile [7] caller (fnBody failed.toNat)
  let plan ← E.Capability.check [7] piece.code
  blocks failed plan

def replay (failed : Bool) := do
  let chunks ← selectedBlocks failed
  -- 三段创建、一次判断、一次返回交接。处理器尚未开始。
  let (env,h) ← Owner.run ((chunks.take 5).flatten)
  let (_,last) ← Owner.run chunks.flatten
  let slots := [10,20,30,40,50]
  return ([11,12,13,15].map env,slots.map h.epoch,last.acc,slots.map last.epoch)

#guard passes caller (fnBody 0)
#guard replay false == some ([some 10,some 20,some 30,none],[0,0,0,1,1],42,[1,1,1,1,1])
#guard replay true == some ([none,none,none,some 50],[1,1,1,1,0],99,[1,1,1,1,1])
def released (failed : Bool) : Option (List Owner.Name) := do
  let chunks ← selectedBlocks failed
  return chunks.flatten.filterMap fun
    | Instr.free x => some x
    | _ => none
#guard released false == some [4,5,13,12,11]
#guard released true == some [4,3,2,1,15]
#guard (compile [] caller (fnBody 1)).isNone
#guard !passes {caller with err := ⟨.owned 15,.read 13⟩} (fnBody 0)
#guard !passes {caller with ok := {caller.ok with body := .read 3}} (fnBody 1)
#guard !passes caller (fnBody 0 (.pair (.owned 1) (.pair (.owned 3) (.owned 3))))
#guard !passes caller (fnBody 0 (.pair (.pair (.owned 1) (.owned 3)) (.owned 2)))

-- 保持两侧形状一致，只漏掉祖先。单独交出 Buffer 与 Pool 仍然不够。
def missing : Cases Handler :=
  {caller with ok := ⟨.pair (.owned 13) (.owned 12),.read 13⟩}
#guard !passes missing (fnBody 1 (.pair (.owned 3) (.owned 2)))
-- 两臂可以复用同一名字和槽位，未进入的兄弟作用域不能贡献返回字段。
def sibling (right : List Event) : Body :=
  .scope outer (.branch 5
    (.scope [.root 6 60 10 .value] (.ret .err (.owned 6)))
    (.scope right (.ret .err (.owned 6))))
#guard passes caller (sibling [.root 6 60 20 .value])
#guard !passes caller (sibling [])
-- 不移交任何资源时，沿途清理全部活槽。
#guard passes ⟨⟨.plain,.skip⟩,⟨.plain,.skip⟩⟩
  (.scope outer (.scope middle (.scope (inner 0) (.ret .err .plain))))

def trace (n : Nat) :=
  outer.map Event.instr ++ (middle.map Event.instr ++ ((inner n).map Event.instr ++ [.read 4]))
theorem okPath : Path (fnBody 0) (trace 0) .ok payload :=
  .scope (.scope (.scope (.right .ret)))
theorem errPath : Path (fnBody 1) (trace 1) .err (.owned 5) :=
  .scope (.scope (.scope (.left .ret)))

example {p : Piece} (pass : compile [7] caller (fnBody 0) = some p) :=
  execution pass okPath (.seq .invoke .read)
example {p : Piece} (pass : compile [7] caller (fnBody 1) = some p) :=
  execution pass errPath .read

end SHITalgebra.L1UnwindTests

namespace SHITalgebra.L1ResumeTests
open Owner L1.Resume
open Owner.Creation (Event)
open Owner.Dispatch (Cases)
open SHITalgebra.L1.Unwind (Handler Piece)

-- 外层持有 Arena 与 Buffer。内层的临时槽在正常退出后立即复用；
-- 提前返回时同一个临时槽成为 Err 的载荷，必须连同 Arena 一起移交。
def outer : List Event := [.root 1 10 0 .allocator,.alloc 2 20 10 .value 1]
def temp (n : Nat) : List Event := [.alloc 3 30 n .value 1]
def update : List Event := [.move 2 6,.write 6 42,.move 6 2]
def later : List Event := [.read 2,.alloc 4 30 77 .value 1]
def pair (x : Name) : Aggregate.Value := .pair (.owned 1) (.owned x)
def caller : Cases Handler :=
  ⟨⟨.pair (.owned 11) (.owned 12), .seq (.invoke 7) (.read 12)⟩,
   ⟨.pair (.owned 11) (.owned 13), .read 13⟩⟩
def exampleFn (flag : Nat) (work : List Event := update) (tail : List Event := later) : Block :=
  .step outer (.scope
    (.step (temp flag) (.branch 3 (.ret .err (pair 3)) (.step work .done)))
    (.step tail (.ret .ok (pair 2))))

def passes (p : Block) : Bool :=
  match compile [7] caller p with
  | none => false
  | some c => (E.Capability.check [7] c.code).isSome

def instructions (failed : Bool) : Option (List Instr) := do
  let piece ← compile [7] caller (exampleFn (if failed then 99 else 0))
  let plan ← E.Capability.check [7] piece.code
  return (← L1UnwindTests.blocks failed plan).flatten

def replay (failed : Bool) := do
  let ops ← instructions failed
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,[10,20,30].map h.epoch)

#guard replay false == some (42,[3,4,12,11],[1,1,2])
#guard replay true == some (99,[2,13,11],[1,1,1])
#guard passes (exampleFn 0)
#guard (compile [] caller (exampleFn 99)).isNone
-- 活槽集合相同，外层名字却指向了别的实例。拒绝后续无需分配的版本，
-- 避免将拒绝的原因混同于把普通 Buffer 当作分配器。
#guard !passes (exampleFn 0 [.move 1 6,.move 2 1,.move 6 2] [])
#guard !passes (exampleFn 0 [.move 2 6] [])
#guard !passes (exampleFn 0 update [.read 3])
#guard !passes (exampleFn 0 update [.alloc 4 20 77 .value 1])
#guard !passes (.step outer (.scope (.branch 2 (.ret .ok (pair 2)) .done) .done))
-- 两个正常出口可共用后续代码，内层的分配器不能在外层继续提供存储。
def nested (tail : List Event) : Block :=
  .step outer (.scope
    (.step [.alloc 7 70 1 .allocator 1] (.scope
      (.step [.alloc 8 80 0 .value 7] (.branch 8 .done (.step update .done)))
      (.step [.alloc 9 80 5 .value 7] .done)))
    (.step tail (.ret .ok (pair 2))))
#guard passes (nested [.alloc 10 70 0 .value 1])
#guard !passes (nested [.alloc 10 70 0 .value 7])

def common (flag : Nat) := outer.map Event.instr ++ ((temp flag).map Event.instr ++ [.read 3])
def normal := common 0 ++ (update.map Event.instr ++ later.map Event.instr)
theorem okRoute : Route (exampleFn 0) normal (some (.ok,pair 2)) :=
  .step (.resume (.step (.right (.step .done))) (.step .ret))
theorem errRoute : Route (exampleFn 99) (common 99) (some (.err,pair 3)) :=
  .step (.early (.step (.left .ret)))

example {p : Piece} (pass : compile [7] caller (exampleFn 0) = some p) :=
  execution pass okRoute (.seq .invoke .read)
example {p : Piece} (pass : compile [7] caller (exampleFn 99) = some p) :=
  execution pass errRoute .read

end SHITalgebra.L1ResumeTests

namespace SHITalgebra.L1LoopTests
open Owner
open Owner.Creation (Event)
open SHITalgebra.L1.Loop
open SHITalgebra.L1.Unwind (Handler Piece)
open SHITalgebra.L1ResumeTests (outer pair)

def caller : Dispatch.Cases Handler :=
  ⟨⟨.pair (.owned 11) (.owned 12),.read 12⟩,
   ⟨.pair (.owned 11) (.owned 13),.seq (.invoke 7) (.read 13)⟩⟩

def entry := outer ++ [Event.root 4 40 1 .value]
def first : List Event := [.alloc 3 30 99 .value 1]
def inner : List Event := [.alloc 5 50 7 .value 1]
def work : List Event := [.read 3,.write 2 42]
def later : List Event := [.read 1,.alloc 6 30 0 .value 1]
def normal : Body := .leave (.jump .fallthrough)
def again : Body := .leave (.jump .continueLoop)
def stop : Body := .leave (.jump .breakLoop)
def early : Body := .leave (.ret .err (pair 3))

-- 只在普通出块后执行 work。每次回边都要先释放 5 和 3。
def sample (go : Body := again) (halt : Body := stop) (err : Body := early) : Program :=
  ⟨entry,4,
    .step first (.scope
      (.step inner (.branch 2 (.branch 3 go normal) (.branch 5 halt err)))
      (.step work normal)),
    .step later (.ret .ok (pair 2))⟩

def plan (prog : Program) := do
  let q ← compile [7] caller prog
  E.Capability.check [7] q.code

-- 在 E 计划上按结构读取分支。每个选择恰好消费一次，循环次数只由回放给定。
def walk : E.Plan → List Bool → Option (List Instr × List Bool)
  | .block ops, bs => some (ops,bs)
  | .seq l r, bs => do
    let (a,tail) ← walk l bs
    let (b,rest) ← walk r tail
    return (a ++ b,rest)
  | .branch l _, true :: bs => walk l bs
  | .branch _ r, false :: bs => walk r bs
  | .loop body, bs => do
    let mut rest := bs
    let mut ops := []
    for _ in [:bs.length] do
      match rest with
      | true :: tail =>
        let (more,next) ← walk body tail
        ops := ops ++ more
        rest := next
      | false :: tail => return (ops,tail)
      | [] => none
    none
  | _, _ => none

def replay (bs : List Bool) := do
  let q ← plan (sample)
  let (ops,[]) ← walk q bs | none
  let (_,h) ← Owner.run ops
  let reads := ops.filterMap fun | Instr.read x => some x | _ => none
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,reads,freed,h.epoch 30,h.epoch 50)

-- 每次回边的第一个 true 进入 E.loop，第二位选 continue 或正常走完。
-- 退出 loop 后选择条件为假、break 或 return。
def zero := [false,true]
def viaBreak := [true,true,true,false,false,false,true]
def viaReturn := [true,true,false,false,false]
#guard replay zero == some (10,[4,1,12],[6,4,12,11],1,0)
#guard replay viaBreak == some
  (42,[4,2,3,4,2,3,3,4,2,5,1,12],[5,3,5,3,5,3,6,4,12,11],4,3)
#guard replay viaReturn == some
  (99,[4,2,3,4,2,5,13],[5,3,5,4,2,13,11],2,2)

#guard (plan {sample with body := stop}).isSome
#guard (plan {sample with body := again}).isSome
#guard (plan {sample with body := .step first early}).isSome
#guard (plan {sample with body := .step first early, after := .done}).isNone
#guard (plan {sample with body := early}).isNone
#guard (plan {sample with test := 3}).isNone
#guard (plan {sample with after := .done}).isNone
#guard (plan {sample with after := .step [.read 3] (.ret .ok (pair 2))}).isNone
#guard (plan (sample (.step [.move 2 8] again))).isNone
#guard (plan (sample again (.step [.move 2 8] stop))).isNone
-- 接收模式也去掉 Arena，确保拒绝来自分配依赖，不能仅靠形状不匹配。
def missing := {caller with err := ⟨.owned 13,.read 13⟩}
#guard (compile [7] missing (sample again stop (.leave (.ret .err (.owned 3))))).isNone
#guard (compile [] caller sample).isNone

def front (cond : Name) := first.map Event.instr ++
  (inner.map Event.instr ++ [.read 2,.read cond])
theorem continued : Route sample.body (front 3) (.jump .continueLoop) :=
  .step (.jump (.step (.left (.left .leave))) (by intro h; cases h))
theorem fell : Route sample.body (front 3 ++ work.map Event.instr) (.jump .fallthrough) :=
  .step (.resume (.step (.left (.right .leave))) (.step .leave))
theorem stopped : Route sample.body (front 5) (.jump .breakLoop) :=
  .step (.jump (.step (.right (.left .leave))) (by intro h; cases h))
theorem returned : Route sample.body (front 5) (.ret .err (pair 3)) :=
  .step (.jump (.step (.right (.right .leave))) (by intro h; cases h))

def twice := front 3 ++ (.read 4 :: ((front 3 ++ work.map Event.instr) ++ [.read 4]))
theorem two : Rounds sample twice := .more continued (by decide) (.more fell (by decide) .zero)
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  safe_rounds pass two
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  execution pass (.run .zero (.stop (.step .ret))) .read
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  execution pass (.run two (.breakLoop stopped (.step .ret))) .read
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  execution pass (.run (.more continued (by decide) .zero) (.ret returned)) (.seq .invoke .read)

end SHITalgebra.L1LoopTests

namespace SHITalgebra.L1ControlTests
open Owner L1.Control
open Owner.Creation (Event)
open SHITalgebra.L1.Loop (Body Route)
open SHITalgebra.L1.Unwind (Piece)
open SHITalgebra.L1ResumeTests (pair)
open SHITalgebra.L1LoopTests (caller entry first inner work later normal stop again walk)

-- 4 是外层条件，3 是每轮创建的内层条件。5 是内层临时资源。
-- 内层 break 后必须能读 3，内层 return 则把 5 连同 1 交给调用者。
def early : Body := .leave (.ret .err (pair 5))
def last : Body := .step later (.leave (.ret .ok (pair 2)))
def inside (go halt err : Body) : Body :=
  .step inner (.branch 5 go (.branch 2 halt err))
def afterInner : Body := .step work (.branch 2 again stop)
def sample (go : Body := again) (halt : Body := stop) (err : Body := early)
    (next : Body := afterInner) : Body :=
  .step entry (.loop 4 (.step first (.loop 3 (inside go halt err) next)) last)

def plan (p : Body) := do
  let q ← compile [7] caller p
  E.Capability.check [7] q.code

def replay (p : Body) (choices : List Bool) := do
  let q ← plan p
  let (ops,[]) ← walk q choices | none
  let (_,h) ← Owner.run ops
  let reads := ops.filterMap fun | Instr.read x => some x | _ => none
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,reads,freed,h.epoch 30,h.epoch 50)

-- 一次外层回边。内层先 continue 再 break，随后外层 continue。
def back := [true,true,false,false]
def zero := [false,true]
def viaBreak := back ++ [false,false,false,false,true]
def viaReturn := back ++ [false,false,true,false,false,false]

#guard replay sample zero == some (10,[4,1,12],[6,4,12,11],1,0)
#guard replay sample [false,false,false,true] == some (42,[4,3,3,2,1,12],[3,6,4,12,11],2,0)
#guard replay sample viaBreak == some
  (42,[4,3,5,3,5,2,3,2,4,3,5,2,3,2,1,12],[5,5,3,5,3,6,4,12,11],3,3)
#guard replay sample viaReturn == some
  (7,[4,3,5,3,5,2,3,2,4,3,5,3,5,2,13],[5,5,3,5,3,4,2,13,11],2,4)

-- 不借助外层清理掩盖内层回边或出口的不平衡。
#guard (plan (sample (.step [.move 3 8] again))).isNone
#guard (plan (sample again (.step [.move 3 8] stop))).isNone
#guard (plan (sample again stop early (.step [.read 5] stop))).isNone
#guard (compile [] caller sample).isNone
#guard (plan (.step entry (.loop 4 (.loop 2 stop normal) normal))).isNone
#guard (plan (.step entry (.loop 4 stop (.branch 2 last again)))).isNone
#guard (plan (.step entry (.scope stop last))).isNone
#guard (plan (.step entry (.loop 4 (.step first (.loop 3 normal normal)) last))).isSome

def serial : Body := .step entry (.loop 4 stop (.loop 2 stop last))
#guard replay serial [false,false] == some (10,[4,2,1,12],[6,4,12,11],1,0)
def triple : Body := .step entry (.loop 4 (.step first (.loop 3
  (.step inner (.loop 5 (.leave (.ret .err (pair 5))) stop)) stop)) last)
#guard replay triple [false,false,false] == some (7,[4,3,5,13],[3,4,2,13,11],1,1)
#guard replay triple [false,false,true] == some (10,[4,3,5,1,12],[5,3,6,4,12,11],2,1)

def one := inner.map Event.instr ++ [.read 5]
def two := one ++ [.read 2]
def takeBack := first.map Event.instr ++ (.read 3 :: (one ++ (.read 3 ::
  (two ++ (work.map Event.instr ++ [.read 2])))))
def takeBreak := first.map Event.instr ++ (.read 3 ::
  (two ++ (work.map Event.instr ++ [.read 2])))
def takeReturn := first.map Event.instr ++ (.read 3 :: (one ++ (.read 3 :: two)))
def iteration := Body.step first (.loop 3 (inside again stop early) afterInner)

theorem outerAgain : Route iteration takeBack (.jump .continueLoop) :=
  .step (.loopAgain (.step (.left .leave)) (by decide)
    (.loopBreak (.step (.right (.left .leave))) (.step (.left .leave))))
theorem outerBreak : Route iteration takeBreak (.jump .breakLoop) :=
  .step (.loopBreak (.step (.right (.left .leave))) (.step (.right .leave)))
theorem outerReturn : Route iteration takeReturn (.ret .err (pair 5)) :=
  .step (.loopAgain (.step (.left .leave)) (by decide)
    (.loopReturn (.step (.right (.right .leave)))))

def front (rest : List Instr) := entry.map Event.instr ++ (.read 4 :: (takeBack ++ (.read 4 :: rest)))
theorem success : Route sample (front (takeBreak ++ later.map Event.instr)) (.ret .ok (pair 2)) :=
  .step (.loopAgain outerAgain (by decide) (.loopBreak outerBreak (.step .leave)))
theorem failure : Route sample (front takeReturn) (.ret .err (pair 5)) :=
  .step (.loopAgain outerAgain (by decide) (.loopReturn outerReturn))

example {q : Piece} (pass : compile [7] caller sample = some q) :=
  execution pass success .read
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  execution pass failure (.seq .invoke .read)
example {q : Piece} (pass : compile [7] caller sample = some q) :=
  safe_prefix pass failure

end SHITalgebra.L1ControlTests

namespace SHITalgebra.L1CallsTests
open Owner L1.Calls
open SHITalgebra.L1ResumeTests (outer pair caller)
open SHITalgebra.L1LoopTests (walk stop)

-- 形参 0 与本帧局部名、局部槽分表。特意重用调用者的名字 3 和槽号 20。
def procs (j : Fin 3) : Proc 3 :=
  if j = 0 then .write 0 17 .ret
  else if j = 1 then
    .init 3 20 99 (.write 0 84 (.branch 0 (.call 2 (.read 3 .ret)) .ret))
  else .write 0 42 (.branch 0 (.call 1 .ret) .ret)

def tail : L1.Loop.Body :=
  .loop 3 (.step [.read 8] stop) (.leave (.ret .ok (pair 8)))
def sample : Program 3 :=
  ⟨procs,outer ++ [.move 2 8,.root 3 30 7 .value],[⟨0,8⟩,⟨1,8⟩],tail⟩
def direct := [false,false]
def nested := List.replicate 5 true
def complete := [direct,nested ++ List.replicate 6 false]

def pause {n} (p : Program n) (bits : List (List Bool)) := do
  let q ← compile [7] caller p
  let .paused waiting active ← observe p q bits | none
  return (waiting.env 8,waiting.heap.data 20,waiting.heap.data 30,active.stack.length,
    active.arg.env 0,active.arg.env 1,active.arg.env active.stack.length,active.arg.heap.data 20)

def replay (p : Program 3) (bits : List (List Bool)) (path : List Bool) := do
  let q ← compile [7] caller p
  let .done h es ← observe p q bits | none
  let plan ← E.Capability.check [7] (q.instantiate p.ops es).code
  let (ops,[]) ← walk plan path | none
  let (_,k) ← Owner.run ops
  let writes := es.filterMap fun | Creation.Event.write x v => some (x,v) | _ => none
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (writes,h.data 20,h.data 30,k.acc,k.epoch 20,freed)

#guard pause sample [direct,nested] == some (none,none,some 7,2,none,none,some 20,some 84)
#guard replay sample [direct,nested] [true] == none
#guard replay {sample with calls := [⟨0,8⟩]} [direct] [true] ==
  some ([(8,17)],some 17,some 7,17,1,[3,12,11])
#guard replay sample complete [false] ==
  some ([(8,17),(8,42)],some 42,some 7,42,1,[3,12,11])
-- 1 → 2 → 1，最后写入的是最深一帧的 84。三个调用帧只形成一次对外写回。
def cycleBits := [direct,List.replicate 9 true ++ List.replicate 8 false]
#guard replay sample cycleBits [true] ==
  some ([(8,17),(8,84)],some 84,some 7,84,1,[3,12,11])

def selfCall : Program 1 := ⟨fun _ => .call 0 .ret,sample.setup,[⟨0,8⟩],tail⟩
def staticOK {n} (p : Program n) : Bool :=
  match compile [7] caller p with
  | none => false
  | some q => (E.Capability.check [7] (q.instantiate p.ops p.template).code).isSome
#guard staticOK selfCall
#guard staticOK sample
#guard pause selfCall [List.replicate 100 true] ==
  some (none,none,some 7,101,none,none,some 20,some 10)

#guard (compile [7] caller {sample with calls := [⟨0,2⟩]}).isNone
#guard (compile [7] caller {sample with calls := [⟨0,1⟩]}).isNone
#guard (compile [7] caller {sample with defs := fun _ => .move 0 4 .ret}).isNone
#guard (compile [7] caller {sample with defs := fun _ => .init 0 40 1 .ret}).isNone
#guard (compile [7] caller {sample with defs := fun _ => .branch 0 .ret (.read 3 .ret)}).isNone
#guard (compile [7] caller {sample with after := .step [.read 2] tail}).isNone
#guard (compile [] caller sample).isNone

theorem path : L1.Loop.Route tail [.read 3,.read 8] (.ret .ok (pair 8)) :=
  .loopBreak (.step .leave) .leave
example {q : Plan} {h : Heap} {es : List Creation.Event}
    (pass : compile [7] caller sample = some q)
    (ran : observe sample q complete = some (.done h es)) :=
  execution pass ran path (.seq .invoke .read)
example {q : Plan} {h : Heap} {es : List Creation.Event}
    (pass : compile [7] caller sample = some q)
    (ran : observe sample q complete = some (.done h es)) :=
  after_safe pass ran path

end SHITalgebra.L1CallsTests

namespace SHITalgebra.L1CallFlowTests
open Owner L1.CallFlow
open SHITalgebra.L1ResumeTests (caller outer pair)
open SHITalgebra.L1CallsTests (procs nested direct)
open SHITalgebra.L1LoopTests (walk)

def entry := outer ++ [Creation.Event.root 3 30 1 .value]
def localOps : List Creation.Event := [.alloc 4 40 99 .value 1,.move 2 8]
def giveBack : List Creation.Event := [.move 8 2]
def first := (⟨1,8⟩ : L1.Calls.Request 3)
def second := (⟨0,8⟩ : L1.Calls.Request 3)
def iteration : Body 3 := .scope
  (.step localOps (.branch 3
    (.call first (.step giveBack (.leave (.jump .fallthrough))))
    (.call second (.leave (.ret .err (pair 8))))))
  (.branch 2 (.leave (.jump .continueLoop)) (.leave (.jump .breakLoop)))
def sample : Program 3 := ⟨procs,.step entry (.loop 3 iteration (.leave (.ret .ok (pair 2))))⟩

-- 同一语法位置，两轮的最后一次写入不同。槽 40 每轮重建。
def short := nested ++ List.replicate 6 false
def deep := List.replicate 9 true ++ List.replicate 8 false
def round (bits : List Bool) : Line 3 :=
  .seq (.close (.seq (.block localOps) (.seq (.read 3)
    (.seq (.call first bits) (.seq (.block giveBack) (.block [])))))) (.seq (.read 2) (.block []))
def viaReturn : Line 3 :=
  .seq (.block localOps) (.seq (.read 3) (.seq (.call second direct) (.block [])))
def again (bits : List Bool) (next : Line 3) : Line 3 :=
  .seq (.read 3) (.seq (.close (round bits)) next)
def two (bits : List Bool) : Line 3 :=
  .seq (.block entry) (again short (again bits (.block [])))
def early : Line 3 := .seq (.block entry) (again short (.seq (.read 3) viaReturn))

theorem continued (bits) : Route iteration (round bits) (.jump .continueLoop) :=
  .resume (.step (.left (.call (.step .leave)))) (.left .leave)
theorem stopped (bits) : Route iteration (round bits) (.jump .breakLoop) :=
  .resume (.step (.left (.call (.step .leave)))) (.right .leave)
theorem success (bits) : Route sample.body (two bits) (.ret .ok (pair 2)) :=
  .step (.loopAgain (continued short) (by decide) (.loopBreak (stopped bits) .leave))
theorem failure : Route sample.body early (.ret .err (pair 8)) :=
  .step (.loopAgain (continued short) (by decide)
    (.loopReturn (.jump (.step (.right (.call .leave))) (by intro eq; cases eq))))

def replay {a : Line 3} {t : Dispatch.Tag} {v : Aggregate.Value}
    (_path : Route sample.body a (.ret t v)) := do
  let template ← compile [7] caller sample
  let _ ← E.Capability.check [7] template.code
  let (q,.done h ops) ← observe sample a | none
  let actual ← finish [7] caller q t v ops
  let plan ← E.Capability.check [7] actual.code
  let (xs,[]) ← walk plan [] | none
  let (_,last) ← Owner.run xs
  let writes := xs.filterMap fun | Instr.write y v => some (y,v) | _ => none
  let freed := xs.filterMap fun | Instr.free y => some y | _ => none
  return (writes,h.data 20,last.acc,last.epoch 20,last.epoch 40,freed)

def pause := do
  let _ ← compile [7] caller sample
  let (_,.paused waiting active) ← observe sample (two nested) | none
  return (waiting.env 8,waiting.heap.data 20,waiting.heap.data 40,waiting.heap.epoch 40,
    active.stack.length,active.arg.heap.data 20)

#guard replay (success deep) ==
  some ([(8,42),(8,84)],some 84,84,1,2,[4,4,3,12,11])
#guard replay failure ==
  some ([(8,42),(8,17)],some 17,17,1,2,[4,4,3,13,11])
-- 第二轮调用暂停时，局部 4 还在，只有第一轮的槽 40 已释放。
#guard pause == some (none,none,some 99,1,2,some 84)
#guard replay (success nested) == none
#guard (compile [] caller sample).isNone

-- 仅写入分配器在原投影中能通过。即使退出循环时可以绕开调用，
-- 也不能让控制流中的任一调用点单独交出仍有子资源的分配器。
def checkArg (x : Name) : Program 3 :=
  ⟨procs,.step entry (.loop 3
    (.branch 3 (.leave (.jump .breakLoop)) (.call ⟨0,x⟩ (.leave (.jump .continueLoop))))
    (.leave (.ret .ok (pair 2))))⟩
#guard (L1.Control.compile [7] caller (checkArg 1).body.projected).isSome
#guard (compile [7] caller (checkArg 1)).isNone
#guard (compile [7] caller (checkArg 2)).isSome

def afterScope (x : Name) : Program 3 :=
  ⟨procs,.step entry (.scope
    (.step [.alloc 4 40 0 .value 1] (.call ⟨0,4⟩ (.leave (.jump .fallthrough))))
    (.call ⟨0,x⟩ (.leave (.ret .ok (pair 2)))))⟩
#guard (compile [7] caller (afterScope 4)).isNone
#guard (compile [7] caller (afterScope 2)).isSome
#guard (compile [7] caller {sample with defs := fun _ => .move 0 9 .ret}).isNone

example (pass : compile [7] caller sample = some piece) :=
  prefix_safe pass (success nested)
example (pass : compile [7] caller sample = some piece)
    (hit : observe sample (two deep) = some (q,.done h ops)) :=
  execution pass (success deep) hit (.seq .invoke .read)
example (pass : compile [7] caller sample = some piece)
    (hit : observe sample early = some (q,.done h ops)) :=
  paired pass failure hit .read
example (pass : compile [7] caller sample = some piece)
    (hit : observe sample (two deep) = some (q,.done h ops)) :=
  correspondence pass (success deep) hit

end SHITalgebra.L1CallFlowTests

namespace SHITalgebra.L1DirectTests
open Owner Creation
open SHITalgebra.L1.Direct (Site)
open SHITalgebra.L1.CallFlow (Program Line Route observe)
open SHITalgebra.L1ResumeTests (pair caller)
open SHITalgebra.L1CallFlowTests (entry short deep)
open SHITalgebra.L1CallsTests (procs)
open SHITalgebra.L1LoopTests (walk)

def inputs : List Event := [.root 4 40 4 .value,.root 5 50 5 .value]
def link (a : Site) := do
  let st ← scan {} (entry ++ inputs)
  L1.Direct.lower st a

-- 重复传入同一共享实参。检查参数表时不依赖实际读取次数。
def twice : Site := {shared := [3,3],body := [.read 3,.read 3]}
def exchange : Site := {
  shared := [3,3]
  owned := .pair (.owned 4) (.owned 5)
  body := [.read 3,.write 4 42,.read 3,.root 6 60 66 .value]
  result := .pair (.owned 4) (.owned 6)
  into := .pair (.owned 8) (.owned 9)
}

def inspect (a : Site) := do
  let (out,ops) ← link a
  let (_,h) ← Owner.run ((entry ++ inputs).map Event.instr ++ ops)
  return (out.env 3,h.data 30,out.env 4,out.env 5,out.env 6,out.env 8,out.env 9,
    h.data 40,h.data 50,h.data 60,h.epoch 40,h.epoch 50)

#guard (link twice).isSome
#guard (link {twice with shared := [3,3,3]}).isSome
#guard (link {twice with shared := [3,99]}).isNone
#guard (link {twice with owned := .owned 3,body := []}).isNone
#guard (link {twice with body := [.write 3 0]}).isNone
#guard (link {twice with body := [.move 3 7]}).isNone
#guard (link {twice with body := [.read 2]}).isNone
#guard (link {twice with result := .owned 3,into := .owned 8}).isNone
#guard (link {exchange with owned := .pair (.owned 4) (.owned 4)}).isNone
#guard (link {exchange with into := .owned 8}).isNone
#guard (link {exchange with into := .pair (.owned 8) (.owned 8)}).isNone
#guard (link {exchange with into := .pair (.owned 3) (.owned 9)}).isNone
#guard (link {exchange with result := .pair (.owned 4) (.owned 4)}).isNone
#guard inspect exchange ==
  some (some 30,some 1,none,none,none,some 40,some 60,some 42,none,some 66,0,1)
#guard (link {owned := .owned 5}).isSome
#guard (link {body := [.root 6 60 66 .value],result := .owned 6,into := .owned 9}).isSome

-- 1 仍有活子槽 2。即使函数不读写 1 也不能把它单独传入。
#guard (link {owned := .owned 1,result := .owned 1,into := .owned 8}).isNone
#guard (link {owned := pair 2,result := .owned 2,into := .owned 8}).isNone
#guard (link {owned := pair 2,result := pair 2,into := exchange.into}).isSome
#guard (link {body := [.alloc 6 60 12 .value 1]}).isNone
#guard (link {shared := [1],body := [.alloc 6 60 12 .value 1]}).isNone
#guard (link {owned := pair 2,body := [.alloc 6 60 12 .value 1]}).isSome

-- 两轮都消费 5，交还 4 为 8，并生产 9。交给递归调用后才清理 8 和 9。
def req := (⟨1,8⟩ : L1.Calls.Request 3)
def iteration (after : List Event) : L1.CallFlow.Body 3 :=
  .step inputs (.direct exchange (.call req (.step after
    (.branch 3 (.leave (.jump .continueLoop)) (.leave (.jump .breakLoop))))))
def sample (after : List Event) : Program 3 :=
  ⟨procs,.step entry (.loop 3 (iteration after) (.leave (.ret .ok (pair 2))))⟩
def post : List Event := [.read 8,.read 9,.read 3,.root 7 50 77 .value]
def one (bits : List Bool) : Line 3 :=
  .seq (.block inputs) (.seq (.direct exchange) (.seq (.call req bits)
    (.seq (.block post) (.seq (.read 3) (.block [])))))
def round (bits : List Bool) (rest : Line 3) : Line 3 :=
  .seq (.read 3) (.seq (.close (one bits)) rest)
def two := Line.seq (.block entry) (round short (round deep (.block [])))
theorem path : Route (sample post).body two (.ret .ok (pair 2)) :=
  .step (.loopAgain (.step (.direct (.call (.step (.left .leave))))) (by decide)
    (.loopBreak (.step (.direct (.call (.step (.right .leave))))) .leave))

def check (after : List Event) := L1.CallFlow.compile [7] caller (sample after)
def replay := do
  let static ← check post
  let _ ← E.Capability.check [7] static.code
  let (q,.done h ops) ← observe (sample post) two | none
  let actual ← L1.CallFlow.finish [7] caller q .ok (pair 2) ops
  let plan ← E.Capability.check [7] actual.code
  let (xs,[]) ← walk plan [] | none
  let (_,k) ← Owner.run xs
  let writes := xs.filterMap fun | Instr.write x v => some (x,v) | _ => none
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (writes,freed,h.data 30,k.epoch 40,k.epoch 50,k.epoch 60,k.acc)

#guard replay == some ([(4,42),(8,42),(4,42),(8,84)],
  [5,7,9,8,5,7,9,8,3,12,11],some 1,2,4,2,10)
#guard (check [.read 4]).isNone
#guard (check [.read 5]).isNone
#guard (check [.read 6]).isNone
#guard (check [.read 8,.read 9]).isSome

example (pass : check post = some piece)
    (hit : observe (sample post) two = some (q,.done h ops)) :=
  L1.CallFlow.paired (u := sample post) pass path hit (.seq .invoke .read)

end SHITalgebra.L1DirectTests

namespace SHITalgebra.L1CalleeTests
open Owner L1.Callee
open SHITalgebra.L1.Loop (Body Route)
open SHITalgebra.L1ResumeTests (caller pair)
open SHITalgebra.L1LoopTests (again stop normal walk)
open SHITalgebra.L1CallFlowTests (entry)

-- 1 是调用者保留的父分配器。2 是唯一移交的子资源，3 是重复共享的条件名。
def done (t : Dispatch.Tag) : Body :=
  .step [.read 8,.read 3] (.leave (.ret t (pair 8)))
def arms : Dispatch.Cases Arm :=
  ⟨⟨.owned 8,done .ok⟩,⟨.owned 8,done .err⟩⟩
def temp : List Creation.Event := [.root 4 40 99 .value]
def produce : List Creation.Event := [.root 5 50 42 .value]
def early : Body := .leave (.ret .err (.owned 2))
def success : Body := .step produce (.leave (.ret .ok (.owned 5)))
def iteration (failure : Body) : Body :=
  .scope (.step temp (.branch 3 normal (.branch 3 stop failure))) again
def sample : Program :=
  ⟨entry,{shared := [3,3], owned := .owned 2, body := .loop 3 (iteration early) success,
          arms := arms}⟩

def replay (p : Program) (bits : List Bool) := do
  let compiled ← compile [7] caller p
  let plan ← E.Capability.check [7] compiled.code
  let (ops,[]) ← walk plan bits | none
  let (_,h) ← Owner.run ops
  let moves := ops.filterMap fun | Instr.move x y => some (x,y) | _ => none
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,moves,freed,h.epoch 20,h.epoch 40,h.epoch 50)

def zero := [false,true]
def viaBreak := [true,false,false,true]
def viaErr := [true,false,false,false]
#guard replay sample zero ==
  some (42,[(5,8),(1,11),(8,12)],[2,3,12,11],1,0,1)
#guard replay sample viaBreak ==
  some (42,[(5,8),(1,11),(8,12)],[4,4,2,3,12,11],1,2,1)
#guard replay sample viaErr ==
  some (10,[(2,8),(1,11),(8,13)],[4,4,3,13,11],1,2,0)

-- 同一 Ok 后段复用名字 8。两条路径交还的实例及其分配依赖可以不同。
def common : Program := {sample with call := {sample.call with
  body := .branch 3 success (.leave (.ret .ok (.owned 2)))}}
#guard replay common [true] ==
  some (42,[(5,8),(1,11),(8,12)],[2,3,12,11],1,0,1)
#guard replay common [false] ==
  some (10,[(2,8),(1,11),(8,12)],[3,12,11],1,0,0)

-- 同一个后段尝试单独交出父分配器。新结果不依赖 1，旧结果仍依赖 1。
def moveParent : Arm := ⟨.owned 8,.direct
  {owned := .owned 1,result := .owned 1,into := .owned 9}
  (.step [.move 9 1] (done .ok))⟩
def canMoveParent (body : Body) :=
  (compile [7] caller {sample with call :=
    {sample.call with body := body,arms := ⟨moveParent,arms.err⟩}}).isSome
#guard canMoveParent success
#guard !canMoveParent (.leave (.ret .ok (.owned 2)))
#guard !canMoveParent common.call.body

def accepts (body : Body) :=
  (compile [7] caller {sample with call := {sample.call with body := body}}).isSome
def badArm (bad : Body) := accepts (.loop 3 (iteration bad) success)
#guard !badArm (.step [.write 3 99] early)
#guard !badArm (.step [.read 1] early)
#guard !badArm (.step [.alloc 6 60 9 .value 1] early)
#guard !badArm (.branch 1 early early)
#guard !badArm (.leave (.ret .err (.owned 3)))
#guard !badArm (.leave (.ret .err .plain))
#guard !badArm (.direct {shared := [1]} early)
#guard !badArm (.step [.root 6 60 0 .allocator,.alloc 7 70 8 .value 6]
  (.leave (.ret .err (.owned 7))))
#guard badArm (.direct {shared := [3],body := [.read 3]} early)
#guard !accepts stop
#guard !accepts again
#guard !accepts (.loop 3 (.step [.move 2 6] again) success)
#guard (compile [] caller sample).isNone

def badUse : Arm := ⟨.owned 8,.step [.read 2] (done .err)⟩
#guard (compile [7] caller {sample with call :=
  {sample.call with arms := ⟨arms.ok,badUse⟩}}).isNone

def head := temp.map Creation.Event.instr
def fresh := produce.map Creation.Event.instr
theorem back : Route (iteration early) (head ++ [.read 3]) (.jump .continueLoop) := by
  have inside : Route (.step temp (.branch 3 normal (.branch 3 stop early)))
      (head ++ [.read 3]) (.jump .fallthrough) := .step (.left .leave)
  have next : Route again [] (.jump .continueLoop) := .leave
  simpa [iteration] using Route.resume inside next
theorem halt : Route (iteration early) (head ++ [.read 3,.read 3]) (.jump .breakLoop) :=
  .jump (.step (.right (.left .leave))) (by intro eq; cases eq)
theorem fail : Route (iteration early) (head ++ [.read 3,.read 3]) (.ret .err (.owned 2)) :=
  .jump (.step (.right (.right .leave))) (by intro eq; cases eq)
def first (rest : List Instr) := .read 3 :: ((head ++ [.read 3]) ++ (.read 3 :: rest))
theorem stopped : Route sample.call.body (first ((head ++ [.read 3,.read 3]) ++ fresh))
    (.ret .ok (.owned 5)) :=
  .loopAgain back (by decide) (.loopBreak halt (.step .leave))
theorem failed : Route sample.call.body (first (head ++ [.read 3,.read 3]))
    (.ret .err (.owned 2)) :=
  .loopAgain back (by decide) (.loopReturn fail)
theorem after (t) : Route (done t) [.read 8,.read 3] (.ret t (pair 8)) := .step .leave

example (pass : compile [7] caller sample = some piece) :=
  execution pass stopped (after .ok) (.seq .invoke .read)
example (pass : compile [7] caller sample = some piece) :=
  execution pass failed (after .err) .read

end SHITalgebra.L1CalleeTests

namespace SHITalgebra.L1RecGroupTests
open Owner L1.RecGroup
open SHITalgebra.L1ResumeTests (caller)
open SHITalgebra.L1CalleeTests (sample zero viaErr stopped failed after)
open SHITalgebra.L1LoopTests (walk)

-- 两帧可复用局部名 9 和局部槽 90。共享 3，独占 2、6，外部保留分配器 1。
def defs (j : Fin 2) : L1.Calls.Proc 2 :=
  if j = 0 then
    .init 9 90 123 (.write 2 11 (.branch 3 (.call 1 (.write 2 44 (.read 9 .ret))) .ret))
  else
    .init 9 90 456 (.write 6 66 (.write 2 22 (.branch 3 (.call 0 .ret) .ret)))

def group : Program 2 := {
  base := ⟨sample.setup ++ [.alloc 6 60 33 .value 1],
    {sample.call with owned := .pair (.owned 2) (.owned 6)}⟩
  defs, target := 0 }

def short := List.replicate 5 false
def nested := [false,false,false,true] ++ List.replicate 10 false
def bounce := nested.take 9 ++ [true] ++ List.replicate 10 false

def snapshot (bits : List Bool) := do
  let plan ← compile [7] caller group
  let (stack,events) ← group.observe bits
  let (_,h) ← Owner.run (group.base.ops ++ events.map Creation.Event.instr)
  let visible := fun d => view group.base.call.args plan.state.env stack.length d
  return (stack.length,h.data 20,h.data 60,h.data 30,h.data 10,
    visible 0 2,visible 1 2,visible 2 2,visible 2 3,visible 2 1,
    stack.map fun (f : Recursion.Activation 2) => f.heap.data 90)

#guard snapshot (nested.take 8) ==
  some (2,some 22,some 66,some 1,some 0,none,none,some 20,some 30,none,[some 456,some 123])
#guard snapshot nested ==
  some (0,some 44,some 66,some 1,some 0,some 20,none,none,none,none,[])

def replay (bits tail : List Bool) := do
  let plan ← compile [7] caller group
  let piece ← resume group plan bits
  let checked ← E.Capability.check [7] piece.code
  let (ops,[]) ← walk checked tail | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,h.epoch 20,h.epoch 60)

#guard (replay [] viaErr).isNone
#guard (replay (nested.take 13) viaErr).isNone
#guard replay short viaErr == some (11,[4,4,6,3,13,11],1,1)
#guard replay nested viaErr == some (44,[4,4,6,3,13,11],1,1)
#guard replay bounce viaErr == some (44,[4,4,6,3,13,11],1,1)
#guard replay bounce zero == some (42,[6,2,3,12,11],1,1)

def accepts (body : L1.Calls.Proc 2) :=
  (compile [7] caller {group with defs := fun j => if j = 0 then defs j else body}).isSome
def acceptsArgs (owned : Aggregate.Value) :=
  (compile [7] caller {group with base := {group.base with call :=
    {group.base.call with owned := owned}}}).isSome
#guard accepts (.read 3 (.write 6 7 .ret))
#guard !accepts (.branch 3 .ret (.write 3 7 .ret))
#guard !accepts (.move 2 9 .ret)
#guard !accepts (.init 9 90 0 (.move 9 6 .ret))
#guard !accepts (.init 3 90 0 .ret)
#guard !accepts (.read 1 .ret)
#guard !accepts (.read 9 .ret)
#guard !acceptsArgs (.pair group.base.call.owned (.owned 2))
#guard !acceptsArgs (.pair group.base.call.owned (.owned 3))
#guard !acceptsArgs (.pair group.base.call.owned (.owned 7))
#guard (compile [] caller group).isNone

def forever : Program 2 := {group with defs := fun _ => .call 0 .ret}
#guard (compile [7] caller forever).isSome
#guard (forever.observe (List.replicate 64 false)).map (fun r => r.1.length) == some 65
#guard ((compile [7] caller forever).bind fun q => resume forever q nested).isNone

example (pass : compile [7] caller group = some plan)
    (ran : group.observe bits = some ([],es)) :=
  execution pass ran stopped (after .ok) (.seq .invoke .read)
example (pass : compile [7] caller group = some plan)
    (ran : group.observe bits = some ([],es)) :=
  execution pass ran failed (after .err) .read

end SHITalgebra.L1RecGroupTests

namespace SHITalgebra.L1RecChangeTests
open Owner L1.RecChange
open SHITalgebra.L1ResumeTests (caller pair)
open SHITalgebra.L1LoopTests (walk)

-- 第 0 层持有 6 和 2。内层只能接手 2。1 为外部保留的分配器，3 重复共享。
def setup (x slot : Nat) : List Creation.Event :=
  [.root 1 10 0 .allocator,.root 3 30 1 .value,.root 6 60 66 .value,.root x slot 10 .value]

def fresh (x y slot val : Nat) : L1.Direct.Site := {
  shared := [3,3], owned := .owned x, body := [.read 3,.root 5 slot val .value]
  result := .owned 5, into := .owned y }

def both (x : Name) : Aggregate.Value := .pair (.owned 6) (.owned x)
def outer : Proc 3 := {
  setup := setup 2 20, base := {fresh 2 10 80 11 with owned := both 2}
  down := {owned := .owned 6, result := .owned 6, into := .owned 4}
  target := 1
  up := {owned := .pair (.owned 4) (.owned 8), body := [.read 4],
         result := .owned 8, into := .owned 10} }
def inner (x slot : Nat) := (setup x slot).map fun
  | .root 6 s v k => Creation.Event.root 4 s v k
  | e => e
def left : Proc 3 := {
  setup := inner 2 20, base := fresh 2 8 80 21
  down := fresh 2 7 70 27, target := 2, up := fresh 9 8 80 44 }
def right : Proc 3 := {
  setup := inner 7 70, base := fresh 7 9 90 31
  down := fresh 7 2 20 72, target := 1, up := fresh 8 9 90 55 }

def program (a := outer) (b := left) (c := right) : Program 3 :=
  ⟨fun j => if j = 0 then a else if j = 1 then b else c,0,
    .step [.read 10,.read 3] (.leave (.ret .ok (pair 10)))⟩
def sample := program outer left right

def pause (d : Nat) := do
  let _ ← compile [7] caller sample
  let ops ← descend sample.defs sample.target d
  let (env,h) ← Owner.run (sample.root.ops ++ ops)
  return (env 2,env 7,env 4,env 10,h.data 20,h.data 70,h.epoch 20,h.epoch 70)

def replay (d : Nat) := do
  let plan ← compile [7] caller sample
  let ops ← trace sample.defs sample.target d
  let piece := instantiate sample plan ops
  let checked ← E.Capability.check [7] piece.code
  let (all,[]) ← walk checked [] | none
  let (_,h) ← Owner.run all
  let freed := all.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,h.epoch 20,h.epoch 70,h.epoch 80,h.epoch 90)

#guard pause 2 == some (none,some 70,some 60,none,none,some 27,1,0)
#guard pause 3 == some (some 20,none,some 60,none,some 72,none,1,1)
#guard replay 0 == some (11,[2,6,3,12,11],1,0,1,0)
#guard replay 1 == some (21,[2,4,3,12,11],1,0,1,0)
#guard replay 2 == some (44,[2,7,9,4,3,12,11],1,1,1,1)
#guard replay 3 == some (44,[2,7,2,8,9,4,3,12,11],2,1,2,1)
#guard replay 5 == some (44,[2,7,2,7,2,8,9,8,9,4,3,12,11],3,2,3,2)
#guard (compile [] caller sample).isNone

def accepts (p : Proc 3) := checkGroup (program outer p right).defs
#guard accepts left
-- 4 由外层保管。声明为额外共享参数仍不能绕过本层的授权。
#guard !accepts {left with up := {left.up with shared := [3,4]}}
#guard !accepts {left with down := {left.down with body := [.write 3 99,.root 5 70 27 .value]}}
#guard !accepts {left with down := fresh 2 7 20 27}
#guard !accepts {left with down := fresh 2 7 71 27}
#guard !accepts {left with up := fresh 9 8 81 44}
#guard !accepts {left with up := fresh 9 11 80 44}
#guard !accepts {left with up := {left.up with body := [.read 2,.root 5 80 44 .value]}}
def stale := {sample with after := .step [.read 2] (.leave (.ret .ok (pair 10)))}
#guard (compile [7] caller stale).isNone

-- 两条路径均返回 11 → 10、8 → 80。唯一可选差异为 80 是否依赖 10。
def depGroup (dependent : Bool) : Group 2 :=
  let start : List Creation.Event := [.root 1 10 0 .allocator,.root 2 20 10 .value]
  let independent := Creation.Event.root 5 80 11 .value
  let body := if dependent then Creation.Event.alloc 5 80 11 .value 1 else independent
  let into := Aggregate.Value.pair (.owned 11) (.owned 8)
  let base : L1.Direct.Site := {owned := pair 2,body := [independent],result := pair 5,into}
  fun j => if j = 0 then
    {setup := start,base,target := 1,up := {base with owned := .owned 1,body := [body]}}
  else
    {setup := start,base := {owned := .owned 2},target := 1,up := {}}

def deps (dependent : Bool) := do
  let defs := depGroup dependent
  let b ← summarize (defs 1)
  let (out,_) ← L1.Direct.lower b.out (defs 0).up
  return (out.env 11,out.env 8,out.history.links,checkGroup defs)
#guard deps false == some (some 10,some 80,[],true)
#guard deps true == some (some 10,some 80,[(80,10)],false)

theorem after : L1.Loop.Route sample.after [.read 10,.read 3] (.ret .ok (pair 10)) :=
  .step .leave
example (pass : compile [7] caller sample = some plan) (d : Nat) :=
  execution pass d after (.seq .invoke .read)

end SHITalgebra.L1RecChangeTests

namespace SHITalgebra.L1RecGrowTests
open Owner L1.RecGrow
open SHITalgebra.L1ResumeTests (caller pair)
open SHITalgebra.L1LoopTests (walk)

-- 名字 1 保留外层分配器，2 是容器的分配器，4 是复用的临时名，8 接手容器。
def sample : Program := {
  layout := ⟨100,2,4,8⟩
  setup := [.root 1 10 1 .allocator,.alloc 2 20 0 .allocator 1]
  after := .step [.read 8] (.leave (.ret .ok (pair 8))) }

def values := [17,23,41]
def returned (vs : List Nat) := do
  let _ ← compile [7] caller sample
  let ops := sample.outer.root.ops ++ (pre sample.layout vs).map Creation.Event.instr
  let (env,h) ← Owner.run ops
  let nodes := Dynamic.names sample.layout.base vs.length
  let contents ← nodes.mapM fun x => do
    let (_,read) ← evalWith Heap.step env h [.read x]
    return read.acc
  return (env 2,env 8,env 4,h.data 20,contents)

def cleared (vs : List Nat) := do
  let _ ← compile [7] caller sample
  let (env,h) ← Owner.run (sample.outer.root.ops ++ code sample.layout vs)
  let nodes := Dynamic.names sample.layout.base vs.length
  return (env 8,h.data 20,h.epoch 20,nodes.map fun i => (env i,h.data i,h.epoch i))

def replay (vs : List Nat) := do
  let plan ← compile [7] caller sample
  let piece := instantiate sample plan vs
  let checked ← E.Capability.check [7] piece.code
  let (ops,[]) ← walk checked [] | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,h.epoch 20,h.epoch 10)

def accepts (p : Program) := (compile [7] caller p).isSome
def wrongKind := {sample with setup := [.root 1 10 1 .allocator,.alloc 2 20 0 .value 1]}
def collision := {sample with layout := {sample.layout with base := 20}}
def busy := {sample with layout := {sample.layout with tmp := 1}}
def old := {sample with after := .step [.read 2] (.leave (.ret .ok (pair 8)))}
def escaped := {sample with after := .step [.read 100] (.leave (.ret .ok (pair 8)))}

#guard accepts sample
#guard !accepts wrongKind
#guard !accepts collision
#guard !accepts busy
#guard !accepts old
#guard !accepts escaped
#guard !accepts {sample with layout := {sample.layout with ret := 1}}
#guard !accepts {sample with layout := {sample.layout with tmp := 100}}
#guard (compile [] caller sample).isNone
#guard returned [] == some (none,some 20,none,some 0,[])
#guard returned values == some (none,some 20,none,some 3,values)
#guard cleared values == some (some 20,some 3,0,List.replicate 3 (none,none,1))
#guard replay [] == some (0,[12,11],1,1)
#guard replay values == some (3,[100,101,102,12,11],1,1)
#guard replay (List.range 16) == some (16,Dynamic.names 100 16 ++ [12,11],1,1)

theorem after : L1.Loop.Route sample.after [.read 8] (.ret .ok (pair 8)) := .step .leave
example (pass : compile [7] caller sample = some plan) (vs : List Nat) :=
  execution pass vs after (.seq .invoke .read)

end SHITalgebra.L1RecGrowTests

namespace SHITalgebra.L1RecUseTests
open Owner L1.RecUse
open SHITalgebra.L1ResumeTests (caller)
open SHITalgebra.L1LoopTests (walk)
open SHITalgebra.L1RecGrowTests (sample values)

def session : Body := .pop 5 (.push 99 (.read 5 .done)) (.push 99 .done)
def reinsert : Body := .pop 5 (.push 99 (.putBack 5 (.pop 6 (.read 6 .done) .done))) .done
def hold : Body := .pop 5 (.read 5 .done) .done
def reuse : Body := .pop 5 (.putBack 5 hold) .done

def accepts (b : Body) := (compile [7] caller sample b).isSome

-- 先在局部清理之前观察名字、堆内容和最近一次读取，再回放完整的 E 程序。
def beforeExit (vs : List Nat) (b : Body) := do
  let _ ← compile [7] caller sample b
  let ops := sample.outer.root.ops ++ (events sample.layout vs b).map Creation.Event.instr
  let (env,h) ← Owner.run ops
  return (h.data 20,env 5,env 6,env 102,h.data 102,h.data 103,h.acc)

def replay (vs : List Nat) (b : Body) := do
  let plan ← compile [7] caller sample b
  let piece := instantiate sample plan vs b
  let checked ← E.Capability.check [7] piece.code
  let (ops,[]) ← walk checked [] | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,h.epoch 102,h.epoch 103,h.epoch 20)

def badEmpty : Body := .pop 5 .done (.read 5 .done)
def badRead : Body := .pop 5 (.putBack 5 (.read 5 .done)) .done
def duplicate : Body := .pop 5 (.pop 5 .done .done) .done

#guard !accepts badEmpty
#guard !accepts badRead
#guard !accepts duplicate
#guard !accepts (.putBack 5 .done)
#guard !accepts (.pop 1 .done .done)
#guard !accepts (.pop 2 .done .done)
#guard !accepts (.pop 8 .done .done)
#guard !accepts (.pop 100 .done .done)
#guard (compile [] caller sample session).isNone
#guard beforeExit values session == some (some 3,some 102,none,some 103,some 41,some 99,41)
#guard beforeExit values reinsert == some (some 3,none,some 102,some 103,some 41,some 99,41)
#guard replay values session == some (3,[5,100,101,102,12,11],1,1,1)
#guard replay values reinsert == some (3,[6,100,101,102,12,11],1,1,1)
#guard replay values reuse == some (2,[5,100,101,12,11],1,0,1)
#guard replay [] session == some (1,[100,12,11],0,0,1)
#guard replay [41] hold == some (0,[5,12,11],0,0,1)
#guard replay [] hold == some (0,[12,11],0,0,1)
#guard replay values (.pop 5 (.pop 6 .done .done) .done) == some (1,[6,5,100,12,11],1,0,1)

example (pass : compile [7] caller sample session = some plan) (vs : List Nat) :=
  execution pass vs L1RecGrowTests.after (.seq .invoke .read)

end SHITalgebra.L1RecUseTests

namespace SHITalgebra.L1TakeLastTests
open Owner L1.TakeLast
open SHITalgebra.L1LoopTests (walk)
open SHITalgebra.L1.Unwind (Handler)

def sample : Program := {
  layout := ⟨100,2,4,8⟩
  setup := [.root 1 10 0 .allocator,.alloc 2 20 0 .allocator 1]
  slot := 90
  deps := .pair (.owned 1) (.owned 8) }

def caller : Dispatch.Cases Handler :=
  ⟨⟨.pair (.pair (.owned 11) (.owned 12)) (.owned 13), .seq (.invoke 7) (.read 13)⟩,
   ⟨.plain, .invoke 9⟩⟩

def accepts (p : Program) (h : Dispatch.Cases Handler) := (compile [7,9] h p).isSome

-- 反例同步改两侧的形状，防止仅靠模式不匹配就拒绝。
def missing (deps pat : Aggregate.Value) :=
  accepts {sample with deps} {caller with ok := {caller.ok with pattern := .pair pat (.owned 13)}}

def replay (vs : List Nat) := do
  let plan ← compile [7,9] caller sample
  let i := Input.ofList vs
  let piece := instantiate sample plan i
  let checked ← E.Capability.check [7,9] piece.code
  let (xs,[]) ← walk checked [] | none
  let (_,before) ← Owner.run (ops sample i)
  let (_,h) ← Owner.run xs
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (i.tag,before.data 90,h.acc,freed,h.epoch 90,h.epoch 20,h.epoch 10)

#guard replay [] == some (.err,none,0,[8,1],0,1,1)
#guard replay [41] == some (.ok,some 41,41,[13,12,11],1,1,1)
#guard replay [17,23,41] == some (.ok,some 41,41,[100,101,13,12,11],1,1,1)
#guard replay (List.range 17) ==
  some (.ok,some 16,16,Dynamic.names 100 16 ++ [13,12,11],1,1,1)
#guard accepts sample caller
-- 根本身就是独立分配器时，交付根和末元已经足够。
#guard accepts {sample with setup := [.root 2 20 0 .allocator], deps := .owned 8}
  {caller with ok := {caller.ok with pattern := .pair (.owned 12) (.owned 13)}}
#guard !missing .plain .plain
#guard !missing (.owned 8) (.owned 12)
#guard !missing (.owned 1) (.owned 11)
#guard !accepts {sample with slot := 20} caller
#guard !accepts {sample with slot := 100} caller
#guard !accepts sample {caller with err := ⟨.plain,.read 13⟩}
#guard !accepts sample {caller with ok := {caller.ok with body := .read 2}}
#guard (compile [7] caller sample).isNone
#guard (compile [9] caller sample).isNone

example (pass : compile [7,9] caller sample = some plan) (vs : List Nat) (v : Nat) :=
  execution pass (.last vs v) (.seq .invoke .read)
example (pass : compile [7,9] caller sample = some plan) :=
  execution pass .empty .invoke

end SHITalgebra.L1TakeLastTests
