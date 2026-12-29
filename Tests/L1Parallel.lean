import Tests.L1Unified

namespace SHITalgebra.L1ParFlowTests
open Owner L1.ParFlow
open L1.Unified (discard)
open L1UnifiedParallelTests (rd wr done)
open Storage.Interleave (Shuffle)
open Storage.SplitCommute (Tagged)

-- 左臂测试刚写过的名字。提前返回输入，继续时改用新建的结果。
def lhs : Arm where
  owned := .owned 2
  setup := [.root 4 40 0 .value]
  body := .seq (.step [wr 2 81]) (.seq
    (.branch 2 (.ret (.owned 2)) (.step []))
    (.seq (.step [wr 4 44]) (.ret (.owned 4))))
  into := .owned 7

def rhs : Arm where
  shared := [1]
  owned := .owned 3
  body := .seq (.branch 1 (.ret (.owned 3)) (.step [wr 3 62])) (.ret (.owned 3))
  into := .owned 8

def demo : Program := ⟨L1UnifiedJoinTests.setup,lhs,rhs,.step [.read 7,.read 8] done⟩

def mixed : List Tagged := [.inl (wr 2 81),.inr (rd 1),.inl (rd 2),.inr (wr 3 62)]
def interleaved : Schedule := fun a b =>
  if h : Shuffle a b mixed then ⟨mixed,h⟩ else serial a b

def report (bs : List Bool) (sched := serial) := do
  let piece ← L1.ParFlow.lower [] discard demo sched
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan bs | none
  let (env,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,last) ← Owner.run xs
  let writes := xs.filterMap fun | Instr.write x _ => some x | _ => none
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  return (writes,(env 7).bind h.data,(env 8).bind h.data,frees,last.acc)

#guard report [true,true] == some ([2],some 81,some 3,[4,8,7,1],3)
#guard report [true,false] interleaved == some ([2,3],some 81,some 62,[4,8,7,1],62)
#guard report [false,true] == some ([2,4],some 44,some 3,[2,7,8,1],3)
#guard report [false,false] == some ([2,4,3],some 44,some 62,[2,7,8,1],62)
#guard (report [true]).isNone
#guard (report [true,false,true]).isNone

-- 读取条件必须位于写入之后。左臂已返回时，右臂仍执行写入。
def prefixOK := do
  let piece ← L1.ParFlow.lower [] discard demo interleaved
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code piece.plan [true,false] | none
  let expected : List Instr := [.write 2 81,.read 1,.read 2,.write 3 62,.move 2 7,.move 3 8]
  return (xs.drop 4).take 6 == expected
#guard prefixOK == some true

def early : Path := ⟨[wr 2 81,rd 2],some (.owned 2)⟩
def full : Path := ⟨[rd 1,wr 3 62],some (.owned 3)⟩
theorem early_left : Runs demo.left.body early :=
  .next .step (.early (.left .ret))
theorem full_right : Runs demo.right.body full :=
  .next (.right .step) .ret

example (pass : L1.ParFlow.lower [] discard demo interleaved = some piece) :=
  coverage (x := .owned 2) (y := .owned 3) pass early_left full_right rfl rfl
    (.step .leave) .skip

-- 失败分支与提前返回的分支必须一起检查。不可达后缀则没有执行路径。
def accepts (s : Stmt) :=
  (L1.ParFlow.lower [] discard {demo with left := {lhs with body := s}}).isSome
def ret2 := Stmt.ret (.owned 2)
def checks := (accepts lhs.body,accepts (.seq ret2 (.step [wr 3 1])),
  accepts (.branch 2 ret2 (.step [])),accepts (.branch 2 ret2 (.ret .plain)),
  accepts (.branch 2 ret2 (.ret (.owned 3))),accepts (.branch 3 ret2 ret2),
  accepts (.seq (.branch 2 ret2 (.step [])) (.seq (.step [wr 3 1]) ret2)))
#guard checks == (true,true,false,false,false,false,false)

def privateParent : Arm := {lhs with
  setup := [.root 5 50 0 .allocator,.alloc 4 40 0 .value 5]
  body := .branch 2 ret2 (.ret (.owned 4))}
#guard (L1.ParFlow.lower [] discard {demo with left := privateParent}).isNone
#guard (L1.ParFlow.lower [] discard {demo with left := {privateParent with body := ret2}}).isSome

def unitArm : Arm := {body := .ret .plain}
#guard (L1.ParFlow.lower [] discard ⟨[],unitArm,unitArm,done⟩).isSome
#guard (L1.ParFlow.lower [] discard ⟨[],unitArm,{unitArm with body := .step []},done⟩).isNone

end SHITalgebra.L1ParFlowTests

namespace SHITalgebra.L1ParLoopTests
open Owner L1.ParLoop
open L1.ParFlow (Path)
open L1.Unified (discard)
open L1UnifiedParallelTests (rd wr done)
open Storage.SplitCommute (Tagged)
open Storage.Interleave (Shuffle)

def repeatArm (test x y value : Nat) : Arm where
  shared := if test == x then [] else [test]
  owned := .owned x
  body := .seq (.loop test (.block (.step [wr x value]))) (.block (.ret (.owned x)))
  into := .owned y

def demo : Program := ⟨L1UnifiedJoinTests.setup,repeatArm 1 2 7 81,repeatArm 3 3 8 62,
  .step [.read 7,.read 8] done⟩

def rounds (test x value : Nat) : Nat → List Split.Event
  | 0 => [rd test]
  | n+1 => rd test :: wr x value :: rounds test x value n

theorem repeats (test x y value n : Nat) :
    Runs (repeatArm test x y value).body ⟨rounds test x value n,some (.owned x)⟩ := by
  have loop : Runs (.loop test (.block (.step [wr x value]))) ⟨rounds test x value n,none⟩ := by
    induction n with
    | zero => exact .stop
    | succ _ ih => exact .again (.block .step) ih
  simpa [Path.pre,repeatArm] using Runs.next loop
    (Runs.block (s := .ret (.owned x)) .ret)

example (m n : Nat) (t : List Tagged)
    (order : Shuffle (rounds 1 2 81 m) (rounds 3 3 62 n) t)
    (pass : lower [] discard demo = some piece) :=
  coverage pass (repeats 1 2 7 81 m) (repeats 3 3 8 62 n) order (.step .leave) .skip

-- 索引选择 E.loop 中的一条已检查指令。比较实际回放，防止把摘要当成执行序列。
def replay (p : Program) (branch : List Bool) (indices : List Nat) (t : List Tagged) := do
  let piece ← lower [] discard p
  let plan ← E.Capability.check [] piece.code
  let choices := indices.flatMap fun i => true :: (List.replicate i false ++ [true])
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan (branch ++ choices ++ [false]) | none
  let ops := L1.UnifiedParallel.ops t
  let start := p.setup.length + p.left.setup.length + p.right.setup.length
  guard (((xs.drop start).take ops.length) == ops)
  let (env,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,last) ← Owner.run xs
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  let moves := xs.filterMap fun | Instr.move x y => some (x,y) | _ => none
  return (ops.length,moves,(env 7).bind h.data,(env 8).bind h.data,frees,last.acc)

def zero : List Tagged := [.inl (rd 1),.inr (rd 3)]
def mixed : List Tagged := [.inl (rd 1),.inr (rd 3),.inl (wr 2 81),.inr (wr 3 62),
  .inl (rd 1),.inr (rd 3),.inl (wr 2 81),.inl (rd 1)]
example : Shuffle (rounds 1 2 81 0) (rounds 3 3 62 0) zero := by decide
example : Shuffle (rounds 1 2 81 2) (rounds 3 3 62 1) mixed := by decide
example : ¬Shuffle (rounds 1 2 81 2) (rounds 3 3 62 1) mixed.tail := by decide

def early : Program := {demo with left := {demo.left with
  setup := [.root 4 40 44 .value]
  body := .seq (.loop 1 (.block (.branch 2 (.ret (.owned 4)) (.step [wr 2 81]))))
    (.block (.ret (.owned 2)))}}

def earlyPath : Path := ⟨[rd 1,rd 2,wr 2 81,rd 1,rd 2],some (.owned 4)⟩
theorem early_runs : Runs early.left.body earlyPath :=
  .early (.again (.block (.right .step)) (.leave (.block (.left .ret))))

def cut : List Tagged := [.inl (rd 1),.inl (rd 2),.inl (wr 2 81),.inr (rd 3),
  .inl (rd 1),.inl (rd 2),.inr (wr 3 62),.inr (rd 3)]
example (pass : lower [] discard early = some piece) :=
  coverage pass early_runs (repeats 3 3 8 62 1) (t := cut) (by decide) (.step .leave) .skip

def noneRan := replay demo [true,true] [0,2] zero
def different := replay demo [true,true] [0,2,1,3,0,2,1,0] mixed
def returned := replay early [false,true,true] [0,1,2,4,0,1,5,4] cut
#guard noneRan == some (2,[(2,7),(3,8)],some 2,some 3,[8,7,1],3)
#guard different == some (8,[(2,7),(3,8)],some 81,some 62,[8,7,1],62)
#guard returned == some (8,[(4,7),(3,8)],some 44,some 62,[2,7,8,1],62)

def accepts (body : Stmt) :=
  (lower [] discard {demo with left := {demo.left with body := body}}).isSome
def ret2 := Stmt.block (.ret (.owned 2))
def loopThen (s : Stmt) := Stmt.seq (.loop 1 s) ret2
def checks := (accepts (loopThen (.loop 2 (.block (.step [wr 2 7])))),
  accepts (loopThen (.seq ret2 (.block (.step [wr 3 9])))),
  accepts (.loop 1 ret2),
  accepts (.seq (.loop 3 ret2) ret2),
  accepts (loopThen (.block (.step [wr 1 9]))),
  accepts (loopThen (.branch 2 ret2 (.block (.step [wr 3 9])))),
  accepts (loopThen (.block (.ret (.owned 3)))))
#guard checks == (true,true,false,false,false,false,false)
end SHITalgebra.L1ParLoopTests

namespace SHITalgebra.L1ParScopeTests
open Owner L1.ParScope
open L1.Unified (discard)
open L1UnifiedParallelTests (rd wr done)

def leftArm : Arm where
  shared := [1]
  owned := .owned 2
  setup := [.root 9 90 17 .value]
  body := {
    test := 1
    init := [.root 4 40 0 .allocator,.alloc 5 50 1 .value 4]
    body := .branch 5
      (.seq (.step [wr 5 7,wr 9 44]) (.ret (.owned 9)))
      (.step [wr 5 6,rd 5,wr 2 81])
    exit := .owned 2
  }
  into := .owned 7

def rightArm : Arm where
  owned := .owned 3
  body := {
    test := 3
    init := [.root 6 60 6 .value]
    body := .step [rd 6,wr 3 62]
    exit := .owned 3
  }
  into := .owned 8

def demo : Program := ⟨L1UnifiedJoinTests.setup,leftArm,rightArm,.step [.read 7,.read 8] done⟩

def backLeft := leftArm.body.step ⟨[rd 5,wr 5 6,rd 5,wr 2 81],none⟩
def leaveLeft := leftArm.body.step ⟨[rd 5,wr 5 7,wr 9 44],some (.owned 9)⟩
def backRight := rightArm.body.step ⟨[rd 6,wr 3 62],none⟩
def stopLeft : Block := [.read 1]
def stopRight : Block := [.read 3]

theorem two : Runs demo.left.body [backLeft,leaveLeft] (.owned 9) :=
  .again (.right .step) rfl (.leave (.left (.next .step .ret)) rfl)
theorem one : Runs demo.right.body [backRight,stopRight] (.owned 3) :=
  .again .step rfl .stop
theorem mixed : Shuffle [backLeft,leaveLeft] [backRight,stopRight]
    [backLeft,backRight,leaveLeft,stopRight] := .left (.right (.left (.right .nil)))

example (pass : lower [] discard demo = some piece) :=
  coverage pass two one mixed (.step .leave) .skip

def report (route : List Bool) (choices : List (List Bool)) := do
  let piece ← lower [] discard demo
  let plan ← E.Capability.check [] piece.code
  let bs := route ++ choices.flatMap (true :: ·) ++ [false]
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan bs | none
  let (env,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,last) ← Owner.run xs
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  return ((env 7).bind h.data,(env 8).bind h.data,frees,last.epoch 40,last.epoch 50,last.epoch 60)

def zero := report [true,true] [[true,true],[false,true]]
def repeatBoth := report [true,true]
  [[true,false,false],[false,false],[true,false,false],[true,true],[false,true]]
def early := report [false,true,true]
  [[true,false,false],[false,false],[true,false,true],[false,true]]

#guard zero == some (some 2,some 3,[9,8,7,1],0,0,0)
#guard repeatBoth == some (some 81,some 62,[5,4,6,5,4,9,8,7,1],2,2,1)
#guard early == some (some 44,some 62,[5,4,6,5,4,2,7,8,1],2,2,1)

-- 同一份计划支持任意有限轮数，左右臂无需同步迭代次数。
theorem roundsLeft (m : Nat) :
    Runs demo.left.body (List.replicate m backLeft ++ [stopLeft]) (.owned 2) := by
  induction m with
  | zero => exact .stop
  | succ _ ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .again (.right .step) rfl ih

theorem roundsRight (n : Nat) :
    Runs demo.right.body (List.replicate n backRight ++ [stopRight]) (.owned 3) := by
  induction n with
  | zero => exact .stop
  | succ _ ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .again .step rfl ih

example (m n : Nat) (pass : lower [] discard demo = some piece)
    (order : Shuffle (List.replicate m backLeft ++ [stopLeft])
      (List.replicate n backRight ++ [stopRight]) bs) :=
  coverage pass (roundsLeft m) (roundsRight n) order (.step .leave) .skip

def accepts (a : Round) :=
  (lower [] discard {demo with left := {leftArm with body := a}}).isSome

-- 外层所有者 2 的槽不能重用。跨臂复用临时槽 60 即使分轮回放也拒绝。
def checks := (accepts leftArm.body,
  accepts {leftArm.body with exit := .owned 5},
  accepts {leftArm.body with body := .ret (.owned 5)},
  accepts {leftArm.body with test := 5},
  accepts {leftArm.body with init := [.root 5 20 0 .value]},
  accepts {leftArm.body with init := [.root 5 60 0 .value]},
  accepts {leftArm.body with init := [.alloc 5 50 0 .value 2]},
  accepts {leftArm.body with body := .step [wr 3 8]},
  accepts {leftArm.body with body := .step [wr 1 8]})
#guard checks == (true,false,false,false,false,false,false,false,false)
#guard !accepts {leftArm.body with init := [.move 2 5]}
#guard !accepts {leftArm.body with init := [.root 4 40 0 .allocator]}
#guard (lower [] discard {demo with rest := .step [.read 5] done}).isNone

-- 外层分配器只有传给本臂时才能在循环中使用。提供者名在 create 投影里不可见。
def via (localOwner : Bool) : Program :=
  let base := {demo with setup := demo.setup ++ [Creation.Event.root 10 100 0 .allocator]}
  let left := {leftArm with
    owned := if localOwner then .pair (.owned 2) (.owned 10) else .owned 2
    body := {leftArm.body with init := [.alloc 5 50 0 .value 10]}}
  {base with left}

#guard (lower [] discard (via true)).isSome
#guard (lower [] discard (via false)).isNone

end SHITalgebra.L1ParScopeTests

namespace SHITalgebra.L1ParInterleaveTests
open Owner L1.ParInterleave
open L1.Unified (discard)
open L1ParScopeTests (demo two one roundsLeft roundsRight)
open L1UnifiedParallelTests (rd wr)

def takeLeft (n : Nat) := List.replicate n true
def takeRight (n : Nat) := List.replicate n false

-- 左臂的分配器和子资源跨轮复用槽位，右臂临时值一直活到左臂第二轮。
def mixed := takeLeft 3 ++ takeRight 2 ++ takeLeft 9 ++ takeRight 2 ++
  takeLeft 2 ++ takeRight 1 ++ takeLeft 3 ++ takeRight 1

example (m n : Nat) (pass : L1.ParInterleave.check [] discard demo = some st) :=
  all_orders pass (roundsLeft m) (roundsRight n)

example (pass : lower [] discard demo two one mixed = some piece) :=
  coverage pass (.step .leave) .skip

def replay (piece : L1.Unwind.Piece) := do
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan [] | none
  return xs

def snapshots := do
  let xs ← replay (← lower [] discard demo two one mixed)
  [5,11,14,19].mapM fun n => do
    let (_,h) ← Owner.run (xs.take (4+n))
    return (h.data 40,h.data 50,h.epoch 50,h.data 60,h.epoch 60)

def report (bits : List Bool) := do
  let xs ← replay (← lower [] discard demo two one bits)
  let (env,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,last) ← Owner.run xs
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  return ((env 7).bind h.data,(env 8).bind h.data,frees,last.epoch 40,last.epoch 50,last.epoch 60)

def zero := do
  let xs ← replay (← lower [] discard demo (roundsLeft 0) (roundsRight 0) [false,true])
  let (_,h) ← Owner.run xs
  return (xs.filterMap fun | Instr.free x => some x | _ => none,h.epoch 50,h.epoch 60)

def collision : L1.ParScope.Program :=
  {demo with right := {demo.right with body := {demo.right.body with
    init := [.root 5 60 6 .value], body := .step [rd 5,wr 3 62]}}}

def shared : L1.ParScope.Program :=
  {demo with right := {demo.right with shared := [1], body := {demo.right.body with test := 1}}}

def checks := ((L1.ParInterleave.check [] discard shared).isSome,
  (L1.ParScope.lower [] discard collision).isSome,(L1.ParInterleave.check [] discard collision).isSome,
  (report mixed.tail).isSome,(report (mixed ++ [true])).isSome,
  (report (takeLeft 18 ++ takeRight 5)).isSome)

#guard snapshots == some [(some 0,some 1,0,some 6,0),(none,none,1,some 6,0),
  (some 0,some 1,1,some 6,0),(some 0,some 7,1,none,1)]
#guard report mixed == some (some 44,some 62,[5,4,6,5,4,2,7,8,1],2,2,1)
#guard report (takeLeft 17 ++ takeRight 6) == some (some 44,some 62,[5,4,5,4,6,2,7,8,1],2,2,1)
#guard zero == some ([9,8,7,1],0,0)
#guard checks == (true,true,false,false,false,false)
#guard !decide (Cross [⟨5,50,.free⟩] [⟨5,50,.read⟩])
#guard !decide (Cross [⟨5,50,.write 9⟩] [⟨6,50,.read⟩])
end SHITalgebra.L1ParInterleaveTests

namespace SHITalgebra.L1ParChannelTests
open Owner L1.ParChannel
open L1.Unified (discard)
open L1ParScopeTests (demo two roundsLeft roundsRight)
open L1ParInterleaveTests (replay)

def port : Port := ⟨5,20,30,6⟩
def left (n : Nat) := List.replicate n (Tick.work true)
def right (n : Nat) := List.replicate n (Tick.work false)

-- 左臂发出载荷后，右臂仍能创建和读写本轮局部量。第二轮左臂提前返回。
def first := left 7 ++ [.send] ++ right 4 ++ [.receive,.work true]
def second := right 2 ++ left 6 ++ [.send] ++ right 2 ++ [.receive,.work true,.work false]
def both := first ++ second

def plan (ts : List Tick) (p : Port := port) :=
  lower [] discard demo p two (roundsRight 2) ts

example (pass : plan both = some piece) :=
  coverage pass (.step .leave) .skip

def snapshots := do
  let xs ← replay (← plan both)
  [8,12,13,15,28,29,30,31].mapM fun n => do
    let (e,h) ← Owner.run (xs.take (4+n))
    return (e 5,e 20,e 30,h.data 50,h.epoch 50,h.acc)

def report (ts : List Tick) := do
  let xs ← replay (← plan ts)
  let (e,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,k) ← Owner.run xs
  let moves := xs.filterMap fun | Instr.move x y => some (x,y) | _ => none
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  return (moves,frees,(e 7).bind h.data,(e 8).bind h.data,k.epoch 40,k.epoch 50,k.epoch 60)

def zero := do
  let piece ← lower [] discard demo port (roundsLeft 0) (roundsRight 0) [.work false,.work true]
  let xs ← replay piece
  let (_,k) ← Owner.run xs
  return (k.epoch 50,k.epoch 60)

-- 即使擦去通信后的调度一致，也不能漏发、重发或让发方提前继续。
def noSend := left 7 ++ right 4 ++ [.receive,.work true] ++ second
def twice := left 7 ++ [.send,.send] ++ right 4 ++ [.receive,.work true] ++ second
def premature := left 6 ++ [.send,.work true] ++ right 4 ++ [.receive,.work true] ++ second
def bypass := left 7 ++ right 4 ++ [.work true,.work false,.work true] ++ second
def checks := ([both,noSend,twice,premature,bypass,first,first ++ [.receive] ++ second].map
    fun ts => (plan ts).isSome,
  [port,{port with queue := 1},{port with dest := 4},{port with dest := 20},
    {port with payload := 4},{port with marker := 5}].map fun p => (plan both p).isSome)

#guard [noSend,twice,premature,bypass].all fun ts => bits ts == bits both
#guard snapshots == some [(none,some 50,none,some 6,0,6),(none,some 50,none,some 6,0,6),
  (none,none,some 50,some 6,0,6),(none,none,none,none,1,6),
  (none,some 50,none,some 7,1,6),(none,none,some 50,some 7,1,6),
  (none,none,some 50,some 7,1,7),(none,none,none,none,2,7)]
#guard report both == some ([(5,20),(20,30),(5,20),(20,30),(9,7),(3,8)],
  [30,6,4,30,6,4,2,7,8,1],some 44,some 62,2,2,2)
#guard zero == some (0,0)
#guard checks == ([true,false,false,false,false,false,false],[true,false,false,false,false,false])

end SHITalgebra.L1ParChannelTests

namespace SHITalgebra.L1ParPipelineTests
open Owner L1.ParPipeline
open L1.Unified (discard)
open L1.ParChannel (Tick)
open L1ParScopeTests (demo roundsRight stopLeft)
open L1ParChannelTests (port left right)
open L1ParInterleaveTests (replay)
open L1UnifiedParallelTests (rd wr)

-- 分配器 4 提到循环外。载荷 5 在两个槽轮换，队列 20 仍然只能存一条消息。
def prog : L1.ParScope.Program :=
  {demo with left := {demo.left with
    setup := demo.left.setup ++ [.root 4 40 0 .allocator]
    body := {demo.left.body with init := [.alloc 5 50 1 .value 4]}}}

def config : Config := ⟨port,50,51⟩
def back := prog.left.body.step ⟨[rd 5,wr 5 6,rd 5,wr 2 81],none⟩
def leave := prog.left.body.step ⟨[rd 5,wr 5 7,wr 9 44],some (.owned 9)⟩

theorem two : L1.ParScope.Runs prog.left.body [back,leave] (.owned 9) :=
  .again (.right .step) rfl (.leave (.left (.next .step .ret)) rfl)

theorem three : L1.ParScope.Runs prog.left.body [back,back,leave] (.owned 9) :=
  .again (.right .step) rfl two

def takeOne := right 4 ++ [.receive]
def overlap := left 6 ++ [.send] ++ left 5 ++ takeOne ++ [.send] ++ takeOne ++ right 1
def overflow := left 6 ++ [.send] ++ left 5 ++ [.send] ++ takeOne ++ takeOne ++ right 1
def bypass := left 6 ++ [.work true] ++ left 5 ++ takeOne ++ [.send] ++ takeOne ++ right 1
def plan (ts : List Tick) (c : Config := config) := lower [] discard prog c two (roundsRight 2) ts
example (pass : plan overlap = some piece) := coverage pass (.step .leave) .skip

def atStep (n : Nat) := do
  let xs ← replay (← plan overlap)
  Owner.run (xs.take (5+n))

def snapshots := [7,12,17,20,21,27,28].mapM fun n => do
  let (e,h) ← atStep n
  return (e 5,e 20,e 30,h.data 50,h.data 51,h.acc)

-- 从实际双槽都活着的前缀尝试发送，核对原有消息和待发消息。
def retry := do
  let (e,h) ← atStep 12
  let (ok,b) := Mailbox.tryOffer {} (⟨e,h,false,false⟩ : Mailbox.State 20) 5
  let xs ← replay (← plan overlap)
  let (next,k) ← Owner.evalWith Heap.step b.env b.heap ((xs.drop (5+12)).take 8)
  let (again,m) := Mailbox.tryOffer {} (⟨next,k,false,false⟩ : Mailbox.State 20) 5
  return ((ok,b.env 20,b.env 5,b.heap.data 50,b.heap.data 51),(again,m.env 20,m.env 5))

def report (p : Option L1.Unwind.Piece) := do
  let xs ← replay (← p)
  let (e,h) ← Owner.run (xs.takeWhile (· != Instr.read 7))
  let (_,k) ← Owner.run xs
  let slots := xs.filterMap fun | Instr.create 5 s _ => some s | _ => none
  let frees := xs.filterMap fun | Instr.free x => some x | _ => none
  return (slots,frees,(e 7).bind h.data,(e 8).bind h.data,k.epoch 50,k.epoch 51,k.epoch 40)

def rotated := report (lower [] discard prog config three (roundsRight 3)
  (left 6 ++ [.send] ++ left 6 ++ takeOne ++ [.send] ++ left 5 ++ takeOne ++
    [.send] ++ takeOne ++ right 1))
def zero := report (lower [] discard prog config
  (show L1.ParScope.Runs prog.left.body [stopLeft] (.owned 2) from .stop)
  (roundsRight 0) [.work false,.work true])

def checks := ([overlap,overflow,bypass,takeOne ++ left 6 ++ [.send] ++ left 5 ++
    [.send] ++ takeOne ++ right 1,overlap.dropLast].map fun ts => (plan ts).isSome,
  [51,50,40,60,10].map fun s => (plan overlap {config with spare := s}).isSome)

-- 前一版允许本轮分配器，因为收到消息后才清理它。流水线不能直接放行。
def localAlloc :=
  let ts := left 7 ++ [.send] ++ left 7 ++ takeOne ++ [.send,.work true] ++ takeOne ++ right 1
  ((L1.ParInterleave.lower [] discard demo L1ParScopeTests.two (roundsRight 2) (bits ts)).isSome,
   (lower [] discard demo config L1ParScopeTests.two (roundsRight 2) ts).isSome)

#guard bits overlap == bits bypass
#guard snapshots == some [(none,some 50,none,some 6,none,6),
  (some 51,some 50,none,some 6,some 7,1),(some 51,none,some 50,some 6,some 7,6),
  (some 51,none,none,none,some 7,6),(none,some 51,none,none,some 7,6),
  (none,none,some 51,none,some 7,7),(none,none,none,none,none,7)]
#guard retry == some ((false,some 50,some 51,some 6,some 7),(true,some 51,none))
#guard report (plan overlap) == some ([50,51],[30,6,30,6,4,2,7,8,1],some 44,some 62,1,1,1)
#guard rotated == some ([50,51,50],[30,6,30,6,30,6,4,2,7,8,1],some 44,some 62,2,1,1)
#guard zero == some ([],[4,9,8,7,1],some 2,some 3,0,0,1)
#guard checks == ([true,false,false,false,false],[true,false,false,false,false])
#guard localAlloc == (true,false)
#guard (plan overlap {config with queue := 9}).isNone
#guard (plan overlap {config with dest := 6}).isNone
#guard (plan overlap {config with base := 52}).isNone
#guard (lower [] discard prog config two (roundsRight 1)
  (left 6 ++ [.send] ++ left 5 ++ takeOne ++ [.send] ++ right 1)).isNone

end SHITalgebra.L1ParPipelineTests

namespace SHITalgebra.L1ParCancelTests
open Owner L1.ParCancel
open L1ParScopeTests (roundsRight)
open L1ParChannelTests (left right)
open L1ParPipelineTests (prog config two three takeOne report)
open L1ParInterleaveTests (replay)
open L1UnifiedParallelTests (rd wr)

def pending : Schedule := ⟨left 6 ++ [.send] ++ left 5,[.refused]⟩
def refusedRound (n : Nat) := List.replicate n ProducerStep.work ++ [.refused]
def first : Schedule := ⟨[],refusedRound 6 ++ refusedRound 5⟩
def plan (s : Schedule) := lower [] L1.Unified.discard prog config two (roundsRight 0) s

example (pass : plan pending = some piece) := coverage pass (.step .leave) .skip

-- 退出条件读取、生产者局部清理、父任务销毁队列分别占一个位置。
def snapshots := do
  let xs ← replay (← plan pending)
  [12,13,14,15].mapM fun n => do
    let (e,h) ← Owner.run (xs.take (5+n))
    return (e 5,e 20,e 30,h.data 50,h.data 51,h.epoch 50,h.epoch 51,h.acc)

-- 用同一前缀的实际堆，直接调用 Mailbox.destroy 比对父任务清理。
def destroy := do
  let xs ← replay (← plan pending)
  let (e,h) ← Owner.run (xs.take (5+14))
  let b ← Mailbox.destroy {} (⟨e,h,false,true⟩ : Mailbox.State 20)
  let (f,k) ← Owner.run (xs.take (5+15))
  return (b.destroyed,(Mailbox.destroy {} b).isNone,b.env 20 == f 20,
    b.heap.data 50 == k.data 50,b.heap.epoch 50 == k.epoch 50,b.heap.acc == k.acc)

-- 已接收第一条，第二条入队后退出，第三条发送失败。
def mixed := lower [] L1.Unified.discard prog config three (roundsRight 1)
  ⟨left 6 ++ [.send] ++ takeOne ++ left 6 ++ [.send],refusedRound 5⟩

-- 第二条还未发出就断开，队列已经排空。
def drained := lower [] L1.Unified.discard prog config two (roundsRight 1)
  ⟨left 6 ++ [.send] ++ takeOne,refusedRound 5⟩

-- 右臂在本轮直接 return，最后一条指令清理局部量 6，不接收消息。
def early : L1.ParScope.Program :=
  {prog with right := {prog.right with body := {prog.right.body with
    body := .seq (.step [rd 6,wr 3 62]) (.ret (.owned 3))}}}

theorem earlyExit : L1.ParScope.Runs early.right.body
    [early.right.body.step ⟨[rd 6,wr 3 62],some (.owned 3)⟩] (.owned 3) :=
  .leave (.next .step .ret) rfl

def returned := lower [] L1.Unified.discard early config two earlyExit
  ⟨pending.before ++ right 4,pending.after⟩

-- 仅改动拒发标记不改变普通交错。拒发不能替代工作步骤，普通工作也不能跳过拒发。
def bypass : Schedule := {pending with after := [.work]}
def forged : Schedule := ⟨left 6 ++ [.send] ++ left 4,[.refused,.refused]⟩
def checks :=
  ([pending,first,bypass,forged,⟨pending.before,[]⟩,⟨pending.before,[.refused,.refused]⟩,
    ⟨pending.before ++ [.send],[]⟩].map fun s => (plan s).isSome,
   (lower [] L1.Unified.discard prog config two (roundsRight 1) pending).isSome,
   (L1.ParPipeline.lower [] L1.Unified.discard prog config two (roundsRight 0)
     (pending.before ++ [.work false,.send])).isSome)

#guard pending.bits == bypass.bits
#guard snapshots == some [(some 51,some 50,none,some 6,some 7,0,0,1),
  (some 51,some 50,none,some 6,some 7,0,0,3),(none,some 50,none,some 6,none,0,1,3),
  (none,none,none,none,none,1,1,3)]
#guard destroy == some (true,true,true,true,true,true)
#guard report (plan pending) == some ([50,51],[5,20,4,2,7,8,1],some 44,some 3,1,1,1)
#guard report (plan first) == some ([50,50],[5,5,4,2,7,8,1],some 44,some 3,2,0,1)
#guard report mixed == some ([50,51,50],[30,6,5,20,4,2,7,8,1],some 44,some 62,2,1,1)
#guard report drained == some ([50,51],[30,6,5,4,2,7,8,1],some 44,some 62,1,1,1)
#guard report returned == some ([50,51],[6,5,20,4,2,7,8,1],some 44,some 62,1,1,1)
#guard checks == ([true,true,false,false,false,false,false],false,false)

end SHITalgebra.L1ParCancelTests

namespace SHITalgebra.L1UnifiedProgramTests
open Owner L1.TaskScope L1.Unified
open E.Capability (Key)
open L1UnifiedParallelTests (done)
open L1ParScopeTests (demo two one roundsRight)
open L1ParPipelineTests (prog config)

def plain : Program := .part (.body done)
def notify (k : Key) : Program := .part (.body (.lexical (.invoke k) done))

def owned : L1.TaskScope.Task := ⟨L1Tests.returned,false⟩
def shared : L1.TaskScope.Task := ⟨⟨2,20,7,some 9,.read 2,some .skip,.read 2⟩,true⟩
def childDrop : L1.TaskScope.Task := ⟨L1Tests.dropped,false⟩
def err : Script := .exit .err
def ok : Script := .exit .ok

-- 已有一个共享任务时启动第二个任务。失败直接返回，成功则改名并显式等待。
def group : Script :=
  .spawn 10 shared (.peek 10 (.spawn 11 owned (.move 11 12 (.join 12 ok)) err)) err

def withTails (s : Script) : Program := .tasks s (notify 4) (notify 5)
def compile (src : Program) (parent := [9,4,5]) (child := [8]) :=
  src.lower parent child discard

def decisions (tree : Schedule) (bs : List Bool) : Option (List (Nat × Bool) × Dispatch.Tag) :=
  match tree with
  | .done tag => if bs.isEmpty then some ([],tag) else none
  | .step act next => do
    let (ws,t) ← decisions next bs
    match act with
    | .wait e auto => return ((e.id,auto) :: ws,t)
    | _ => return (ws,t)
  | .branch a b => do
    let flag :: rest := bs | none
    if flag then decisions a rest else decisions b rest

def replay (s : Script) (bs : List Bool) := do
  let out ← compile (withTails s)
  let .tasks tree _ _ := out | none
  let (ws,t) ← decisions tree bs
  let plan ← E.Capability.check (L1.Spawn.grants [9,4,5] [8]) out.piece.code
  let (ops,ks,[]) ← L1UnifiedRouteTests.walk out.piece.code plan bs | none
  let (_,h) ← Owner.run ops
  let frees := ops.filterMap fun | Instr.free x => some x | _ => none
  return (ws,t,ks,frees,h.epoch 10,h.epoch 20)

def moved := Script.spawn 10 shared (.spawn 11 owned (.move 10 12 err) err) err
def reused := Script.spawn 10 owned (.join 10 (.spawn 10 owned ok err)) err
def once (task : L1.TaskScope.Task) (rest : Script := ok) := Script.spawn 10 task rest err

def handles := [group, moved, reused, once owned (.join 10 (.join 10 ok)),
  once owned (.move 10 11 (.join 10 ok)), once owned (.move 10 10 ok),
  once shared (.spawn 10 owned ok err), once shared (.spawn 11 owned (.move 11 10 ok) err),
  .spawn 10 owned ok (.join 10 err), once owned (.peek 10 ok),
  once {owned with shared := true}, once {shared with job.afterJoin := none}].map
    fun s => (compile (withTails s)).isSome

def auth :=
  let check := fun t p c => (compile (.tasks (once t) plain plain) p c).isSome
  let nested := {owned with job.work := .scope 3 30 0 (some 7) (.read 1)}
  [check owned [9] [8],check childDrop [9] [8],check childDrop [9] [8,9],
   check childDrop [] [8,9],check owned [8,9] [],check nested [7,9] [],check nested [9] [7],
   (compile (withTails group) [9,4] [5,8]).isSome,
   (compile (withTails group) [4,5] [8,9]).isSome]

-- 子任务已在串行投影里 free，仍不能在 join 前复用其槽或子任务的临时槽。
def reserved :=
  let run := fun t => (compile (.tasks (once childDrop (.spawn 11 t ok err)) plain plain) [9] [8,9]).isSome
  [run shared,run {shared with job.slot := 10},run {shared with job.work := .scope 3 10 1 none .skip}]

def direct : Rounds := ⟨demo,_,_,_,_,two,one⟩
def messages : Rounds := ⟨demo,_,_,_,_,two,roundsRight 2⟩
def pipe (n : Nat) : Rounds := ⟨prog,_,_,_,_,L1ParPipelineTests.two,roundsRight n⟩
def pending : L1.Unified.Fragment := .cancel (pipe 0) config L1ParCancelTests.pending
def fragments : List L1.Unified.Fragment := [
  .body done,.flow L1ParFlowTests.demo L1ParFlowTests.interleaved,.loop L1ParLoopTests.demo,
  .rounds demo,.interleave direct L1ParInterleaveTests.mixed,
  .transfer messages L1ParChannelTests.port L1ParChannelTests.both,
  .pipeline (pipe 2) config L1ParPipelineTests.overlap,pending,
  .interleave direct [],.pipeline (pipe 2) config L1ParPipelineTests.overflow,
  .cancel (pipe 0) config L1ParCancelTests.bypass]

def accepts (src : Program) := (compile src).isSome
def results := fragments.map fun frag => accepts (.part frag)

-- 同一条路径上复用槽 10。先清理任务，再运行流水线和普通后段。
def joined : Program := .seq (.tasks group (.part pending) plain) (notify 4)
def combined := do
  let out ← compile joined
  let plan ← E.Capability.check (L1.Spawn.grants [9,4,5] [8]) out.piece.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk out.piece.code plan [true,true] | none
  let (_,h) ← Owner.run ops
  return (keys,ops.filterMap (fun | Instr.free x => some x | _ => none),
    h.epoch 10,h.epoch 20,h.epoch 50,h.epoch 51)

#guard replay group [true,true] == some ([(1,false),(0,true)],.ok,[17,18,18,8],[1,2],1,1)
#guard replay group [true,false] == some ([(0,true)],.err,[18,18,10],[1,2],1,1)
#guard replay group [false] == some ([],.err,[18,10],[2],0,1)
#guard replay moved [true,true] == some ([(1,true),(0,true)],.err,[17,18,18,10],[1,2],1,1)
#guard replay reused [true,true] == some ([(0,false),(1,true)],.ok,[17,18,17,18,8],[1,1],2,0)
#guard handles == [true,true,true,false,false,false,false,false,false,false,false,false]
#guard auth == [true,false,true,false,false,false,true,false,false]
#guard reserved == [true,false,false]
#guard results == [true,true,true,true,true,true,true,true,false,false,false]
#guard combined == some ([17,18,18,8],[1,2,5,20,4,2,7,8,1],2,2,1,1)

-- 第二次启动失败，错误出口只能等待第一个任务。把原 Body 的回放接入整个证明。
theorem earlyReturn :
    ∃ out ops keys, compile (.tasks group plain plain) = some out ∧
      out.Run ops keys ∧ out.Settled [9,4,5] [8] ∧
      ∃ h, Owner.run ops = some (empty,h) ∧ ∀ z, h.data z = none := by
  let tree := (L1.TaskScope.emit [9,4,5] [8] 0 [] group).get (by rfl)
  let raw := (L1.Unified.lower [9,4,5] discard done).get (by rfl)
  let out := Output.tasks tree (.part raw) (.part raw)
  have built : compile (.tasks group plain plain) = some out := by rfl
  have path : L1.TaskScope.Path tree [.start ⟨0,shared⟩,.peek ⟨0,shared⟩,
      .failed owned,.wait ⟨0,shared⟩ true] .err := .yes (.step (.step (.no (.step (.step .done)))))
  have leaf : L1.Unified.lower [9,4,5] discard done = some raw := by rfl
  obtain ⟨_,_,_,_,trace,_,_,_⟩ := L1.Unified.coverage leaf .leave .skip
  obtain ⟨_,_,_,run⟩ := Output.run_tasks (yes := .part raw) (no := .part raw) path (.part trace)
  obtain ⟨settled,_,_,_,h,finish,_,clean,_⟩ := Program.coverage built run
  exact ⟨_,_,_,built,run,settled,h,finish,clean⟩

end SHITalgebra.L1UnifiedProgramTests
