import Tests.L1
import Tests.Assembly

namespace SHITalgebra.L1UnifiedTests
open Owner L1.Unified
open SHITalgebra.L1LoopTests (walk)
open SHITalgebra.L1.Unwind (Handler)

def handlers : Dispatch.Cases Handler :=
  ⟨⟨.owned 12,.read 12⟩,⟨.plain,.invoke 11⟩⟩
def host := [8,9,11]

def passTo (x : Name) : Signature :=
  {shared := [1,1],owned := .owned 2,into := ⟨.owned x,.plain⟩}

def failure : Body := .leave (.ret .err .plain)
def success (x : Name) : Body := .leave (.ret .ok (.owned x))

-- 名字 1 可重复共享，2 随每次调用移交，3 从未交给子调用。
def leaf : Body :=
  .lexical (.scope 7 70 0 (some 9) (.seq (.invoke 8) (.write 2 41)))
    (.branch 1 (success 2) failure)

def middle (inner : Body) (sig : Signature := passTo 5) : Body :=
  .step [.root 6 60 0 .value]
    (.call sig inner (.step [.read 5] (success 5)) failure)

def program (mid : Body) : Body :=
  .step [.root 1 10 1 .value,.root 2 20 13 .value,.root 3 30 0 .allocator]
    (.loop 1 (.call (passTo 4) mid
      (.step [.move 4 2] (.leave (.jump .continueLoop))) failure)
      (success 2))

def sample := program (middle leaf)

def accepts (b : Body) := (L1.Unified.lower host handlers b).isSome

def replay (bs : List Bool) := do
  let piece ← L1.Unified.lower host handlers sample
  let plan ← E.Capability.check host piece.code
  let (xs,[]) ← walk plan bs | none
  let (_,h) ← Owner.run xs
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (h.acc,freed,h.epoch 20,h.epoch 60,h.epoch 70)

-- 前面的 true 是循环回边，false 停止重复，最后一位选择正常出口或提前返回。
#guard replay [false,true] == some (13,[3,1,12],1,0,0)
#guard replay [true,true,false,true] == some (41,[7,6,7,6,3,1,12],1,2,2)
#guard replay [true,false,false] == some (1,[7,6,7,2,6,3,1],1,2,2)
def scopeCall := program (middle
  (.scope (.direct {shared := [1],body := [.read 1]} (.leave (.jump .fallthrough))) leaf))
-- 若错误地允许把共享的 1 转成所有者，内层会修改它再移回，最终表仍可配平。
def upgrade := program (.call {owned := .owned 1,into := ⟨.owned 5,.plain⟩}
  (.step [.write 1 99] (success 1))
  (.step [.move 5 1] (success 2)) failure)
def hidden := program (middle leaf {passTo 5 with shared := [1,3]})
def crossed := program (middle (.leave (.jump .breakLoop)))
def escaped := program (middle (.step [.alloc 9 90 0 .value 3] leaf))

def core := do
  let p ← L1.Unified.lower host handlers sample
  let _ ← E.check host (.part (.core p.code.resources))
  return p.code.needs.eraseDups

#guard core.isSome
#guard accepts sample
#guard accepts scopeCall
#guard !accepts upgrade
#guard !accepts hidden
#guard !accepts crossed
#guard !accepts escaped
#guard (L1.Unified.lower [9,11] handlers sample).isNone
#guard (L1.Unified.lower [8,11] handlers sample).isNone
#guard (L1.Unified.lower [8,9] handlers sample).isNone
#guard !accepts (program (middle (.step [.write 1 99] leaf)))
#guard !accepts (program (middle (.lexical (.write 1 99) leaf)))
#guard !accepts (program (middle (.step [.read 3] leaf)))
#guard !accepts (program (middle leaf {passTo 5 with shared := [1,2]}))
#guard !accepts (program (middle (.direct {shared := [3]} leaf)))
#guard !accepts (program (middle (.lexical (.lend 1 9 .skip) leaf)))
#guard !accepts (program (middle (.branch 3 (success 2) failure)))
#guard !accepts (program (.call (passTo 5) leaf (success 5) (success 5)))
#guard !accepts (program (middle (.step [.read 5] leaf)))

example (pass : L1.Unified.lower host handlers sample = some piece) :=
  L1.Unified.accepts_core pass

end SHITalgebra.L1UnifiedTests

namespace SHITalgebra.L1UnifiedRouteTests
open Owner L1.Unified L1UnifiedTests
open E.Capability (Key Code)

-- 沿同一组选择同时读取代码中的授权请求和 E 计划中的资源动作。
def walk : Code → E.Plan → List Bool → Option (List Instr × List Key × List Bool)
  | .resource (.block _), .block xs, bs => some (xs,[],bs)
  | .request k, .block [], bs => some ([],[k],bs)
  | .seq a b, .seq l r, bs => do
    let (xs,ks,tail) ← walk a l bs
    let (ys,js,rest) ← walk b r tail
    return (xs ++ ys,ks ++ js,rest)
  | .branch a _, .branch l _, true :: bs => walk a l bs
  | .branch _ b, .branch _ r, false :: bs => walk b r bs
  | .loop body, .loop plan, bs => do
    let mut rest := bs
    let mut ops := []
    let mut keys := []
    for _ in [:bs.length] do
      match rest with
      | true :: tail =>
        let (xs,ks,next) ← walk body plan tail
        ops := ops ++ xs
        keys := keys ++ ks
        rest := next
      | false :: tail => return (ops,keys,tail)
      | [] => none
    none
  | _, _, _ => none

def replayPath (bs : List Bool) := do
  let piece ← L1.Unified.lower host handlers sample
  let plan ← E.Capability.check host piece.code
  let (ops,ks,[]) ← walk piece.code plan bs | none
  let (_,h) ← Owner.run ops
  let moves := ops.filterMap fun | Instr.move x y => some (x,y) | _ => none
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (ks,moves,freed,h.epoch 20,h.epoch 60,h.epoch 70)

#guard replayPath [false,true] == some ([],[(2,12)],[3,1,12],1,0,0)
#guard replayPath [true,true,false,true] ==
  some ([8,9,8,9],[(2,5),(5,4),(4,2),(2,5),(5,4),(4,2),(2,12)],[7,6,7,6,3,1,12],1,2,2)
#guard replayPath [true,false,false] ==
  some ([8,9,8,9,11],[(2,5),(5,4),(4,2)],[7,6,7,2,6,3,1],1,2,2)
#guard (replayPath [true,false]).isNone
#guard (replayPath [false,true,true]).isNone

-- 直接给出源动作和请求，独立于回放器和编译结果。
def setupOps : List Instr := [.create 1 10 1,.create 2 20 13,.create 3 30 0]
def attempt : List Instr := [.read 1,.create 6 60 0,.create 7 70 0,.write 2 41,.read 1]
def roundOps : List Instr := attempt ++ [.move 2 5,.read 5,.move 5 4,.move 4 2]

theorem zero : Route sample (setupOps ++ [.read 1]) [] (.ret .ok (.owned 2)) :=
  .step (.loopStop .leave)

def loopBody : Body :=
  .loop 1 (.call (passTo 4) (middle leaf) (.step [.move 4 2] (.leave (.jump .continueLoop)))
    failure) (success 2)

def repeatOps {α : Type} (xs : List α) : Nat → List α → List α
  | 0, tail => tail
  | n+1, tail => xs ++ repeatOps xs n tail

theorem rounds {xs keys dest} (last : Route loopBody xs keys dest) (n : Nat) :
    Route loopBody (repeatOps roundOps n xs) (repeatOps [8,9] n keys) dest := by
  induction n with
  | zero => exact last
  | succ n ih =>
    exact .loopAgain (flow := .continueLoop)
      (.call (t := .ok) (.step (.call (t := .ok)
        (.lexical (.scope (.seq .invoke .write)) (.left .leave)) (.step .leave)))
        (.step .leave)) (by decide) ih

theorem failed (n : Nat) : Route sample (setupOps ++ repeatOps roundOps n attempt)
    (repeatOps [8,9] n [8,9]) (.ret .err .plain) :=
  .step (rounds (.loopReturn (.call (t := .err) (.step (.call (t := .err)
    (.lexical (.scope (.seq .invoke .write)) (.right .leave)) .leave)) .leave)) n)

theorem succeeded (n : Nat) : Route sample (setupOps ++ repeatOps roundOps n [.read 1])
    (repeatOps [8,9] n []) (.ret .ok (.owned 2)) :=
  .step (rounds (.loopStop .leave) n)

example (pass : L1.Unified.lower host handlers sample = some piece) :=
  L1.Unified.coverage pass zero .read

example (pass : L1.Unified.lower host handlers sample = some piece) (n : Nat) :=
  L1.Unified.coverage pass (failed n) .invoke

example (pass : L1.Unified.lower host handlers sample = some piece) (n : Nat) :=
  L1.Unified.coverage pass (succeeded n) .read

end SHITalgebra.L1UnifiedRouteTests

namespace SHITalgebra.L1UnifiedRecTests
open Owner L1.Unified L1UnifiedTests
open L1.UnifiedRec (Site)
open L1UnifiedRouteTests (setupOps walk)

-- 0 调 1，1 创建私有临时量后再调 0。两次返回各写一次所有者。
def site : Site := {
  shared := [1,1], owned := .owned 2, count := 2, target := 0
  defs := fun j => if j = 0 then
    .branch 1 (.call 1 (.write 2 31 .ret)) (.write 2 17 .ret)
  else .init 9 90 1 (.call 0 (.read 9 (.write 2 23 .ret))) }

def nested := [false,true] ++ List.replicate 12 false
def short := List.replicate 4 false

def observe (bits : List Bool) := do
  let (stack,es) ← site.observe bits
  let (_,h) ← Owner.run (setupOps ++ es.map Creation.Event.instr)
  return (stack.length,h.data 20,stack.map fun (frame : Recursion.Activation site.count) => frame.heap.data 90)

#guard observe short == some (0,some 17,[])
#guard observe (nested.take 8) == some (3,some 17,[none,some 1,none])
#guard observe nested == some (0,some 31,[])

def test (p : Site) := program (.recursive p (.lexical (.invoke 8) (success 2)))
def loop : Body := .loop 1
  (.call (passTo 4) (.recursive site (.lexical (.invoke 8) (success 2)))
    (.step [.move 4 2] (.leave (.jump .continueLoop))) failure)
  (success 2)

theorem turn {xs ks d es} (done : site.Returns es) (after : Route loop xs ks d) :
    Route loop (.read 1 :: (es.map Creation.Event.instr ++ [.move 2 4,.move 4 2] ++ xs))
      (8 :: ks) d := by
  have path := Route.loopAgain (z := 1) (flow := .continueLoop)
    (inner := Body.call (passTo 4) (.recursive site (.lexical (.invoke 8) (success 2)))
      (.step [.move 4 2] (.leave (.jump .continueLoop))) failure)
    (.call (t := .ok) (.recursive done (.lexical .invoke .leave)) (.step .leave))
    (by decide) after
  have moves : returnedMoves (passTo 4) .ok (.owned 2) = [.move 2 4] := rfl
  simpa [loop,moves,L1.Resume.source,List.append_assoc,Creation.Event.instr] using path

theorem shallow : site.Returns [.read 1,.write 2 17] := ⟨short,rfl⟩
theorem deep : site.Returns [.read 1,.read 1,.write 2 17,.write 2 23,.write 2 31] :=
  ⟨nested,rfl⟩

theorem twice : Route (test site) (setupOps ++
    [.read 1,.read 1,.write 2 17,.move 2 4,.move 4 2,
     .read 1,.read 1,.read 1,.write 2 17,.write 2 23,.write 2 31,.move 2 4,.move 4 2,
     .read 1]) [8,8] (.ret .ok (.owned 2)) :=
  .step (turn shallow (turn deep (.loopStop .leave)))

example (pass : L1.Unified.lower host handlers (test site) = some piece) :=
  L1.Unified.coverage pass twice .read

-- E 计划的选择位与递归栈的执行步数无关。每个 true 开始一次读写。
def replayTwo := do
  let piece ← L1.Unified.lower host handlers (test site)
  let plan ← E.Capability.check host piece.code
  let r := [true,true]
  let w17 := [true,false,false,true]
  let w23 := [true,false,false,false,true]
  let w31 := [true,false,true]
  let choices := [true] ++ r ++ w17 ++ [false,true] ++ r ++ r ++ w17 ++ w23 ++ w31 ++ [false,false]
  let (ops,ks,[]) ← walk piece.code plan choices | none
  let (_,h) ← Owner.run ops
  let writes := ops.filterMap fun | Instr.write x v => some (x,v) | _ => none
  let frees := ops.filterMap fun | Instr.free x => some x | _ => none
  return (ks,writes,frees,h.acc)

#guard replayTwo == some ([8,8],[(2,17),(2,17),(2,23),(2,31)],[3,1,12],31)

-- 第二个定义即使不被当前路径选中，也必须接受权限和帧检查。
def badWrite : Site := {site with defs := fun j => if j.val = 0 then .ret else .write 1 5 .ret}
def badFrame : Site := {site with defs := fun j => if j.val = 0 then .ret else .read 9 .ret}
def upgrade : Site := {site with shared := [],owned := .owned 1,defs := fun _ => .ret}
def hidden : Site := {site with shared := [3],defs := fun _ => .ret}
def spin : Site := {site with defs := fun j => .call j .ret}
#guard accepts (test site)
#guard !accepts (test badWrite)
#guard !accepts (test badFrame)
#guard !accepts (test upgrade)
#guard !accepts (test hidden)
#guard !accepts (test {site with owned := .pair (.owned 2) (.owned 2)})
#guard accepts (test spin)

-- 永远只压栈的程序没有返回见证，即使后段本身能通过静态检查。
theorem neverReturns (es : List Creation.Event) : ¬ spin.Returns es := by
  rintro ⟨bits,done⟩
  suffices ∀ tail : Recursion.Stack spin.count,
      L1.RecGroup.run spin.args spin.group ({code := spin.group spin.target} :: tail) bits ≠
        some ([],es) from this [] done
  clear done
  have self : spin.group spin.target = .call spin.target .ret := rfl
  induction bits with
  | nil => intro tail; simp [L1.RecGroup.run]
  | cons bit bits ih =>
    intro tail
    rw [L1.RecGroup.run]
    simp only [self,Recursion.tick]
    exact ih ({code := .ret} :: tail)

theorem blocked {ops ks d} : ¬ Route (.recursive spin (success 2)) ops ks d := by
  intro path
  cases path with
  | recursive done _ => exact neverReturns _ done

end SHITalgebra.L1UnifiedRecTests

namespace SHITalgebra.L1UnifiedChangeTests
open Owner L1.Unified
open L1ResumeTests (caller pair)
open L1UnifiedRouteTests (walk)
open L1RecChangeTests (sample outer left right fresh program depGroup)

def site : L1.UnifiedChange.Site := ⟨3,sample.defs,sample.target⟩
def result : Body := .leave (.ret .ok (.owned 10))
def sig : Signature := {shared := [3],owned := outer.base.owned,into := ⟨.owned 14,.plain⟩}
def finish : Body := .step [.read 14,.read 3] (.leave (.ret .ok (pair 14)))
def nested (u := site) (tail := result) (args := sig) : Body :=
  .step outer.setup (.call args (.changeArgs u tail) finish (.leave (.ret .err .plain)))
def sampleBody := nested site result sig

-- 0 在环外，1 和 2 构成环。完整绕行次数分别给下降和返回两侧。
def choices : Nat → List Bool
  | 0 => [true]
  | n+1 =>
    let turns := List.replicate (n / 2) true ++ [false]
    false :: (turns ++ [n % 2 == 0] ++ turns)

def replay (depth : Nat) := do
  let piece ← L1.Unified.lower [7] caller sampleBody
  let plan ← E.Capability.check [7] piece.code
  let (ops,keys,[]) ← walk piece.code plan (choices depth) | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (keys,h.acc,freed,h.epoch 20,h.epoch 70,h.epoch 80,h.epoch 90)

#guard replay 0 == some ([7],11,[2,6,3,12,11],1,0,1,0)
#guard replay 1 == some ([7],21,[2,4,3,12,11],1,0,1,0)
#guard replay 2 == some ([7],44,[2,7,9,4,3,12,11],1,1,1,1)
#guard replay 5 == some ([7],44,[2,7,2,7,2,8,9,8,9,4,3,12,11],3,2,3,2)

-- 单独回放生成的摘要，逐条核对全轨迹，包含自动释放。
deriving instance BEq for Owner.Instr

def agrees (d : Nat) : Bool := (do
  let piece ← L1.UnifiedChange.plan sample.defs sample.target 3
  let (ops,[],[]) ← walk piece.code piece.plan (choices d) | none
  let expected ← L1.RecChange.trace sample.defs sample.target d
  return ops == expected).getD false
#guard (List.range 33).all agrees

theorem path (d : Nat) : Route sampleBody
    (outer.ops ++ (L1.UnifiedChange.source site.defs site.target d ++ [] ++
      [.move 10 14] ++ [.read 14,.read 3])) [] (.ret .ok (pair 14)) :=
  .step (.call (t := .ok) (.changeArgs d .leave) (.step .leave))

example (pass : L1.Unified.lower [7] caller sampleBody = some piece) (d : Nat) :=
  L1.Unified.coverage pass (path d) (.seq .invoke .read)

def accepts (b : Body) := (L1.Unified.lower [7] caller b).isSome
def changed (p : L1.RecChange.Proc 3) : L1.UnifiedChange.Site :=
  ⟨3,(program outer p right).defs,0⟩
def stale := nested site (.step [.read 2] result) sig
def wrongInput : Body := .step (L1RecChangeTests.setup 2 21)
  (.changeArgs site (.leave (.ret .ok (pair 10))))
def badOutput := nested (changed {left with up := fresh 9 11 80 44}) result sig
def hidden := nested site result {sig with shared := []}
-- 11 是组内的返回名。处理器使用新名字 15，避免同名交接干扰依赖比较。
def deps (dependent : Bool) :=
  let defs := depGroup dependent
  let hs := {caller with ok := ⟨.pair (.owned 15) (.owned 12),.read 12⟩}
  (L1.Unified.lower [7] hs (.step (defs 0).setup (.changeArgs ⟨2,defs,0⟩
    (.leave (.ret .ok (.pair (.owned 11) (.owned 8))))))).isSome

#guard accepts sampleBody
#guard !accepts stale
#guard !accepts wrongInput
#guard !accepts badOutput
#guard !accepts hidden
#guard !accepts (nested site result {sig with owned := .owned 2})
#guard !accepts (nested (changed {left with down := fresh 2 7 71 27}) result sig)
#guard (L1.Unified.lower [] caller sampleBody).isNone
#guard deps false
#guard !deps true

-- 每轮复用同一入口。样本写 1，真实调用前写 99，递归不能重建样本。
def selfCall : L1.UnifiedChange.Site := {
  count := 1, target := 0
  defs := fun _ => {
    setup := [.root 3 30 1 .value], target := 0
    base := {shared := [3],body := [.read 3]}
    down := {shared := [3],body := [.read 3]}
    up := {shared := [3],body := [.read 3]} } }

def repeated := do
  let body := Body.step [.root 3 30 1 .value,.write 3 99]
    (.loop 3 (.changeArgs selfCall (.leave (.jump .continueLoop))) (.leave (.ret .ok .plain)))
  let piece ← L1.Unified.lower [] discard body
  let plan ← E.Capability.check [] piece.code
  let (ops,[],[]) ← walk piece.code plan [true,false,false,true,true,false,true,false,false] | none
  let (_,h) ← Owner.run ops
  return (h.acc,h.epoch 30,ops.count (Instr.read 3))

#guard repeated == some (99,1,7)

end SHITalgebra.L1UnifiedChangeTests

namespace SHITalgebra.L1UnifiedContainerTests
open Owner L1.Unified
open L1.TakeLast (Input)
open L1RecUseTests (session reinsert hold badRead badEmpty duplicate)
open L1RecGrowTests (values)
open L1TakeLastTests (sample caller)
open L1ResumeTests (pair)
open L1UnifiedRouteTests (walk)

def useBody (vs : List Nat) (b : L1.RecUse.Body) : Body :=
  .step sample.setup (.container sample.layout vs b
    (.step [.read 8] (.leave (.ret .ok (pair 8)))))

def runUse (vs : List Nat) (b : L1.RecUse.Body) := do
  let piece ← L1.Unified.lower [7] L1ResumeTests.caller (useBody vs b)
  let plan ← E.Capability.check [7] piece.code
  let (ops,keys,[]) ← walk piece.code plan [] | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (keys,h.acc,freed,h.epoch 102,h.epoch 103)

#guard runUse values .done == some ([7],3,[100,101,102,12,11],1,0)
#guard runUse values session == some ([7],3,[5,100,101,102,12,11],1,1)
#guard runUse values reinsert == some ([7],3,[6,100,101,102,12,11],1,1)
#guard runUse [] session == some ([7],1,[100,12,11],0,0)
#guard runUse [41] hold == some ([7],0,[5,12,11],0,0)
#guard (runUse [] badRead).isNone
#guard (runUse values badEmpty).isNone
#guard (runUse values duplicate).isNone
#guard (runUse values (.pop 1 .done .done)).isNone

-- 1 归外层，2 交给内层函数。非空时 8 和 2 分别移交到 14 和 15。
def sig : Signature :=
  {owned := .owned 2,into := ⟨.pair (.owned 14) (.owned 15),.plain⟩}
def found : Body := .leave (.ret .ok (.pair (.owned 8) (.owned 2)))
def empty : Body := .leave (.ret .err .plain)
def success : Body :=
  .lexical (.invoke 5) (.step [.read 15] (.leave (.ret .ok (.pair (pair 14) (.owned 15)))))
def nested (i : Input) (slot := 90) (yes := found) (no := empty) : Body :=
  .step sample.setup (.call sig (.takeLast sample.layout slot i yes no) success empty)
def host := [5,7,9]
def body (i : Input) := nested i 90 found empty
def accepts (b : Body) := acceptsStatic host caller b

def replay (vs : List Nat) := do
  let input := Input.ofList vs
  let piece ← L1.Unified.lower host caller (body input)
  let plan ← E.Capability.check host piece.code
  let (ops,keys,[]) ← walk piece.code plan [input.tag == Dispatch.Tag.ok] | none
  let (_,h) ← Owner.run ops
  let freed := ops.filterMap fun | Instr.free x => some x | _ => none
  return (keys,h.acc,freed,h.epoch 90,h.epoch 20,h.epoch 10)

#guard replay [] == some ([9],0,[8,1],0,1,1)
#guard replay [41] == some ([5,7],41,[13,12,11],1,1,1)
#guard replay values == some ([5,7],41,[100,101,13,12,11],1,1,1)
#guard replay (List.range 17) == some ([5,7],16,Dynamic.names 100 16 ++ [13,12,11],1,1,1)
#guard !accepts (nested .empty 20 found empty)
#guard !accepts (nested .empty 100 found empty)
#guard !accepts (nested (.last [] 1) 90 found (.step [.read 2] empty))
#guard !acceptsStatic [5,7] caller (body (.last [] 1))
#guard !acceptsStatic [9] caller (body .empty)

-- 结果形状与处理器对齐，但遗漏末元所依赖的根。
def exportPair (x : Name) :=
  let hs := {L1ResumeTests.caller with err := ⟨.plain,.skip⟩}
  acceptsStatic [7] hs (.step sample.setup
    (.takeLast sample.layout 90 .empty (.leave (.ret .ok (pair x))) empty))
#guard exportPair 8
#guard !exportPair 2

-- 每轮末尾把容器根交回 2。槽可以再次使用，节点的世代必须推进。
def inLoop (vs : List Nat) : Body :=
  .step sample.setup (.loop 1
    (.container sample.layout vs hold (.step [.move 8 2] (.leave (.jump .continueLoop))))
    (.leave (.ret .ok (pair 2))))

def rounds (vs : List Nat) := do
  let piece ← L1.Unified.lower [7] L1ResumeTests.caller (inLoop vs)
  let plan ← E.Capability.check [7] piece.code
  let (ops,keys,[]) ← walk piece.code plan [true,true,false] | none
  let (_,h) ← Owner.run ops
  return (keys,h.acc,h.epoch 20,h.epoch 100,h.epoch 102)

#guard rounds values == some ([7],2,1,2,2)
#guard rounds [] == some ([7],0,1,0,0)

theorem allRounds (vs : List Nat) :
    ∃ piece, L1.Unified.lower [7] L1ResumeTests.caller (inLoop vs) = some piece ∧
      E.Capability.check [7] piece.code = some piece.plan :=
  static_checked (by rfl)

theorem allInputs (i : Input) :
    ∃ piece, L1.Unified.lower host caller (body i) = some piece ∧
      E.Capability.check host piece.code = some piece.plan :=
  static_checked (by rfl)

theorem readLast (vs : List Nat) (v : Nat) : Route (body (.last vs v))
    (sample.ops ++ ((L1.TakeLast.events sample (.last vs v)).map Creation.Event.instr ++ [] ++
      [.move 8 14,.move 2 15] ++ [.read 15])) [5] (.ret .ok (.pair (pair 14) (.owned 15))) :=
  .step (.call (t := .ok) (.takeLast (input := .last vs v) .leave) (.lexical .invoke (.step .leave)))

theorem noLast : Route (body .empty) (sample.ops ++ [.move 2 8,.write 8 0]) [] (.ret .err .plain) :=
  .step (.call (t := .err) (.takeLast (input := .empty) .leave) .leave)

example (vs : List Nat) (v : Nat) (pass : L1.Unified.lower host caller (body (.last vs v)) = some piece) :=
  coverage pass (readLast vs v) (.seq .invoke .read)

example (pass : L1.Unified.lower host caller (body .empty) = some piece) :=
  coverage pass noLast .invoke

end SHITalgebra.L1UnifiedContainerTests

namespace SHITalgebra.L1UnifiedViewsTests
open Owner L1.Unified
open E.Dep.Flow.Views (Window Layout)
open L1.Unwind (ByteTree)
open ViewsTests (first second memory extra)

def setup : List Creation.Event :=
  [.root 2 20 42 .value,.root 3 30 11 .value,.move 2 7]

def done : Body := .leave (.ret .ok .plain)
def layout := ViewsTests.layout 104
def useWindow (w : Window) (tail : Body := done) (l : Layout := layout) : Body :=
  .step setup (.view ⟨l,w⟩ tail)

def accepts (b : Body) := acceptsStatic [] discard b
def readOnly : Window := {first with
  body := .share 51 53 0 2 (.share 51 54 1 2 (.seq (.access 53 1 .read) (.access 54 0 .read)))}

-- 共享者借用读权限，返回后调用者仍可分段写入，随后把根移走。
def call (shared : List Name) (w : Window) : Body :=
  .step setup (.call {shared} (.view ⟨layout,w⟩ done)
    (.view ⟨layout,second⟩ (.step [.move 7 4,.read 4] done)) done)

#guard accepts (call [7] readOnly)
#guard !accepts (call [] readOnly)
#guard !accepts (call [7] first)
#guard !accepts (call [7] second)
#guard !accepts (useWindow {first with root := 2})
#guard !accepts (useWindow {first with body := .access 7 0 .read})
#guard !accepts (useWindow {first with body := .access 51 2 .read})
#guard !accepts (useWindow {first with body := .share 51 53 0 1 (.access 51 1 (.write 5))})
#guard !accepts (useWindow {first with parts := [(some 3,4)],body := .skip})
#guard !accepts (useWindow first (.step [.read 53] done))
#guard !accepts (useWindow first done (ViewsTests.layout 103))

-- 存储只在中间一步被替换，即使最终复原也拒绝。
def replaced : Storage.Memory := fun a => if a = 101 then some 9 else memory a
def transient := useWindow {first with updates := [extra,replaced,memory]}
#guard !accepts transient

def demo := useWindow first (.view ⟨layout,second⟩ (.step [.move 7 4,.read 4] done))
def report := do
  let p ← L1.Unified.lower [] discard demo
  let .seq .empty (.seq (.window s b xs _) (.seq (.window t c ys _) _)) := p.bytes | none
  let bytes := (xs ++ ys).foldl Split.apply {}
  let plan ← E.Capability.check [] p.code
  let (ops,[],[]) ← L1UnifiedRouteTests.walk p.code plan [] | none
  let (_,h) ← Owner.run ops
  return (s,t,b == c,xs.map Split.Event.addr,ys.map Split.Event.addr,
    bytes.data 101,bytes.data 102,bytes.acc,h.acc,h.epoch 20,h.epoch 30)

#guard report == some (20,20,true,[102,101,101],[101,102],11,22,22,42,1,1)

theorem path : Route demo (setup.map Creation.Event.instr ++ [.move 7 4,.read 4]) [] (.ret .ok .plain) :=
  .step (.view (.view (.step .leave)))

example (pass : L1.Unified.lower [] discard demo = some piece) :=
  coverage pass path .skip

-- 回边里两个分支采用不同窗口，退出后只读。不可将两个分支的事件串在一起。
def choices (right : Window) : Body :=
  let back := Body.leave (.jump .continueLoop)
  .step setup (.loop 3
    (.branch 3 (.view ⟨layout,first⟩ back) (.view ⟨layout,right⟩ back))
    (.view ⟨layout,readOnly⟩ done))

def paths := do
  let p ← L1.Unified.lower [] discard (choices second)
  let .seq _ (.seq _ (.seq (.loop (.seq (.seq _ (.branch left right)) _)) after)) := p.bytes | none
  let .seq (.window _ _ xs _) _ := left | none
  let .seq (.window _ _ ys _) _ := right | none
  let .seq (.window _ _ zs _) _ := after | none
  return (xs.map Split.Event.addr,ys.map Split.Event.addr,zs.map Split.Event.addr)

#guard paths == some ([102,101,101],[101,102],[101,101])
#guard !accepts (choices {second with body := .access 52 2 .read})

def transfer := Body.step setup (.call {owned := .owned 7,into := ⟨.owned 8,.plain⟩}
  (.view ⟨layout,first⟩ (.leave (.ret .ok (.owned 7))))
  (.view ⟨layout,{second with root := 8}⟩ done) done)

#guard accepts transfer

end SHITalgebra.L1UnifiedViewsTests

namespace SHITalgebra.L1UnifiedParallelTests
open Owner L1.Unified
open L1.UnifiedParallel (Arms Site ops)
open Storage.SplitCommute (Tagged)
open Storage.Interleave (Shuffle)

def rd (x : Name) : Split.Event := ⟨x,.read⟩
def wr (x n : Nat) : Split.Event := ⟨x,.write n⟩
def setup : List Creation.Event := [.root 1 10 0 .allocator,
  .alloc 2 20 42 .value 1,.alloc 3 30 17 .value 1,.move 2 7]
def arms : Arms := ⟨[rd 1,wr 7 81,rd 7],[rd 1,rd 3,wr 3 62,rd 3]⟩
def mixed : List Tagged := [.inr (rd 1),.inl (rd 1),.inr (rd 3),
  .inl (wr 7 81),.inr (wr 3 62),.inr (rd 3),.inl (rd 7)]
def done : Body := .leave (.ret .ok .plain)
def after : List Creation.Event := [.write 1 9,.move 3 4,.read 4]
def program (s : Site) : Body := .step setup (.parallel s (.step after done))
def accepts (b : Arms) := acceptsStatic [] discard (program b.serial)
def checks := (accepts arms, accepts ⟨[rd 7],[rd 7]⟩, accepts ⟨[rd 7],[wr 7 8]⟩,
  accepts ⟨[wr 7 8],[rd 7]⟩, accepts ⟨[wr 7 8],[wr 7 8]⟩,
  accepts ⟨[],[rd 2]⟩, accepts ⟨[rd 99],[]⟩)
#guard checks == (true,true,false,false,false,false,false)
#guard accepts ⟨[],[]⟩
#guard accepts ⟨[],[rd 7,wr 7 1,wr 7 2,rd 7]⟩
#guard (arms.schedule mixed).isSome
#guard (arms.schedule mixed.reverse).isNone
#guard (arms.schedule mixed.tail).isNone
#guard (arms.schedule (mixed ++ [.inl (rd 7)])).isNone

-- 一个读后写的子任务必须从分叉起独占。汇合后先写共享名，再移动子侧交回的名字。
def report (t : List Tagged) := do
  let site ← arms.schedule t
  let piece ← L1.Unified.lower [] discard (program site)
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan [] | none
  let front := setup.map Creation.Event.instr ++ ops t
  guard (xs.take front.length == front)
  let (_,mid) ← Owner.run front
  let (_,last) ← Owner.run xs
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (mid.data 20,mid.data 30,mid.acc,last.acc,freed,last.epoch 10,last.epoch 20,last.epoch 30)

#guard report mixed == some (some 81,some 62,81,62,[4,7,1],1,1,1)
#guard report arms.serial.trace == some (some 81,some 62,62,62,[4,7,1],1,1,1)

theorem allOrders (t : List Tagged) (order : Shuffle arms.parent arms.child t) :
    ∃ piece, L1.Unified.lower [] discard (program ⟨arms,t,order⟩) = some piece ∧
      E.Capability.check [] piece.code = some piece.plan :=
  static_checked (by rfl)

theorem path (site : Site) : Route (program site)
    (setup.map Creation.Event.instr ++ (ops site.trace ++ after.map Creation.Event.instr))
    [] (.ret .ok .plain) :=
  .step (.parallel (.step .leave))

example (pass : L1.Unified.lower [] discard (program site) = some piece) :=
  coverage pass (path site) .skip

-- 子调用只获得 7 的共享权限，不能通过分叉写它或借走未传入的 1。
def nested (child : List Split.Event) : Body :=
  .step setup (.call {shared := [7],owned := .owned 3,into := ⟨.owned 4,.plain⟩}
    (.parallel (Arms.serial ⟨[rd 3],child⟩) (.leave (.ret .ok (.owned 3))))
    (.step [.write 7 8,.read 4] done) done)

#guard acceptsStatic [] discard (nested [rd 7])
#guard !acceptsStatic [] discard (nested [wr 7 0])
#guard !acceptsStatic [] discard (nested [rd 1])

-- 同一组资源在循环回边重新分派。循环后移交和清理只发生一次。
def rounds (t : List Tagged) := do
  let site ← arms.schedule t
  let body := Body.step setup (.loop 1
    (.parallel site (.leave (.jump .continueLoop))) (.step after done))
  let piece ← L1.Unified.lower [] discard body
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan [true,true,false] | none
  let (_,last) ← Owner.run xs
  let writes := xs.filterMap fun | Instr.write _ n => some n | _ => none
  return (writes,last.acc,last.epoch 10,last.epoch 20,last.epoch 30)

#guard rounds mixed == some ([81,62,81,62,9],62,1,1,1)
#guard !acceptsStatic [] discard (.step setup (.branch 1 done
  (.parallel (Arms.serial ⟨[rd 7],[wr 7 0]⟩) done)))

end SHITalgebra.L1UnifiedParallelTests

namespace SHITalgebra.L1UnifiedChannelTests
open Owner L1.Unified
open L1.UnifiedChannel (Spec)
open ChannelScopeTests (single both)
open ChannelFlowTests (delivered dropped disconnected full retry cancelFull)

def one : Spec := ⟨20,single,[30]⟩
def two : Spec := ⟨20,both,[30,31]⟩
def base : List Creation.Event := [.root 90 9 55 .allocator,.root 8 8 12 .value]
def payloads : List Creation.Event := [.alloc 10 1 84 .value 90,.alloc 11 2 42 .value 90]
def done : Body := .leave (.ret .ok .plain)
def rest := Body.step [.read 90] done
def send (xs : List E.Dep.Flow.Channel.Action) (tail : Body := rest) (p : Spec := one) : Body :=
  .step (base ++ payloads.take 1) (.channel ⟨p,xs⟩ tail)
def many (xs : List E.Dep.Flow.Channel.Action) : Body :=
  .step (base ++ payloads) (.channel ⟨two,xs⟩ rest)
def accepts (b : Body) := acceptsStatic [] discard b

def report (b : Body) (choices : List Bool := []) := do
  let piece ← L1.Unified.lower [] discard b
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan choices | none
  let (_,h) ← Owner.run xs
  let moves := xs.filterMap fun | Instr.move x y => some (x,y) | _ => none
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (moves,freed,h.acc,h.epoch 1,h.epoch 2,h.epoch 9)

#guard report (send delivered.actions) == some ([(10,20),(20,30)],[30,8,90],55,1,0,1)
#guard report (send dropped.actions) == some ([(10,20)],[20,8,90],55,1,0,1)
#guard report (send disconnected.actions) == some ([],[10,8,90],55,1,0,1)
#guard report (many retry.actions) ==
  some ([(10,20),(20,30),(11,20),(20,31)],[31,30,8,90],55,1,1,1)
#guard report (many cancelFull.actions) ==
  some ([(10,20),(20,30),(11,20)],[30,20,8,90],55,1,1,1)
#guard report (many full.actions) == some ([(10,20),(20,30)],[11,30,8,90],55,1,1,1)

-- 已移交的消息、队列名、接收名都不能在汇合后再次读出。
#guard !accepts (send delivered.actions (.step [.read 10] done))
#guard !accepts (send dropped.actions (.step [.read 20] done))
#guard !accepts (send delivered.actions (.step [.read 30] done))
#guard !accepts (send [.cancel,.refused 2 10,.leave 2])
#guard !accepts (send [.send 2 10,.cancel])
#guard !accepts (send [.send 2 10,.send 2 10,.leave 2,.cancel])
#guard !accepts (send [.send 2 10,.receive 31,.leave 2,.drain])
#guard !accepts (send delivered.actions rest {one with queue := 8})
#guard !accepts (send delivered.actions rest {one with destinations := [8,30]})
#guard !accepts (many [.send 2 11,.send 3 10,.cancel,.leave 2,.leave 3])

-- 有活子槽的分配器不能作为消息送走。普通载荷可由外层分配器提供。
def parentAsMessage : Body := .step [.root 10 1 0 .allocator,.alloc 8 8 0 .value 10]
  (.channel ⟨one,delivered.actions⟩ done)
#guard !accepts parentAsMessage

def nested (sig : Signature) := Body.step (base ++ payloads.take 1)
  (.call sig (.channel ⟨one,delivered.actions⟩ done) rest done)
#guard accepts (nested {owned := .owned 10})
#guard !accepts (nested {shared := [10]})
#guard !accepts (nested {})

def rounds := Body.step base (.loop 8
  (.step payloads (.channel ⟨two,cancelFull.actions⟩ (.leave (.jump .continueLoop)))) rest)
#guard report rounds [true,true,false] == some
  ([(10,20),(20,30),(11,20),(10,20),(20,30),(11,20)],[30,20,30,20,8,90],55,2,2,1)

theorem deliveredPath : Route (send delivered.actions)
    ((base ++ payloads.take 1).map Creation.Event.instr ++ [.move 10 20,.move 20 30,.read 90])
    [] (.ret .ok .plain) :=
  .step (.channel (.step .leave))

example (pass : L1.Unified.lower [] discard (send delivered.actions) = some piece) :=
  coverage pass deliveredPath .skip

end SHITalgebra.L1UnifiedChannelTests

namespace SHITalgebra.L1UnifiedJoinTests
open Owner L1.Unified
open L1.UnifiedJoin (Spec Site)
open L1UnifiedParallelTests (rd wr done)
open Storage.SplitCommute (Tagged)
open Storage.Interleave (Shuffle)

def setup : List Creation.Event :=
  [.root 1 10 1 .value,.root 2 20 2 .value,.root 3 30 3 .value]
def leftArm : L1.Direct.Site :=
  {shared := [1],owned := .owned 2,result := .owned 2,into := .owned 7}
def rightArm : L1.Direct.Site :=
  {shared := [1],owned := .owned 3,result := .owned 3,into := .owned 8}
def spec : Spec := ⟨leftArm,rightArm,⟨[rd 1,wr 2 81,rd 2],[rd 1,wr 3 62,rd 3]⟩⟩
def mixed : List Tagged := [.inr (rd 1),.inl (rd 1),.inr (wr 3 62),
  .inl (wr 2 81),.inr (rd 3),.inl (rd 2)]
def program (site : Site) : Body :=
  .step setup (.parReturn site (.step [.read 7,.read 8] done))

def runBody (b : Body) := do
  let piece ← L1.Unified.lower [] discard b
  let plan ← E.Capability.check [] piece.code
  let (xs,[],[]) ← L1UnifiedRouteTests.walk piece.code plan [] | none
  let (_,last) ← Owner.run xs
  let moves := xs.filterMap fun | Instr.move x y => some (x,y) | _ => none
  let freed := xs.filterMap fun | Instr.free x => some x | _ => none
  return (xs,moves,freed,last.acc)

def report (t : List Tagged) := do
  let site ← spec.schedule t
  let (xs,moves,freed,acc) ← runBody (program site)
  let front := setup.map Creation.Event.instr ++ L1.UnifiedParallel.ops t
  guard (xs.take front.length == front)
  let (env,h) ← Owner.run (xs.take (front.length + 2))
  return (moves,env 7,env 8,h.data 20,h.data 30,h.acc,acc,freed)

#guard report mixed == some ([(2,7),(3,8)],some 20,some 30,some 81,some 62,81,62,[8,7,1])
#guard report spec.serial.trace == some ([(2,7),(3,8)],some 20,some 30,some 81,some 62,62,62,[8,7,1])
#guard (spec.schedule mixed.reverse).isNone
#guard (spec.schedule mixed.tail).isNone

theorem allOrders (t : List Tagged) (order : Shuffle spec.work.parent spec.work.child t) :
    ∃ piece, L1.Unified.lower [] discard (program ⟨spec,t,order⟩) = some piece ∧
      E.Capability.check [] piece.code = some piece.plan :=
  static_checked (by rfl)

theorem path (site : Site) : Route (program site)
    (setup.map Creation.Event.instr ++ (L1.UnifiedJoin.source site.spec site.trace ++ [.read 7,.read 8]))
    [] (.ret .ok .plain) := .step (.parReturn (.step .leave))

example (pass : L1.Unified.lower [] discard (program site) = some piece) :=
  coverage pass (path site) .skip

-- 两臂都创建资源。左边返回分配器与子资源，右边留下一个未返回的临时对象。
def fresh : Spec :=
  ⟨{body := [.root 4 40 0 .allocator,.alloc 5 50 1 .value 4],
    result := .pair (.owned 4) (.owned 5),into := .pair (.owned 14) (.owned 15)},
   {body := [.root 6 60 2 .value,.root 9 90 3 .value],result := .owned 6,into := .owned 16},
   ⟨[wr 5 77],[wr 6 88,rd 9]⟩⟩

def freshReport := do
  let (xs,moves,freed,acc) ← runBody (.parReturn fresh.serial (.step [.read 16,.read 15] done))
  let (env,h) ← Owner.run (xs.takeWhile (· != Instr.read 16))
  return (moves,freed,acc,env 9,h.epoch 90,h.data 60)

#guard freshReport == some ([(4,14),(5,15),(6,16)],[9,16,15,14],77,none,1,some 88)

def accepts (p : Spec) (rest := done) :=
  acceptsStatic [] discard (.step setup (.parReturn p.serial rest))

-- 交换两臂的结果，合并后的包仍合法，单臂却交还了别人的资源。
def crossed := {spec with
  left := {leftArm with result := .owned 3}
  right := {rightArm with result := .owned 2}}
def missingParent := {fresh with left :=
  {fresh.left with result := .owned 5,into := .owned 15}}
def checks := (accepts spec,accepts fresh,accepts crossed,accepts missingParent,
  accepts {spec with right := {rightArm with into := .owned 7}},
  accepts {spec with right := leftArm,work := ⟨[],[]⟩},
  accepts {spec with work := ⟨[rd 3],[]⟩},
  accepts {spec with work := ⟨[],[wr 1 5]⟩},
  accepts {fresh with
    right := {fresh.right with body := [.alloc 6 60 2 .value 4]}
    work := ⟨[],[]⟩})
#guard checks == (true,true,false,false,false,false,false,false,false)
#guard !accepts spec (.step [.read 2] done)
#guard !accepts {spec with left := {leftArm with shared := [3]}}
#guard !accepts {spec with left := {leftArm with body := [.write 2 0]}}

-- 即使没有读写也不能把外层的共享参数当作自有资源交给一臂。
def nested (sig : Signature) := Body.step setup
  (.call sig (.parReturn (Spec.serial ⟨{owned := .owned 2},{},⟨[],[]⟩⟩) done) done done)
#guard acceptsStatic [] discard (nested {owned := .owned 2})
#guard !acceptsStatic [] discard (nested {shared := [2]})

end SHITalgebra.L1UnifiedJoinTests
