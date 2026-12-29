import Tests.Stack
import Tests.Owner

namespace SHITalgebra.ETests
open Owner
open Owner.StackExclTests (initial)
open Owner.StackReturnTests (path cleanupOps)
open E (Program Observe)

def newOne : Program := .block [.create 1 8 12]
def freeOne : Program := .block [.free 1]
def unitBody : Program := .seq newOne freeOne
def emptyBlock : Program := .block []

-- 入口与出口均参与判断。分支都漏掉同一资源，汇合成功也不能通过根检查。
example : (E.build Frame.start newOne).isSome = true := by rfl
example : (E.Program.check newOne).isNone = true := by rfl
example : (E.Program.check unitBody).isSome = true := by rfl
example : (E.Program.check (.seq unitBody unitBody)).isSome = true := by rfl
example : (E.build Frame.start (.seq newOne newOne)).isNone = true := by rfl
example : (E.build Frame.start (.branch newOne newOne)).isSome = true := by rfl
example : (E.Program.check (.branch newOne newOne)).isNone = true := by rfl
example : (E.Program.check (.seq (.branch newOne newOne) freeOne)).isSome = true := by rfl
example : (E.build Frame.start (.branch newOne emptyBlock)).isNone = true := by rfl
example : (E.build Frame.start (.loop newOne)).isNone = true := by rfl
example : (E.Program.check (.loop (.branch unitBody emptyBlock))).isSome = true := by rfl

-- 两臂在同一槽留下不同名字。仅比较存活位会误收。
def moved : Program := .block [.move 1 2]
def change : Program := .branch moved emptyBlock
example : (E.build Frame.start (.seq newOne change)).isNone = true := by rfl
example : (E.build Frame.start (.seq newOne (.loop moved))).isNone = true := by rfl
example : (E.Program.check (.seq newOne (.seq moved (.block [.read 1,.free 2])))).isNone = true := by rfl

-- 一轮完整程序经过初始化、带提前返回的混合借用调用、普通调用或直接转移、最后清理。
def mixed : E.Mixed := ⟨6,10,[11,12],.pair (.owned 4) (.owned 5),30,StackReturnTests.loop⟩
def relay : Program := .call (.owned 30) 31 (.give 30) [] []
def direct : Program := .block [.move 30 31]
def closeOps : List Instr := [.read 31,.free 31,.free 6,.free 7]
def round (spec : E.Mixed) (arm : Program) (tail : List Instr) : Program :=
  .seq (.block initial) (.seq (.mixed spec) (.seq (.branch arm direct) (.block tail)))
def program : Program := .loop (round mixed relay closeOps)
def compiled := (E.Program.check program).get (by rfl)

example : (E.Program.check (round mixed relay [.free 31,.free 6])).isNone = true := by rfl
example : (E.Program.check (round {mixed with root := 99} relay closeOps)).isNone = true := by rfl
example : (E.Program.check (round mixed (.call (.owned 30) 32 (.give 30) [] []) closeOps)).isNone = true := by rfl
example : (E.Program.check (round mixed (.call (.owned 30) 31
    (.enter [.write 7 0] (.give 30)) [7] []) closeOps)).isNone = true := by rfl

def handoff := path (cleanupOps ++ [])
def once := initial ++ (handoff ++ ([Instr.move 30 31] ++ closeOps))
theorem observed : Observe compiled (once ++ (once ++ [])) true :=
  .again (.next .done (.next (.mixed [false,true] StackReturnTests.returned)
    (.next (.left (.returned .done)) .done)))
    (.again (.next .done (.next (.mixed [false,true] StackReturnTests.returned)
      (.next (.right .done) .done))) .stop)

example : Observe compiled (initial ++ path [.move 18 30,.free 23]) false :=
  .inside (.next .done (.first (.mixed [false,true]
    (.next (.pass .done .done) (.next .done (.next .done (.next (.pass .done .done)
      (.next (.pass .done .done) (.pause (.cut ⟨[.free 5],rfl⟩))))))))))

example : ∃ k, Owner.run (once ++ (once ++ [])) = some (empty,k) ∧ NoFuture k ∧
    (∀ s, k.data s = none) ∧
    ∀ s g, ReturnBalance.created {} k s g = ReturnBalance.freed {} k s g :=
  E.Program.closed (p := program) (q := compiled) (by rfl) observed

def report := ((E.Program.check unitBody).isSome,(E.Program.check newOne).isSome,
  (E.Program.check (.branch newOne newOne)).isSome,(E.Program.check program).isSome)
def observe (ops : List Instr) := do
  let (env,k) ← Owner.run ops
  return (env 30,k.data 5,k.data 8,k.epoch 4,k.epoch 5,k.epoch 8,k.acc)

#guard report == (true,false,false,true)
#guard observe (initial ++ path [.move 18 30,.free 23]) == some (some 4,some 50,some 73,0,0,0,60)
#guard observe (once ++ (once ++ [])) == some (none,none,none,2,2,2,40)

end SHITalgebra.ETests

namespace SHITalgebra.DepTests
open Owner
open E.Dep (Arm BranchCall)

-- 擦掉 provider 后两臂的指令完全一样。结果 9 指向槽 30，局部 Arena 2 在返回时清理。
def arm (provider : Name) : Arm :=
  ⟨[.root 2 20 0 .allocator,.alloc 3 30 42 .value provider],3⟩
def setup : List Creation.Event := [.root 1 10 0 .allocator,.root 4 11 0 .allocator]
def good : BranchCall := ⟨setup,[1,4],arm 1,arm 4,9,[.read 9,.free 9,.free 1,.free 4]⟩
def escape := {good with no := arm 2}
def reverseEscape := {good with yes := arm 2}
def wrongOrder := {good with tail := [.free 4,.free 9,.free 1]}
def reuse := {good with tail := [.free 1,.create 1 10 99,.read 9,.free 9,.free 1,.free 4]}
def links : Bundle.Links := [(30,10),(30,11)]

example : good.program = escape.program := by rfl
example : good.infer = some links := by rfl
example : escape.infer = some [(30,10),(30,20)] := by rfl
#guard (E.Program.check escape.program).isSome
#guard good.check.isSome
#guard escape.check.isNone
#guard reverseEscape.check.isNone
#guard ({good with excl := [1]}).infer.isNone
#guard ({good with no := arm 99}).infer.isNone
#guard ({good with setup := [.root 1 10 0 .value,.root 4 11 0 .allocator]}).infer.isNone

-- 只保留左臂的边会误收。父槽提前清理再重建也必须在第一处释放时拒绝。
#guard (E.Dep.check [(30,10)] wrongOrder.program).isSome
#guard wrongOrder.check.isNone
#guard (E.Program.check reuse.program).isSome
#guard (E.Dep.check links reuse.program).isNone
#guard (E.Dep.check [(30,30)] good.program).isNone
#guard (E.Dep.check links (.loop (.branch good.program good.program))).isSome
#guard (E.Dep.check links (.loop (.branch good.program reuse.program))).isNone
#guard (E.Dep.check links (.loop (.branch reuse.program good.program))).isNone

-- 入口已有子槽，但契约中的父槽不存在。空指令块也必须拒绝。
def orphan := (Frame.start.advance [.create 3 30 42]).get (by rfl)
#guard (E.Dep.build links orphan (.block [])).isNone
#guard (E.Dep.check [(30,10),(10,11)] (.block
    [.create 4 11 0,.create 1 10 0,.create 3 30 0,.free 3,.free 1,.free 4])).isSome

-- 在自动清理之后、调用者释放之前暂停，观察实际指令和参考堆。
def init := setup.map Creation.Event.instr
def localOps := (arm 4).ops.map Creation.Event.instr
def transfer : List Instr := [.move 3 9,.free 2]
def path := init ++ (localOps ++ transfer)
def branch : Structured.Code := .seq (.block localOps .next) (.block transfer .caller)
def plan : E.Plan :=
  .seq (.block init) (.seq (.call (.branch branch branch)) (.block good.tail))

theorem paused : E.Observe plan path false :=
  .next .done (.first (.pause (.no (.pass .done (.cut ⟨[],rfl⟩)))))
example {q : E.Plan} (checked : good.check = some q) :
    ∃ d e k, good.Sources d ∧ Owner.run path = some (e,k) ∧ OwnOK e (project k) ∧
      NoFuture k ∧ Bundle.Valid d (project k) :=
  by
    obtain ⟨_,_,ok⟩ := BranchCall.checked checked
    have base := E.Program.check_iff.mpr (E.Dep.build_iff.mp (E.Dep.check_iff.mp ok)).1
    have eq : E.Program.check good.program = some plan := by rfl
    rw [eq] at base
    cases base
    exact BranchCall.prefix_sound checked paused (List.prefix_refl _)

-- 混合借用调用中 3 是提前返回臂的临时槽，4 是返回槽，8 是借入槽。
#guard (E.Dep.check [(3,8)] ETests.program).isSome
#guard (E.Dep.check [(3,99)] ETests.program).isNone
#guard (E.Dep.check [(4,5)] ETests.program).isNone
#guard (E.Dep.check [(3,8)] (ETests.round {ETests.mixed with body := StackReturnTests.breaks}
    ETests.relay ETests.closeOps)).isSome
#guard (E.Dep.check [(8,7)] ETests.program).isNone

-- 复用同一槽的两次创建分别依赖不同父槽。固定并集策略会保守拒绝。
def localOnly (s : Slot) : E.Program :=
  .block [.create 1 s 0,.create 3 30 0,.free 3,.free 1]
#guard (E.Dep.check [(30,10)] (localOnly 10)).isSome
#guard (E.Dep.check [(30,11)] (localOnly 11)).isSome
#guard (E.Dep.check links (.branch (localOnly 10) (localOnly 11))).isNone

def report := ((E.Program.check escape.program).isSome,good.check.isSome,escape.check.isSome,
  wrongOrder.check.isSome,(E.Dep.check links reuse.program).isSome)
def snapshot := do
  let (e,h) ← Owner.run path
  return (e 9,h.data 30,h.data 10,h.data 11,h.data 20,h.epoch 20)

#guard report == (true,true,false,false,false)
#guard snapshot == some (some 30,some 42,some 0,some 0,none,1)
#guard (good.infer,escape.infer) == (some [(30,10),(30,11)],some [(30,10),(30,20)])

end SHITalgebra.DepTests

namespace SHITalgebra.DepJoinTests
open Owner
open E.Dep (BranchCall Arm)
open DepTests (good escape reverseEscape wrongOrder reuse links localOnly)

def localPair (a b : E.Program) : E.Program :=
  .seq (.block []) (.seq (.branch a b) (.block []))
def locals := localPair (localOnly 10) (localOnly 11)
def splitCheck := E.Dep.Join.check [(30,10)] [(30,11)]

-- 两臂各自在内部结清，不需要同时持有两个 Arena。
#guard (E.Dep.check links locals).isNone
#guard (splitCheck locals).map Prod.snd == some []
#guard (splitCheck (localPair (localOnly 11) (localOnly 10))).isNone
def badCleanup : E.Program :=
  .block [.create 1 10 0,.create 3 30 0,.free 1,.free 3]
#guard (E.Program.check (localPair badCleanup (localOnly 11))).isSome
#guard (splitCheck (localPair badCleanup (localOnly 11))).isNone

-- 每臂临时资源共用槽 40，父槽分别为 20 和 21。结果 30 来自调用者的 10 或 11。
def localArm (parent : Slot) (viaName : Name) : Arm :=
  ⟨[.root 2 parent 0 .allocator,.alloc 5 40 1 .value 2,.read 5,
    .alloc 3 30 42 .value viaName],3⟩
def withLocals := {good with yes := localArm 20 1, no := localArm 21 4}
def outputs (b : BranchCall) := b.checkScoped.map Prod.snd

example : withLocals.inferEach = some ([(30,10),(40,20)],[(30,11),(40,21)]) := by rfl
example : E.Dep.Join.retain [(40,20),(40,21)] {} = [] := by rfl
#guard (E.Program.check withLocals.scopedProgram).isSome
#guard (E.Dep.check [(30,10),(40,20),(30,11),(40,21)] withLocals.scopedProgram).isNone
#guard outputs withLocals == some links
#guard outputs good == some links
#guard outputs escape == none
#guard outputs reverseEscape == none
#guard outputs wrongOrder == none
#guard outputs {withLocals with tail := [.free 1,.free 9,.free 4]} == none
#guard outputs {withLocals with tail := [.move 9 6,.read 6,.free 6,.free 1,.free 4]} == some links
#guard outputs {withLocals with excl := [1]} == none
#guard outputs {withLocals with no := localArm 21 2} == none

-- 把局部父槽移到更内层的新名字。生成的清理会先释放父槽，即使出口全空也拒绝。
def movedParent : Arm := ⟨withLocals.yes.ops ++ [.move 2 6],3⟩
def invalid := {withLocals with yes := movedParent}
#guard (E.Program.check invalid.scopedProgram).isSome
#guard outputs invalid == none

-- 该接口只恢复已经存在的实例，后段引入新槽留给后续扩展。
def newTail := {good with tail := good.tail ++ [Instr.create 8 80 0,Instr.free 8]}
#guard (E.Program.check newTail.scopedProgram).isSome
#guard (splitCheck newTail.scopedProgram).isNone
#guard outputs newTail == none

-- 右臂返回前先交接 3，再按顺序清理 5、2。检查实际计划中的指令次序。
def returned := [Instr.move 3 9,Instr.free 5,Instr.free 2]
def exitCode (p : Slot) (viaName : Name) : Structured.Code :=
  (localArm p viaName).ops.foldr (fun op rest =>
    .seq (.block [op.instr] .next) rest) (.block returned .caller)
def body : E.Dep.Join.Body :=
  ⟨.block DepTests.init,.call (exitCode 20 1),.call (exitCode 21 4),good.tail⟩

example : E.Program.check withLocals.scopedProgram = some body.plan := by rfl
def beforeTail := DepTests.init ++ ([Instr.create 2 21 0] ++ ([Instr.create 5 40 1] ++
  ([Instr.read 5] ++ ([Instr.create 3 30 42] ++ returned))))
example : E.Observe body.plan beforeTail false :=
  .next .done (.first (.right (.pause (.pass .done (.pass .done
    (.pass .done (.pass .done (.cut ⟨[],rfl⟩))))))))

def snapshot := do
  let (e,k) ← Owner.run beforeTail
  return (e 9,k.data 30,k.data 40,k.data 21,k.epoch 40,k.epoch 21,k.data 11)
#guard snapshot == some (some 30,some 42,none,none,1,1,some 0)

def report := ((splitCheck locals).map Prod.snd,outputs withLocals,outputs invalid,outputs escape)
#guard report == (some [],some [(30,10),(30,11)],none,none)

end SHITalgebra.DepJoinTests

namespace SHITalgebra.RenewTests
open Owner
open E.Dep.Renew (Input Cmd)
open DepJoinTests (withLocals beforeTail)
open E.Dep

def input (tail : List Cmd) : Input :=
  ⟨withLocals.setup,withLocals.excl,withLocals.yes,withLocals.no,9,tail⟩

-- 分支在 20 或 21 下建立并清理 40。返回的 30 仍然依赖 10 或 11。
def start : List Cmd := [.event (.root 6 12 0 .allocator),.event (.move 6 8),
  .event (.alloc 5 40 55 .value 8)]
def finish : List Cmd := [.free 9,.free 1,.free 4]
def once := input (start ++ [.free 5,.free 8] ++ finish)
def twice := input (start ++ [.free 5,.free 8,.event (.alloc 5 40 66 .value 4),
  .event (.read 5),.free 5] ++ finish)
def wrongOld := input (start ++ [.free 1,.free 9,.free 4,.free 5,.free 8])
def wrongOther := input (start ++ [.free 4,.free 9,.free 1,.free 5,.free 8])
def wrongNew := input (start ++ [.free 8,.free 5] ++ finish)
def wrongReuse := input (start ++ [.free 8,.event (.root 8 12 0 .allocator),
  .free 5,.free 8] ++ finish)
def passes (a : Input) := (Renew.check a).isSome

def observe (a : Input) (part : List Cmd) := do
  let q ← Renew.check a
  let m ← Renew.run q.start part
  return (m.links,m.allocators)

#guard passes once
#guard passes twice
#guard observe twice [] == some ([(30,10),(30,11)],[11,10])
#guard observe twice start == some ([(40,12),(30,10),(30,11)],[12,11,10])
#guard observe twice (start ++ [.free 5,.free 8,.event (.alloc 5 40 66 .value 4)]) ==
  some ([(40,11),(30,10),(30,11)],[11,10])
#guard observe twice twice.tail == some ([],[])
#guard (E.Program.check wrongOld.program).isSome && !passes wrongOld
#guard (E.Program.check wrongOther.program).isSome && !passes wrongOther
#guard (E.Program.check wrongNew.program).isSome && !passes wrongNew
#guard (E.Program.check wrongReuse.program).isSome && !passes wrongReuse
#guard !passes (input ([.event (.alloc 5 40 55 .value 9),.free 5] ++ finish))
#guard !passes (input ([.event (.alloc 5 40 55 .value 2),.free 5] ++ finish))

-- 直接复用原本跨分支的返回槽，先清理两个旧父槽再读取新实例。
def replace := input [.free 9,.event (.root 6 12 0 .allocator),.event (.alloc 9 30 77 .value 6),
  .free 1,.free 4,.event (.read 9),.free 9,.free 6]
#guard passes replace
#guard observe replace (replace.tail.take 3) == some ([(30,12)],[12,11,10])
#guard passes (input ([.free 9,.event (.root 9 30 88 .value),.free 1,.free 4,.free 9]))
#guard !passes (input ([.event (.root 7 30 0 .value),.free 7] ++ finish))
#guard !passes (input start)
#guard !passes (input ([.event (.root 6 12 0 .allocator),.free 6,.event (.root 6 12 0 .value),
  .event (.alloc 5 40 55 .value 6),.free 5,.free 6] ++ finish))

-- 只有一臂把返回槽声明为分配器。可以清理这个值，不能经它分配。
def result (kind : Creation.Kind) : E.Dep.Arm := ⟨[.root 3 30 42 kind],3⟩
def viaResult (a b : Creation.Kind) : Input :=
  {input ([.event (.alloc 7 40 33 .value 9),.free 7] ++ finish) with yes := result a,no := result b}
#guard passes (viaResult .allocator .allocator)
#guard !passes (viaResult .allocator .value)
#guard !passes (viaResult .value .allocator)
#guard passes {viaResult .value .allocator with tail := finish}

def snapshot (a : Input) := do
  let (_,k) ← Owner.run (beforeTail ++ a.tail.map Cmd.instr)
  return (k.acc,k.epoch 40,k.epoch 30,k.epoch 12,k.data 40)
#guard snapshot twice == some (66,3,1,1,none)
#guard snapshot replace == some (77,1,2,1,none)

-- 单步可归约的对照，从空表创建分配器再清理。
def emptyState : Renew.Cursor := ⟨Frame.start,[],[]⟩
def allocator := (Renew.step emptyState (.event (.root 6 12 0 .allocator))).get (by rfl)
def child := (Renew.step allocator (.event (.alloc 5 40 55 .value 6))).get (by rfl)
example : child.links = [(40,12)] := by rfl
example : (Renew.step child (.free 6)).isNone = true := by rfl
example : ((Renew.run child [.free 5,.free 6]).map (·.links)) = some [] := by rfl
example : (Renew.run child [.free 5,.free 6,.event (.root 5 40 99 .value)]).map
    (fun s => (s.links,s.allocators)) = some ([],[]) := by rfl

def report := (passes twice,passes replace,passes wrongOld,passes wrongOther,passes wrongNew,passes wrongReuse)
#guard report == (true,true,false,false,false,false)

end SHITalgebra.RenewTests

namespace SHITalgebra.FlowTests
open Owner
open E.Dep
open Flow (Code)
open Renew (Cmd)

-- 同槽同值同名。Move 往返保留身份，释放后立即重建则中断。
private def single : Env := put empty 9 (some 30)
private def occupied : Table := {live := fun s => s == 30}
example : Renew.LiveThrough single occupied 30 [.move 9 8,.move 8 9] :=
  ⟨_,rfl,rfl,_,rfl,rfl,trivial⟩
example : ¬ Renew.LiveThrough single occupied 30 [.free 9,.create 9 30 42] := by
  rintro ⟨next,h,live,_⟩
  cases h
  contradiction

-- 在参考堆上恢复旧的首尾世代结论，适用于顺序、分支和循环的任意观察。
example {s u : Renew.Cursor} {h k : Heap} {xs : List Instr} {c p : Slot}
    (initial : Renew.OK s) (wf : NoFuture h) (entry : project h = s.frame.table)
    (result : Flow.Result s u h k xs) (edge : (c,p) ∈ s.links)
    (same : k.epoch c = h.epoch c) : (c,p) ∈ u.links ∧ k.epoch p = h.epoch p := by
  have bridge := fun {z} (live : s.frame.table.live z = true) =>
    Renew.liveThrough_iff_epoch (Frame.advance_iff.mp result.advance) wf entry s.frame.owns live result.ran
  have live := initial.current edge
  obtain ⟨carry,parent⟩ := result.kept edge ((bridge live).mpr same)
  exact ⟨carry,(bridge (initial.valid edge live)).mp parent⟩

-- 第一次汇合交出 30，父槽为 10 或 11。中间段创建分配器 12 并改名。
def between : List Cmd := [.event (.root 6 12 0 .allocator),.event (.move 6 8)]
def source := RenewTests.input between
def first (viaName : Name) : Code := .block [.event (.alloc 9 30 42 .value viaName)]
def firstJoin : Code := .seq (.block (source.setup.map Cmd.event))
  (.seq (.branch (first 1) (first 4)) (.block between))

-- 第二次汇合复用第一次调用已经清理的槽 40，名字 5，父槽为 12 或 11。
def second (viaName n : Nat) : Code := .block [.event (.alloc 5 40 n .value viaName)]
def secondJoin : Code := .branch (second 8 55) (second 4 66)
def cleanup : List Cmd := [.event (.read 5),.free 5,.free 8,.free 9,.free 1,.free 4]
def finish (tail : List Cmd) : Code := .seq secondJoin (.block tail)
def good := finish cleanup
def whole : Code := .seq firstJoin good
def linked (p : Code) := (Flow.link source p).isSome

#guard (Renew.check source).isNone
#guard (Flow.check firstJoin).isNone
#guard (Flow.check whole).isSome
#guard linked good
#guard !linked secondJoin
#guard !linked (.seq secondJoin (.block [.free 5,.free 8,.free 9,.free 1]))

-- 两个入口都必须保留旧边与新边。先释放任何一个仍被依赖的父槽都失败。
def wrongA := finish [.free 1,.free 5,.free 8,.free 9,.free 4]
def wrongB := finish [.free 5,.free 4,.free 8,.free 9,.free 1]
def wrongC := finish [.free 8,.free 5,.free 9,.free 1,.free 4]
def wrongD := finish [.free 9,.free 4,.free 5,.free 8,.free 1]
def rejected (p : Code) :=
  (E.Program.check (.seq source.program p.program)).isSome && !linked p &&
    (Flow.check (.seq firstJoin p)).isNone
#guard [wrongA,wrongB,wrongC,wrongD].all rejected

def inspect (p : Code) := do
  let u ← Flow.build Flow.emptyState p
  return (u.links,u.allocators)
def both : Code := .seq firstJoin secondJoin
def unchanged : Code := .branch (.block []) (.block [])
#guard inspect firstJoin == some ([(30,10),(30,11)],[12,11,10])
#guard inspect both == some ([(40,12),(30,10),(30,11),(40,11)],[12,11,10])
#guard inspect (.seq both (.seq unchanged unchanged)) == inspect both
#guard inspect whole == some ([],[])

-- 一臂替换 30，另一臂继续使用原实例。两臂共用同一名字和槽位，保留三种来源。
def replace : Code := .block [.free 9,.event (.alloc 9 30 77 .value 8)]
def maybeReplace : Code := .branch replace (.block [])
def replaceBoth : Code := .branch replace replace
def releaseOld : Code := .block [.free 1,.free 4,.event (.read 9),.free 9,.free 8]
#guard inspect (.seq firstJoin maybeReplace) == some ([(30,12),(30,10),(30,11)],[12,11,10])
#guard rejected (.seq maybeReplace releaseOld)
#guard linked (.seq replaceBoth releaseOld)
#guard inspect (.seq firstJoin replaceBoth) == some ([(30,12)],[12,11,10])

-- 两个名字对应不同出口、共享同一槽但只有一臂具有分配器资格，分别验证两种拒绝。
def root (k : Creation.Kind) : Code := .block [.event (.root 2 20 0 k)]
def via (k : Creation.Kind) : Code :=
  .seq (.branch (root .allocator) (root k)) (.seq unchanged (.block
    [.event (.alloc 3 30 7 .value 2),.free 3,.free 2]))
#guard (Flow.check (via .allocator)).isSome
#guard (Flow.check (via .value)).isNone
#guard (Flow.build Flow.emptyState (.branch (root .value)
  (.block [.event (.root 3 20 0 .value)]))).isNone
#guard linked (.branch (.seq unchanged good) good)

-- 引用真实的首次返回路径，分别走第二个分支。运行期内容不同，静态出口相同。
def snapshot (n : Nat) := do
  let part := between.map Cmd.instr ++ [Instr.create 5 40 n] ++ cleanup.map Cmd.instr
  let (_,k) ← Owner.run (DepJoinTests.beforeTail ++ part)
  return (k.acc,k.epoch 30,k.epoch 40,k.epoch 12,k.data 40)
#guard snapshot 55 == some (55,1,2,1,none)
#guard snapshot 66 == some (66,1,2,1,none)

def secondTrace (n : Nat) := [Instr.create 5 40 n] ++ cleanup.map Cmd.instr
example : E.Observe good.plan (secondTrace 55) true := .next (.left .done) .done
example : E.Observe good.plan (secondTrace 66) true := .next (.right .done) .done
example : E.Observe good.plan ([Instr.create 5 40 66] ++ [Instr.read 5]) false :=
  .next (.right .done) (.cut ⟨[.free 5,.free 8,.free 9,.free 1,.free 4],rfl⟩)
example (s m u : Renew.Cursor) (one : Flow.build s firstJoin = some m)
    (two : Flow.build m good = some u) : Flow.build s whole = some u :=
  Flow.seq_iff.mpr ⟨m,one,two⟩

def firstPlan : E.Plan :=
  { DepJoinTests.body with tail := between.map Cmd.instr }.plan
def delivered := DepTests.init ++ (([Instr.create 2 21 0] ++ ([Instr.create 5 40 1] ++
  ([Instr.read 5] ++ ([Instr.create 3 30 42] ++ DepJoinTests.returned)))) ++ between.map Cmd.instr)

theorem returned : E.Observe firstPlan delivered true :=
  .next .done (.next (.right (.returned (.pass .done (.pass .done
    (.pass .done (.pass .done .done)))))) .done)

example {q : Renew.PlanAtJoin} (ok : Flow.link source good = some q) :
    ∃ k, Owner.run (delivered ++ secondTrace 66) = some (empty,k) ∧ NoFuture k ∧
      (∀ z, k.data z = none) ∧
      ∀ z gen, ReturnBalance.created {} k z gen = ReturnBalance.freed {} k z gen := by
  have actual := (Flow.linked ok).1
  have plan : E.Program.check (.seq source.program good.program) =
      some (.seq firstPlan good.plan) := by rfl
  rw [plan] at actual
  have eq := (E.Plan.seq.inj (Option.some.inj actual)).1
  apply Flow.link_closed ok
  rw [← eq]
  exact .next returned (.next (.right .done) .done)

def report := (linked good,linked wrongA,linked wrongB,linked wrongC,linked wrongD,
  linked (.seq replaceBoth releaseOld),linked (.seq maybeReplace releaseOld))
#guard report == (true,false,false,false,false,true,false)

end SHITalgebra.FlowTests

namespace SHITalgebra.LoopTests
open Owner
open E.Dep
open Flow (Code)
open Renew (Cmd)
open FlowTests (source firstJoin inspect linked rejected)

def replace (parent n : Nat) : Code :=
  .block [.free 9,.event (.alloc 9 30 n .value parent)]
def reversed : Code := .branch (replace 4 55) (replace 1 66)
def cleanup : List Cmd := [.event (.read 9),.free 9,.free 8,.free 1,.free 4]
def after (body : Code) : Code := .seq (.loop body) (.block cleanup)
def good := after reversed

-- 两臂重新创建 30，依赖次序反转。入口仍可用于零轮、下一轮和循环后的释放。
#guard inspect (.seq firstJoin reversed) == some ([(30,11),(30,10)],[12,11,10])
#guard inspect (.seq firstJoin (.loop reversed)) == inspect firstJoin
#guard (Flow.check (.seq firstJoin good)).isSome
#guard linked good
#guard linked (after (.seq (.loop reversed) (.block [.event (.write 9 77)])))
#guard Flow.sameSet [10,11,10] [11,10]

-- 均能通过仅比较所有者帧的 E。换父槽、扩大或缩小候选集，都不能复用原入口。
#guard rejected (after FlowTests.replace)
#guard rejected (after FlowTests.maybeReplace)
#guard rejected (after (replace 1 55))
#guard !linked (after (.block [.event (.move 8 2)]))
#guard !linked (after (.block [.free 1,.event (.root 1 10 0 .allocator)]))

-- 零轮可先释放 12。若跑过一次 replace，30 仍需要 12。
def early : Code := .block [.free 8,.event (.read 9),.free 9,.free 1,.free 4]
#guard linked early
#guard rejected (.seq FlowTests.replace early)
#guard rejected (.seq (.loop FlowTests.replace) early)

-- 同名同槽重建 8，单独考察分配器资格。再反向测试普通值变成分配器。
def rebuild (k : Creation.Kind) : Code := .block [.free 8,.event (.root 8 12 0 k)]
#guard rejected (after (rebuild .value))
#guard linked (after (rebuild .allocator))
#guard rejected (.seq (rebuild .value) (after (rebuild .allocator)))
#guard linked (.seq (rebuild .value) (after (rebuild .value)))
def reorder : Code := .block [.free 1,.event (.root 1 10 0 .allocator)]
def roots : Code := .block (source.setup.map Cmd.event)
#guard inspect (.seq roots reorder) == some ([],[10,11])
#guard inspect (.seq roots (.loop reorder)) == some ([],[11,10])

def iteration (n : Nat) := [Instr.free 9,Instr.create 9 30 n]
def twice := iteration 55 ++ iteration 66
def snapshot (ops : List Instr) := do
  let (_,k) ← Owner.run (FlowTests.delivered ++ (ops ++ cleanup.map Cmd.instr))
  return (k.acc,k.epoch 30,k.data 30)
#guard snapshot [] == some (42,1,none)
#guard snapshot twice == some (66,3,none)

example : E.Observe good.plan ([] ++ cleanup.map Cmd.instr) true := .next .stop .done
theorem rounds : E.Observe (Code.loop reversed).plan twice true :=
  .again (.left .done) (.again (.right .done) .stop)
example : E.Observe good.plan (twice ++ cleanup.map Cmd.instr) true := .next rounds .done
example : E.Observe (Code.loop reversed).plan [] false :=
  Flow.cut (p := .loop reversed) (xs := []) .stop List.nil_prefix
example : E.Observe (Code.loop reversed).plan (iteration 55 ++ [Instr.free 9]) false :=
  Flow.cut rounds ⟨[.create 9 30 66],rfl⟩
example (s u : Renew.Cursor) (ok : Renew.OK s) (pass : Flow.build s (.loop reversed) = some u) :
    u = s := ((Flow.loop_iff ok).mp pass).1

example {q : Renew.PlanAtJoin} (ok : Flow.link source good = some q) :
    ∃ k, Owner.run (FlowTests.delivered ++ (twice ++ cleanup.map Cmd.instr)) = some (empty,k) ∧
      NoFuture k ∧ (∀ z, k.data z = none) ∧
      ∀ z gen, ReturnBalance.created {} k z gen = ReturnBalance.freed {} k z gen := by
  have actual := (Flow.linked ok).1
  have plan : E.Program.check (.seq source.program good.program) =
      some (.seq FlowTests.firstPlan good.plan) := by rfl
  rw [plan] at actual
  have eq := (E.Plan.seq.inj (Option.some.inj actual)).1
  apply Flow.link_closed ok
  rw [← eq]
  exact .next FlowTests.returned (.next rounds .done)

def report := (linked good,linked (after FlowTests.replace),linked (after FlowTests.maybeReplace),
  linked (after (replace 1 55)),linked (after (rebuild .value)),linked (after (rebuild .allocator)))
#guard report == (true,false,false,false,false,true)

end SHITalgebra.LoopTests

namespace SHITalgebra.DepJumpTests
open Owner
open E.Dep
open Renew (Cmd)
open Flow

-- 每轮先建分配器，分支在它下面创建子槽。分支退出时清理子槽。
def sample (action : Jump.Flow) : Jumps.Loop where
  test := [.event (.read 9)]
  before := [.event (.root 5 40 0 .allocator)]
  arms b := [.event (.alloc 3 31 7 .value 5),.event (.write 9 (if b then 55 else 66))]
  dest b := if b then action else .breakLoop
  after := [.event (.read 5),.event (.write 9 99)]

def jump := sample .continueLoop
def normal := sample .fallthrough
def finish := Code.block LoopTests.cleanup
def check (p : Jumps.Loop) :=
  (Jumps.check FlowTests.firstJoin p finish).isSome
def entry := Flow.build Flow.emptyState FlowTests.firstJoin
def old (p : Jumps.Loop) := entry.bind fun s => s.frame.checkJumps p.erase
def path (p : Jumps.Loop) (bs : List Bool) := do
  let head ← old p
  Jump.trace p.erase head.env bs
def sampleRun (p : Jumps.Loop) (bs : List Bool) := do
  let ops ← path p bs
  let (_,k) ← Owner.run (FlowTests.delivered ++ ((p.erase.test ++ ops) ++
    LoopTests.cleanup.map Cmd.instr))
  return (k.acc,k.epoch 31,k.epoch 40,k.data 30)

#guard check jump
#guard check normal
#guard check (sample .breakLoop)
#guard check {jump with dest := fun _ => .continueLoop}
#guard check {jump with after := [.event (.read 999)]}
#guard !check {normal with after := [.event (.read 999)]}
#guard !check {normal with after := [.event (.read 3)]}
#guard sampleRun jump [] == some (42,0,1,none)
#guard sampleRun jump [true] == some (55,1,2,none)
#guard sampleRun normal [true] == some (99,1,2,none)
#guard sampleRun jump [true,false,true] == some (66,2,3,none)

def body (n : Nat) : List Instr := [.create 5 40 0,.create 3 31 7,.write 9 n,.free 3]
def back := body 55 ++ [.free 5,.read 9]
def stop := body 66 ++ [.free 5]
example : path jump [true,false,true] = some (back ++ stop) := by rfl
example : path normal [true] = some (body 55 ++ [.read 5,.write 9 99,.free 5,.read 9]) := by rfl
example : path jump [] = some [] := by rfl

-- 判断点创建 4。回边必须腾出它，break 要保留它交给公共后段。
def producing (a b : List Cmd) : Jumps.Loop where
  test := [.event (.root 4 11 42 .value)]
  before := []
  arms i := if i then a else b
  dest i := if i then .continueLoop else .breakLoop
  after := []
def produced (a b : List Cmd) :=
  (Jumps.check (.block []) (producing a b) (.block [.event (.read 4),.free 4])).isSome
#guard produced [.free 4] []
#guard !produced [] []
#guard !produced [.free 4] [.free 4]

-- 仅检查名字会接受这些程序。分配器资格、存活子槽与清理先后分别构成反例。
def noProvider := {jump with before := [.event (.root 5 40 0 .value)]}
def loseParent := {jump with arms := fun i => jump.arms i ++ [Cmd.free 5]}
def siblings := {jump with before := [], arms := fun i => jump.before ++ jump.arms i}
def refused (p : Jumps.Loop) := (old p).isSome && !check p
#guard refused noProvider
#guard refused loseParent
#guard refused siblings
example : path siblings [false] = some
    [.create 5 40 0,.create 3 31 7,.write 9 66,.free 5,.free 3] := by rfl
#guard check {siblings with arms := fun i => siblings.arms i ++ [Cmd.free 3]}

-- 在同一静态入口生成循环，再接到带返回值调用的实际计划。
def linked (p : Jumps.Loop) : Bool := (do
  let s ← entry
  let (_,c) ← Jumps.compile s p
  Flow.link FlowTests.source (.seq c finish)).isSome
#guard linked jump
#guard !linked siblings

example {whole : Code} (ok : Jumps.check FlowTests.firstJoin jump finish = some whole) :
    E.Program.check whole.program = some whole.plan := (Flow.checked (Jumps.checked ok).1).1

-- 同一分支中再给分配器改名。把名字表机械反转，也会先释放父槽。
def renamed := {siblings with arms := fun i => siblings.arms i ++ [Cmd.event (.move 5 7)]}
example : path renamed [false] = some
    [.create 5 40 0,.create 3 31 7,.write 9 66,.move 5 7,.free 3,.free 7] := by rfl
#guard check renamed
#guard !check {renamed with arms := fun i => renamed.arms i ++ [Cmd.free 7]}

def report := (check jump,check normal,check siblings,check noProvider,check loseParent,
  produced [.free 4] [],produced [] [],produced [.free 4] [.free 4])
#guard report == (true,true,false,false,false,true,false,false)

end SHITalgebra.DepJumpTests

namespace SHITalgebra.BirthTests
open Owner
open E.Dep
open Flow
open Renew (Cmd)

def parent : Cmd := .event (.root 5 40 0 .allocator)
def child : Cmd := .event (.alloc 3 31 7 .value 5)
def pair := [parent,child]
def enter (childFirst : Bool) : List Cmd :=
  let a := Cmd.event (.move 5 7)
  let b := Cmd.event (.move 3 6)
  if childFirst then [b,a] else [a,b]

def inner (body : List Cmd) := do
  let point ← Birth.advance Birth.start (.block pair)
  let mid ← Birth.advance point (.block body)
  let result ← Birth.scope point body (bindings (body.map Cmd.instr))
  return (mid.age,result.map Cmd.instr)

-- 父分配器既可以先移入也可以后移入，退出顺序完全相同。
example : inner (enter true) = some ([40,31],[.move 3 6,.move 5 7,.free 6,.free 7]) := by rfl
example : inner (enter false) = some ([40,31],[.move 5 7,.move 3 6,.free 6,.free 7]) := by rfl
#guard (inner [.event (.move 5 7)]).isNone
example : inner [.event (.move 3 6)] = some ([40,31],[.move 3 6,.free 6]) := by rfl

def clean (c : Code) := do
  let out ← Birth.advance Birth.start c
  let cmds ← Birth.close out (E.names c.program)
  return (out.age,cmds.map Cmd.instr)

def other : Cmd := .event (.root 8 12 1 .value)
def reused : Code := .block (pair ++ [other,.free 3,child])
example : clean reused = some ([40,12,31],[.free 3,.free 8,.free 5]) := by rfl
#guard (Birth.finish reused).isSome
#guard (Birth.finish (.block (pair ++ [Cmd.free 5]))).isNone
#guard (Birth.finish (.block (pair ++ [Cmd.event (.move 5 7)]))).isSome
#guard (Birth.finish FlowTests.firstJoin).isSome
-- 复用 30 会改变它和 12 之间的次序。零轮与一轮缺少共同的严格逆序。
def renewed := Code.seq FlowTests.firstJoin (.loop LoopTests.reversed)
#guard (Flow.build Flow.emptyState renewed).isSome
#guard (Birth.finish renewed).isNone
example : clean FlowTests.firstJoin = some
    ([10,11,30,12],[.free 8,.free 9,.free 4,.free 1]) := by rfl
example : clean (.seq FlowTests.firstJoin LoopTests.reversed) = some
    ([10,11,12,30],[.free 9,.free 8,.free 4,.free 1]) := by rfl
#guard (Birth.finish (.seq FlowTests.firstJoin (.loop (.block [.event (.write 9 55)])))).isSome

def both : Jumps.Loop where
  test := []
  before := pair
  arms b := enter b
  dest b := if b then .continueLoop else .breakLoop
  after := [.event (.read 999)]

def emptyCode := Code.block []
def whole := Birth.check emptyCode both emptyCode
#guard whole.isSome
#guard (Jumps.check emptyCode both emptyCode).isNone
def roundOps (b : Bool) := (Birth.edge both Birth.start b).map (List.map Cmd.instr)
example : roundOps true = some
    [.create 5 40 0,.create 3 31 7,.move 3 6,.move 5 7,.free 6,.free 7] := by rfl
example : roundOps false = some
    [.create 5 40 0,.create 3 31 7,.move 5 7,.move 3 6,.free 6,.free 7] := by rfl
def run (bs : List Bool) := do
  let l ← Birth.edge both Birth.start true
  let r ← Birth.edge both Birth.start false
  let (_,k) ← Owner.run (Birth.trace both (fun b => if b then l else r) bs)
  return (k.epoch 40,k.epoch 31,k.data 40,k.data 31)
#guard run [] == some (0,0,none,none)
#guard run [true,true,false,true] == some (3,3,none,none)

def accepted (p : Jumps.Loop) :=
  (Birth.check FlowTests.firstJoin p (.block [.event (.read 9)])).isSome
#guard accepted DepJumpTests.siblings
#guard accepted DepJumpTests.renamed
#guard accepted DepJumpTests.jump
#guard accepted DepJumpTests.normal
#guard !accepted DepJumpTests.noProvider
#guard !accepted DepJumpTests.loseParent
#guard !accepted {DepJumpTests.normal with after := [.event (.read 3)]}

-- 独立槽以相反次序创建。帧、依赖、资格一致，但没有唯一的实例逆序。
def left : Code := .block [parent,other]
def right : Code := .block [other,parent]
def swapped := Code.branch left right
#guard (Flow.build Flow.emptyState swapped).isSome
example : clean left = some ([40,12],[.free 8,.free 5]) := by rfl
example : clean right = some ([12,40],[.free 5,.free 8]) := by rfl
#guard (Birth.finish swapped).isNone
#guard (Birth.finish (.branch left left)).isSome
#guard (Flow.check (.seq swapped (.block [.free 8,.free 5]))).isSome
#guard (Flow.check (.seq swapped (.block [.free 5,.free 8]))).isSome

example {c : Code} (pass : whole = some c) :
    E.Program.check c.program = some c.plan := (Birth.checked pass).2

def report := (whole.isSome,accepted DepJumpTests.siblings,accepted DepJumpTests.renamed,
  accepted DepJumpTests.loseParent,(Birth.finish reused).isSome,(Birth.finish swapped).isSome)
#guard report == (true,true,true,false,true,false)

end SHITalgebra.BirthTests

namespace SHITalgebra.PartialTests
open Owner
open E.Dep
open Flow
open Renew (Cmd)
open BirthTests (swapped renewed both emptyCode)
open Partial (schedule)

#guard schedule [] [] == some []
#guard schedule [(1,2),(2,3)] [3,2,1] == some [1,2,3]
#guard schedule [(1,2),(1,2)] [2,1] == some [1,2]
#guard schedule [(1,1)] [1] == none
#guard schedule [(1,2),(2,1)] [1,2] == none
#guard schedule [(1,2),(2,3),(3,1)] [4,3,2,1] == none

def order (c : Code) := (Partial.prepare c).map fun point => point.age.reverse
def accepts (c : Code) := (Partial.finish c).isSome

-- 两个旧反例。循环体重建 30，仍需在 10 和 11 之前释放它。
#guard (Birth.finish swapped).isNone && accepts swapped
#guard (Birth.finish renewed).isNone && accepts renewed
#guard accepts BirthTests.reused
#guard accepts (.seq swapped (.loop (.block [.event (.write 5 7)])))
#guard (Partial.check swapped both emptyCode).isNone -- 本轮试图再次创建活名字 5
def fresh : Code := .branch (.block [.event (.root 10 71 0 .value),.event (.root 11 72 0 .value)])
  (.block [.event (.root 11 72 0 .value),.event (.root 10 71 0 .value)])
#guard (Partial.check fresh both emptyCode).isSome
#guard (Partial.check emptyCode both fresh).isSome
#guard (Partial.check FlowTests.firstJoin DepJumpTests.siblings emptyCode).isSome
#guard !(Partial.check FlowTests.firstJoin DepJumpTests.loseParent emptyCode).isSome
#guard !(Partial.check FlowTests.firstJoin DepJumpTests.noProvider emptyCode).isSome
#guard !(Partial.check FlowTests.firstJoin DepJumpTests.normal
  (.block [.event (.read 3)])).isSome
#guard !accepts (.seq FlowTests.firstJoin (.loop FlowTests.replace))
#guard !accepts (.seq FlowTests.firstJoin (.loop (LoopTests.rebuild .value)))

def root (n : Nat) : Cmd := .event (.root n n 0 .allocator)
def child (n p : Nat) : Cmd := .event (.alloc n n 0 .allocator p)

-- 左臂只要求 1 先于 2，右臂只要求 2 先于 3。两臂的创建逆序都不能直接复用。
def a : Code := .block [root 2,child 1 2,root 3]
def b : Code := .block [root 3,root 1,child 2 3]
def chain := Code.branch a b
#guard order a == some [3,1,2]
#guard order b == some [2,1,3]
#guard order chain == some [1,2,3]
#guard order (.branch b a) == some [1,2,3]
#guard accepts chain
#guard (Flow.check (.seq chain (.block [.free 3,.free 1,.free 2]))).isNone
#guard (Flow.check (.seq chain (.block [.free 2,.free 1,.free 3]))).isNone
#guard (Flow.check (.seq chain (.block [.free 1,.free 2,.free 3]))).isSome

-- 两臂单独都安全，依赖并集才成环。缺少共同次序时不能沿用任意一臂的名单。
def reverseEdge : Code := .block [root 1,child 2 1,root 3]
def conflict := Code.branch a reverseEdge
def longCycle := Code.branch chain (.block [root 1,child 3 1,root 2])
#guard accepts a && accepts reverseEdge
#guard (Flow.build Flow.emptyState conflict).isSome
#guard (Partial.prepare conflict).isNone && !accepts conflict
-- 在各臂内结清，汇合时就不再有冲突。局部块可直接用于顺序、分支和循环。
def separated := do
  let l ← Partial.finish a
  let r ← Partial.finish reverseEdge
  return Code.branch l r
#guard (separated.bind Flow.check).isSome
#guard (separated.bind fun c => Flow.check (.loop c)).isSome
#guard (separated.bind fun c => Flow.check (.seq c c)).isSome
example {l r : Code} (left : Partial.finish a = some l)
    (right : Partial.finish reverseEdge = some r) :
    Flow.check (.loop (.branch l r)) = some (Code.loop (.branch l r)).plan :=
  Partial.local_loop (Partial.local_branch left right).1
#guard (Flow.build Flow.emptyState longCycle).isSome && !accepts longCycle
#guard !accepts (.seq conflict (.block [.free 1]))

-- 在已证明的返回路径后重建 30。调用者按依赖清理，无需调用内部的创建次序。
def tail := Code.seq (.loop LoopTests.reversed) (.block [.event (.read 9)])
def linked := Partial.link FlowTests.source tail
#guard linked.isSome
#guard (Partial.link FlowTests.source FlowTests.wrongA).isNone
def snapshot (ops : List Instr) := do
  let (_,clean) ← linked
  let (_,k) ← Owner.run (FlowTests.delivered ++ ((ops ++ [Instr.read 9]) ++ clean.map Cmd.instr))
  return (k.acc,k.epoch 30,k.data 30,k.data 10,k.data 11,k.data 12)
#guard snapshot [] == some (42,1,none,none,none,none)
#guard snapshot LoopTests.twice == some (66,3,none,none,none,none)

example : Partial.Legal [(1,2),(2,3)] [1,2,3] := (Partial.scheduled
  (pool := [3,2,1]) (by rfl)).2
example : ¬ ∃ xs, [1,2].Perm xs ∧ Partial.Legal [(1,2),(2,1)] xs := by
  rw [← Partial.schedule_iff]; decide
example : E.Observe tail.plan (LoopTests.twice ++ [Instr.read 9]) true :=
  .next LoopTests.rounds .done
example : E.Observe tail.plan ([] ++ [Instr.read 9]) true := .next .stop .done
example {c : Code} (pass : Partial.finish chain = some c) :
    E.Program.check c.program = some c.plan := (Flow.checked (Partial.finished pass).1).1

example {q : Renew.PlanAtJoin} {clean : List Cmd}
    (ok : linked = some (q,clean)) :
    ∃ k, Owner.run (FlowTests.delivered ++ ((LoopTests.twice ++ [Instr.read 9]) ++
      clean.map Cmd.instr)) = some (empty,k) ∧ NoFuture k ∧ (∀ z, k.data z = none) ∧
      ∀ z gen, ReturnBalance.created {} k z gen = ReturnBalance.freed {} k z gen := by
  have actual := E.Program.check_iff.mp (Flow.linked (Partial.linked
    (source := FlowTests.source) (tail := tail) ok).1).1
  rw [E.build] at actual
  obtain ⟨⟨_,plan⟩,first,rest⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
  have align := (E.Plan.seq.inj (congrArg Prod.snd (Option.some.inj last))).1
  have head : (E.build Frame.start FlowTests.source.program).map Prod.snd =
      some FlowTests.firstPlan := by rfl
  rw [first] at head
  have eq : plan = FlowTests.firstPlan := Option.some.inj head
  apply Partial.link_closed (source := FlowTests.source) (tail := tail) ok
  rw [← align,eq]
  exact .next FlowTests.returned (.next (.next LoopTests.rounds .done) .done)

def report := (accepts swapped,accepts renewed,accepts chain,accepts conflict,accepts longCycle,
  linked.isSome)
#guard report == (true,true,true,false,false,true)

end SHITalgebra.PartialTests
