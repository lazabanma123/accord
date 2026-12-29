import Tests.Program
import Tests.Concurrency

namespace SHITalgebra.ParallelTests
open Owner
open E.Dep
open Flow (Code emptyState build)
open Flow.Parallel hiding check
open Renew (Cmd)
open Storage.Interleave (Shuffle)
open Storage.SplitCommute (Tagged)
open Split (Event)

def setup : List Cmd := [.event (.root 1 10 0 .allocator),
  .event (.alloc 2 20 42 .value 1),.event (.alloc 3 30 17 .value 1),
  .event (.move 2 7)]
def start : Code := .block setup
def tail : Code := .block [.event (.read 7)]
def rd (x : Name) : Event := ⟨x,.read⟩
def wr (x n : Nat) : Event := ⟨x,.write n⟩
def a := [rd 1,wr 7 81,rd 7]
def b := [rd 1,wr 3 62,rd 3]
def leftLast : List Tagged := [.inr (rd 1),.inl (rd 1),.inl (wr 7 81),
  .inr (wr 3 62),.inr (rd 3),.inl (rd 7)]
def rightLast := Storage.Interleave.serial a b
def valid (l r : List Event) := (Flow.Parallel.check start l r tail).isSome
def report := (valid a b,valid [rd 7] [rd 7],valid [wr 7 0] [rd 7],
  valid [rd 7] [wr 7 0],valid [wr 7 0] [wr 7 0],valid [rd 2] [],valid [] [rd 99])
#guard report == (true,true,false,false,false,false,false)
#guard valid [] []
#guard valid [] [wr 3 0,rd 3]
#guard (Flow.Parallel.check start a b (.block [.free 1])).isNone
#guard (Flow.Parallel.check FlowTests.firstJoin [wr 9 2] [rd 8] FlowTests.secondJoin).isSome
#guard (instantiate start a b leftLast tail).isSome
#guard (instantiate start a b rightLast tail).isSome
#guard (instantiate start a b leftLast.reverse tail).isNone
#guard (instantiate start a b leftLast.tail tail).isNone
#guard (instantiate start a b (leftLast ++ [.inl (rd 7)]) tail).isNone

def snapshot (t : List Tagged) := do
  let clean ← Flow.Parallel.check start a b tail
  let c ← instantiate start a b t tail
  let _ ← E.Program.check c.program
  let ops := setup ++ cmds t
  let (_,mid) ← Owner.run (ops.map Cmd.instr)
  let (_,last) ← Owner.run ((ops ++ [Cmd.event (.read 7)] ++ clean).map Cmd.instr)
  return (mid.data 20,mid.data 30,mid.acc,last.acc,last.data 10,last.data 20,last.data 30)

#guard snapshot leftLast == some (some 81,some 62,81,81,none,none,none)
#guard snapshot rightLast == some (some 81,some 62,62,81,none,none,none)

example : Shuffle a b leftLast := by decide
example : ¬ Shuffle a b leftLast.reverse := by decide
example : (Flow.Parallel.check start [rd 7] [wr 7 1] tail).isNone = true := by rfl
example {t : List Tagged} (order : Shuffle a b t) :
    ∃ c, instantiate start a b t tail = some c ∧ E.Program.check c.program = some c.plan := by
  have pass : (Flow.Parallel.check start a b tail).isSome = true := by rfl
  obtain ⟨clean,ok⟩ := Option.isSome_iff_exists.mp pass
  exact ⟨_,by simp [instantiate,ok,order],accepted ok order⟩

example {t : List Tagged} {clean : List Cmd} (order : Shuffle a b t)
    (ok : Flow.Parallel.check start a b tail = some clean) :
    ∃ k, Owner.run (setup.map Cmd.instr ++ ((cmds t).map Cmd.instr ++
      ([Instr.read 7] ++ clean.map Cmd.instr))) = some (empty,k) ∧
      NoFuture k ∧ (∀ z, k.data z = none) ∧
      ∀ z gen, ReturnBalance.created {} k z gen = ReturnBalance.freed {} k z gen :=
  Flow.Parallel.closed ok order (.next .done (.next .done (.next .done .done)))

end SHITalgebra.ParallelTests

namespace SHITalgebra.CapabilityTests
open E.Capability
open ParallelTests (start a b tail leftLast rightLast)
open E.Dep.Flow.Parallel (instantiate)

def io : Key := 1
def net : Key := 2
def work := Code.loop (.branch (.request io) (.request net))
def allowed (host : List Key) (c : Code) := (E.Capability.check host c).isSome
def leak := Code.resource (.block [.create 7 20 42])
def report := (allowed [io,net] work,allowed [io] work,allowed [net] work,
  within work [io,net],allowed [] (.request io),allowed [io,net] leak)

#guard report == (true,false,false,true,false,false)
#guard allowed [io] (.loop (.request io))
#guard allowed [] (.resource (.block []))
#guard !within work [io]
#guard within (.request io) [io,net] && !allowed [io] (.request net)
#guard !(allowed [io] (.seq leak (.request io)))
#guard !allowed [io] (.seq (.request io) (.request net))

def join (host : List Key) (t : List Storage.SplitCommute.Tagged) := do
  let p ← instantiate start a b t tail
  return allowed host (.seq (.resource p.program) work)

#guard join [io,net] leftLast == some true
#guard join [net,io] rightLast == some true
#guard join [io] leftLast == some false
#guard join [net] rightLast == some false
#guard join [io,net] leftLast.reverse == none

def plan := E.Plan.loop (.branch (.block []) (.block []))
example : E.Capability.check [io,net] work = some plan := by rfl
example : E.Capability.check [io] work = none := by rfl
example : E.Program.check work.resources = some plan := by rfl
example : Trace work plan [] [io,net,io] true :=
  .again (.left .issued) (.again (.right .issued) (.again (.left .issued) .stop))
example : Trace work plan [] [net] false := .again (.right .issued) (.inside (.left .pause))
example {ks : List Key} {done : Bool} (seen : Trace work plan [] ks done) :
    ∀ k ∈ ks, k ∈ [io,net] :=
  authorized (by rfl : E.Capability.check [io,net] work = some plan) seen

-- 请求前后仍须保留同一所有者，在请求处暂停允许资源尚存。
def bracket := Code.seq leak (.seq (.request io) (.resource (.block [.free 7])))
def staged := E.Plan.seq (.block [.create 7 20 42]) (.seq (.block []) (.block [.free 7]))
#guard allowed [io] bracket && !allowed [] bracket
example : E.Capability.check [io] bracket = some staged := by rfl
example : Trace bracket staged [.create 7 20 42] [] false :=
  .next (.resource .done) (.first .pause)
example : Trace bracket staged [.create 7 20 42,.free 7] [io] true :=
  .next (.resource .done) (.next .issued (.resource .done))

end SHITalgebra.CapabilityTests

namespace SHITalgebra.ChannelFlowTests
open E.Dep
open Flow.Channel (Input start box projectRun)
open ChannelScopeTests (single both)
open Renew (Cmd)

-- 通道仅持有消息，父任务保留分配器 9。消息分别占用槽 1 和 2。
def roots : List Cmd := [.event (.root 90 9 0 .allocator),.event (.alloc 10 1 84 .value 90)]
def one (xs : List Flow.Channel.Action) : Input 20 := ⟨roots,single,xs⟩
def two (xs : List Flow.Channel.Action) : Input 20 :=
  ⟨roots ++ [Cmd.event (.alloc 11 2 42 .value 90)],both,xs⟩

def delivered := one [.send 2 10,.finish 2 10,.receive 30,.drain]
def early := one [.send 2 10,.receive 30,.finish 2 10,.drain]
def dropped := one [.send 2 10,.cancel,.finish 2 10]
def disconnected := one [.cancel,.refused 2 10,.finish 2 10]
def full := two [.send 2 10,.refused 3 11,.finish 3 11,.finish 2 10,.receive 30,.drain]
def retry := two [.send 2 10,.refused 3 11,.receive 30,.send 3 11,.finish 2 10,
  .finish 3 11,.receive 31,.drain]
def cancelFull := two [.send 2 10,.receive 30,.send 3 11,.cancel,.leave 2,.leave 3]

def accepts (p : Input 20) := (Flow.Channel.check p).isSome
def report := (accepts delivered,accepts early,accepts dropped,accepts disconnected,
  accepts full,accepts retry,accepts cancelFull)
#guard report == (true,true,true,true,true,true,true)

def point (p : Input 20) := do
  let a ← start p
  let (b,ops) ← Flow.Channel.run a p.actions
  let z := box b
  return (z.env 10,z.env 11,z.env 20,z.env 30,z.heap.epoch 1,z.heap.epoch 2,ops.length)

#guard point (one [.send 2 10]) == some (none,none,some 1,none,0,0,1)
#guard point (one [.send 2 10,.receive 30]) == some (none,none,none,some 1,0,0,2)
#guard point (two [.send 2 10,.refused 3 11]) == some (none,some 2,some 1,none,0,0,1)
#guard point (one [.cancel,.refused 2 10]) == some (some 1,none,none,none,0,0,0)
#guard point dropped == some (none,none,some 1,none,0,0,1)
#guard point disconnected == some (none,none,none,none,1,0,1)
#guard point cancelFull == some (none,none,some 2,none,1,0,4)

def snapshot (p : Input 20) := do
  let (v,ops) ← projectRun p
  let whole ← Flow.Channel.check p
  let _ ← E.Program.check whole.program
  let .seq _ (.block clean) := whole | none
  let (_,h) ← Owner.run ((ops ++ clean).map Cmd.instr)
  return (v.destroyed,v.env 20,v.heap.epoch 1,v.heap.epoch 2,v.heap.epoch 9,
    h.epoch 1,h.epoch 2,h.epoch 9,h.data 9)

#guard snapshot delivered == some (true,none,1,0,0,1,0,1,none)
#guard snapshot early == snapshot delivered
#guard snapshot disconnected == snapshot delivered
#guard snapshot dropped == snapshot delivered
#guard snapshot cancelFull == some (true,none,1,1,0,1,1,1,none)
#guard snapshot full == snapshot cancelFull
#guard snapshot retry == snapshot cancelFull

-- 这些错误在 join 前就必须被拒绝，不能等到父任务清空剩余名字来掩盖。
#guard (point (one [.send 2 10,.send 2 10])).isNone
#guard (point (one [.send 2 10,.refused 2 10])).isNone
#guard (point (one [.send 2 10,.receive 30,.receive 31])).isNone
#guard (point (one [.send 2 10,.receive 10,.finish 2 10])).isNone
#guard (point (one [.send 2 10,.receive 10,.send 2 10])).isNone
#guard (point (one [.send 2 10,.receive 90])).isNone
#guard (point (one [.finish 2 10,.finish 2 10])).isNone
#guard (point (one [.send 2 10,.leave 2,.drain])).isNone
#guard (point (one [.refused 2 10])).isNone
#guard (point (two [.send 2 10,.refused 2 11])).isNone
#guard (point (two [.send 2 10,.send 3 11])).isNone
#guard (point (one [.cancel,.cancel])).isNone
#guard !accepts (one [.cancel])
#guard !accepts (one [.leave 2])
#guard !accepts (one [.send 2 10,.leave 2])
#guard accepts (one [.send 2 10,.receive 10,.leave 2,.drain])

def collision : Input 20 := ⟨[.event (.root 20 4 0 .value)],single,[]⟩
#guard (start collision).isNone

-- 同一条任务轨迹，单槽交接都成功。把分配器当消息提前释放时尚有存活子槽。
def wrong : Input 20 := ⟨[.event (.root 10 1 0 .allocator),.event (.alloc 90 9 84 .value 10)],
  single,delivered.actions⟩
#guard (projectRun wrong).isSome
#guard !accepts wrong

-- 单独归还 Sender 没有释放本地消息，不能靠父作用域兜底。
def forgot := one [.cancel,.refused 2 10,.leave 2]
def gates (p : Input 20) := do
  let (v,ops) ← projectRun p
  return ((Flow.Channel.delegated p.route).all (fun x => (v.env x).isNone),
    (Flow.Partial.finish (.block ops)).isSome,accepts p)

#guard gates delivered == some (true,true,true)
#guard gates wrong == some (true,false,false)
#guard gates forgot == some (false,true,false)
#guard !accepts (two [.send 2 10,.refused 3 11,.leave 3,.leave 2,.receive 30,.drain])

def loopCheck := do
  let l ← Flow.Channel.check retry
  let r ← Flow.Channel.check dropped
  let c := Flow.Code.loop (.branch l r)
  let _ ← Flow.check c
  let _ ← E.Program.check c.program
  return true
#guard loopCheck == some true

def grant (host : List E.Capability.Key) := do
  let c ← Flow.Channel.check delivered
  return (E.Capability.check host (.seq (.resource c.program) (.request 2))).isSome
#guard grant [1] == some false
#guard grant [2] == some true

example : Flow.Channel.check wrong = none := by rfl
example : Flow.Channel.check forgot = none := by rfl
example : (Flow.Channel.check retry).isSome = true := by rfl
example : (Flow.Channel.check cancelFull).isSome = true := by rfl

example {a b : Flow.Code} (l : Flow.Channel.check retry = some a)
    (r : Flow.Channel.check dropped = some b) {xs : List Owner.Instr}
    (seen : E.Observe (.loop (.branch a.plan b.plan)) xs true) :
    ∃ h, Owner.run xs = some (Owner.empty,h) ∧ NoFuture h ∧ (∀ z, h.data z = none) ∧
      ∀ z g, Owner.ReturnBalance.created {} h z g = Owner.ReturnBalance.freed {} h z g :=
  Flow.closed (Flow.Channel.rounds l r) seen

end SHITalgebra.ChannelFlowTests

namespace SHITalgebra.ScheduleTests
open E.Dep
open Flow.Channel (box)
open Flow.Channel.Schedule
open ChannelFlowTests (two wrong)
open ChannelScopeTests (both)

def setup := (two []).setup
def names : List Owner.Name := [10,11,30,31]
def shared := certify 20 setup both names

-- 一次固定入口，两个生产者依次尝试发送。第二次尝试保留原主。
def race (i x j y : Nat) := do
  let (a,_,_) ← shared
  let (first,b) ← attempt a i x
  let (second,c) ← attempt b j y
  return (first,second,(box c).env 20,(box c).env y,(box c).env x)
#guard race 2 10 3 11 == some (.sent,.full,some 1,some 2,none)
#guard race 3 11 2 10 == some (.sent,.full,some 2,some 1,none)
#guard (race 2 11 3 10).isNone
#guard (race 2 10 2 10).isNone

def cancelled := do
  let (a,_,_) ← shared
  let b ← Flow.Channel.step a .cancel
  let (status,c) ← attempt b 2 10
  return (status,(box c).env 10,(box c).env 20)
#guard cancelled == some (.disconnected,some 1,none)

-- 有活子槽的分配器不能放进这份可移动名字集合。
#guard shared.isSome
#guard (certify 20 setup both (90 :: names)).isNone
#guard (certify 20 wrong.setup wrong.route [10,30]).isNone
#guard (certify 20 [] ChannelScopeTests.base []).isSome
#guard (certify 20 [Renew.Cmd.event (.root 10 1 84 .allocator)] ChannelScopeTests.single [10]).isSome

def reverseRace : List Flow.Channel.Action := [.send 3 11,.refused 2 10,.receive 31,
  .send 2 10,.leave 3,.leave 2,.receive 30,.drain]
def pending : List Flow.Channel.Action := [.send 2 10,.refused 3 11,.refused 3 11]
def forgot : List Flow.Channel.Action := [.cancel,.refused 2 10,.leave 2,.finish 3 11]

def outcome (trace : List Flow.Channel.Action) := do
  let (a,_,clean) ← shared
  let (b,ops,v) ← instantiate names a trace
  let whole := program setup b ops clean
  let _ ← Flow.check whole
  let _ ← E.Program.check whole.program
  let (_,h) ← Owner.evalWith Heap.step v.env v.heap (clean.map Renew.Cmd.instr)
  return (clean.map Renew.Cmd.instr,v.heap.epoch 9,h.epoch 1,h.epoch 2,h.epoch 9)

def settled (trace : List Flow.Channel.Action) :=
  match outcome trace with
  | some ([.free 90],0,1,1,1) => true
  | _ => false

def report := (settled ChannelFlowTests.retry.actions,settled reverseRace,
  settled ChannelFlowTests.cancelFull.actions,settled ChannelFlowTests.full.actions,
  settled pending,settled forgot)
#guard report == (true,true,true,true,false,false)
#guard (ChannelFlowTests.point (two pending)).isSome
#guard (Flow.Channel.projectRun (two forgot)).isSome
#guard (outcome forgot).isNone
#guard !settled [.send 2 10,.receive 30,.receive 31,.leave 2,.leave 3,.drain]

example : (prepare 20 setup both names).isSome = true := by rfl
example : (prepare 20 setup both (90 :: names)).isNone = true := by rfl
example : ¬ Covered (20 :: names) (.receive 32) := by simp [Covered,names]
example : ∀ op ∈ pending, Covered (20 :: names) op := by simp [pending,Covered,names]

-- 另一接收名在单轨迹入口合法，但没有包含在本次证书的范围内。
def unseen : List Flow.Channel.Action := [.send 2 10,.receive 32,.leave 2,.finish 3 11,.drain]
#guard ChannelFlowTests.accepts (two unseen)
#guard (outcome unseen).isNone

-- 两次满槽失败不要求循环退出，尚未 join 的轨迹仍满足资源不变量。
example {a b : ChannelScope.Running 20} {s : Renew.Cursor} {clean ops : List Renew.Cmd}
    (cert : shared = some (a,s,clean)) (ran : Flow.Channel.run a pending = some (b,ops)) :
    ∃ m, Renew.run Flow.emptyState (setup ++ ops) = some m ∧ Inv b m (20 :: names) := by
  obtain ⟨m,typed,valid,_⟩ := prefix_safe (certified cert).1
    (by simp [pending,Covered,names]) ran
  exact ⟨m,typed,valid⟩

end SHITalgebra.ScheduleTests

namespace SHITalgebra.ViewsTests
open Owner
open E.Dep
open Flow.Views (Input Window Layout)
open Renew (Cmd)
open Storage (Memory)

-- 7 已接管 2 的槽。两个相邻根共用同一底层存储实例。
def memory : Memory := fun a => if 100 ≤ a ∧ a < 108 then some 8 else none
def layout (other := 104) : Layout :=
  ⟨fun z => if z = 20 then ⟨100,4,8⟩ else if z = 30 then ⟨other,4,8⟩ else ⟨0,0,0⟩,memory⟩
def extra : Memory := fun a => if a = 200 then some 9 else memory a
def first : Window where
  root := 7
  parts := [(some 51,2),(some 52,2)]
  body := .share 51 53 0 2 (.share 51 54 1 2 (.seq (.access 52 0 (.write 22))
    (.seq (.access 53 1 .read) (.access 54 0 .read))))
  updates := [extra]
def second : Window := {first with
  updates := []
  body := .split 51 [(none,1),(some 53,1)] (.seq (.access 53 0 (.write 11)) (.access 52 0 .read))}
def demo : Input := ⟨ParallelTests.start,layout 104,[first,second],
  .block [.event (.move 7 4),.event (.read 4)]⟩

def report := do
  let plan ← Flow.Views.check demo
  let bytes := plan.play {}
  let .seq (.seq (.block front) (.block tail)) (.block clean) := plan.owner | none
  let (_,h) ← Owner.run ((front ++ tail ++ clean).map Cmd.instr)
  return (plan.bytes.map List.length,bytes.data 101,bytes.data 102,bytes.acc,
    plan.last.memory 200,h.acc,h.epoch 10,h.epoch 20,h.epoch 30)
#guard report == some ([3,2],11,22,22,some 9,42,1,1,1)

def accepts (p : Input) := (Flow.Views.check p).isSome
def single (w : Window) := accepts {demo with windows := [w]}
def allowed (body : SharedView.Code) := single {first with body}
def gap : Memory := fun a => if a = 100 then none else memory a
def replaced : Memory := fun a => if a = 100 then some 12 else memory a

#guard accepts {demo with windows := []}
#guard single {first with root := 3}
#guard !single {first with root := 2}
#guard !single {first with parts := [(some 3,4)], body := .skip}
#guard !single {first with parts := [(some 51,0),(none,4)], body := .access 51 0 .read}
#guard !allowed (.access 7 1 .read)
#guard !allowed (.access 51 2 .read)
#guard !allowed (.share 51 53 0 2 (.access 51 0 (.write 0)))
#guard !allowed (.share 51 53 0 2 (.access 53 0 (.write 0)))
#guard !allowed (.share 51 3 0 2 .skip)
#guard !accepts {demo with layout := layout 103}
#guard !accepts {demo with layout := {demo.layout with memory := gap}}
#guard !single {first with updates := [gap,memory], body := .skip}
#guard !single {first with updates := [replaced,memory]}
#guard !accepts {demo with after := .block [.event (.read 51)]}
#guard !accepts {demo with after := .block [.free 1]}
example : allowed (.access 51 1 .read) = true := by rfl
example : allowed (.access 51 2 .read) = false := by rfl
example : (Flow.Views.enter {demo with layout := layout 103}).isNone = true := by rfl

end SHITalgebra.ViewsTests

namespace SHITalgebra.BlockTests
open Owner

-- 只创建对象是安全前缀。若此处就是根出口，则缺少清理。
private def live : List Instr := [.create 1 8 7]
example : SafeRun live := safeRun_iff.mpr rfl
example : ¬ ClosedRun live := by
  rw [← E.Program.block_iff]
  intro h
  have miss : E.Program.check (.block live) = none := rfl
  rw [miss] at h
  contradiction

-- 交接一次并释放。两条路径都闭合，删掉读仍会改变计划。
private def handoff : List Instr := live ++ [.move 1 2,.read 2,.free 2]
private def skipped : List Instr := live ++ [.move 1 2,.free 2]
example : ClosedRun handoff := E.Program.block_iff.mp rfl
example : ClosedRun skipped := E.Program.block_iff.mp rfl
example : ¬ ∃ tree, E.check [] (.part (.core (.block skipped))) =
    some (tree,.block handoff) := by
  rw [E.core_iff]
  intro h
  have shorter : E.Program.check (.block skipped) = some (.block skipped) := rfl
  rw [shorter] at h
  cases h

-- 复用同一槽不能复活移交前的名字。只改读取的名字就失败。
private def reuse (reader : Name) : List Instr :=
  handoff ++ [.create 3 8 7,.read reader,.free 3]
example : ∃ h, Owner.run (reuse 3) = some (empty,h) := by
  apply (E.block_iff (host := [])).mp
  exact ⟨_,rfl⟩
example : ¬ SafeRun (reuse 1) := by
  rw [safeRun_iff]
  exact Bool.false_ne_true

-- core 本身无请求。包在需要授权的组合内仍要检查宿主。
private def gated : E.Input := .seq (.request 7) (.part (.core (.block handoff)))
#guard (E.check [] gated).isNone
#guard (E.check [7] gated).isSome

end SHITalgebra.BlockTests

namespace SHITalgebra.AssemblyTests
open E
open ParallelTests (start a b leftLast tail)
open ChannelFlowTests (two delivered)
open ScheduleTests (reverseRace names pending)

def parallel : Input := .part (.parallel start a b leftLast tail)
def channel : Input := .part (.channel delivered)
def scheduled : Input := .part (.scheduled (two reverseRace) names)
def views : Input := .part (.views ViewsTests.demo)
def combo : Input := .loop (.seq (.request 5) (.branch (.seq views parallel)
  (.seq (.request 6) (.seq channel scheduled))))
def accepts (p : Input) := (E.check [5,6] p).isSome
def report := (accepts combo,(E.check [5] combo).isSome,
  accepts (.branch views (.part (.scheduled (two pending) names))),
  accepts (.part (.parallel start a b [] tail)))
#guard report == (true,false,false,false)
#guard accepts (.seq (.part (.flow start)) (.part (.core (.block []))))
#guard !accepts (.loop (.branch channel (.part (.views {ViewsTests.demo with
    layout := ViewsTests.layout 103}))))
#guard !accepts (.part (.scheduled (two reverseRace) [10,11,30]))
#guard !accepts (.part (.core (.block [.create 1 1 0])))
#guard !accepts (.part (.channel (two pending)))
-- 直接从统一入口的计划取两轮，先走左臂，再走右臂。区间、并行复用 10/20/30。
def straight : E.Plan → Option (List Owner.Instr)
  | .block xs => some xs
  | .seq a b => return (← straight a) ++ (← straight b)
  | _ => none

def replay := do
  let (c,.loop (.seq (.block []) (.branch l r))) ← E.check [5,6] combo | none
  let .loop (.seq _ (.branch (.seq (.part cert) _) _)) := c | none
  let .views plan := cert.body | none
  let (_,h) ← Owner.run ((← straight l) ++ (← straight r))
  return ((plan.play {}).acc,h.epoch 10,h.epoch 20,h.epoch 30,h.epoch 1,h.epoch 2,h.epoch 9)
#guard replay == some (22,2,2,2,2,1,2)
example : (E.check [] (.request 5)).isNone = true := by rfl
example : accepts (.part (.flow (.block []))) = true := by rfl

end SHITalgebra.AssemblyTests
