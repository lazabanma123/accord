import Tests.Views

namespace SHITalgebra.Storage.SplitCommuteTests
open Owner
open SplitCommute (Observed Tagged)
open ProtectionTests (pairWithRefs third)
open SplitPinsTests (halves)

-- 两侧初值不同，已有读取历史也不同。记录按侧归属，不能随调度顺序改名。
def initial : Observed := ⟨fun a => a + 100,[5],[6]⟩
def report (ops : List Tagged) :=
  let o := SplitCommute.run initial ops
  (o.data 17,o.data 18,o.left,o.right)

def orders (p q : Split.Event) :=
  (report [.inl p,.inr q],report [.inr q,.inl p])

-- 用已有检查器生成分界线两侧的实际事件，分配计划同时申请兄弟块。
def pair (l r : Split.Action) := do
  let (a,_) ← pairWithRefs
  let code := SharedView.Code.seq (.access 51 1 l) (.access 52 0 r)
  let ([p,q],_) ← SplitPins.check ViewPinsTests.base a.store 42 halves code (third a)
    | none
  return orders p q

example : pair .read .read = some
    ((117,118,[5,117],[6,118]),(117,118,[5,117],[6,118])) := by rfl
example : pair .read (.write 22) = some
    ((117,22,[5,117],[6]),(117,22,[5,117],[6])) := by rfl
example : pair (.write 11) .read = some
    ((11,118,[5],[6,118]),(11,118,[5],[6,118])) := by rfl
example : pair (.write 11) (.write 22) = some
    ((11,22,[5],[6]),(11,22,[5],[6])) := by rfl

-- 共用 acc 时最后一个读者覆盖前一个读者，不能拿它表示两边各自的结果。
def lastRead (a b : Nat) :=
  (Split.apply (Split.apply {data := initial.data} ⟨a,.read⟩) ⟨b,.read⟩).acc
example : (lastRead 17 18,lastRead 18 17) = (118,117) := by rfl

-- 直接给事件语义输入同址操作，不假设这些冲突能通过分段检查。
def conflict := orders ⟨17,.read⟩ ⟨17,.write 9⟩
example : conflict = ((9,118,[5,117],[6]),(9,118,[5,9],[6])) := by rfl
example : orders ⟨17,.write 9⟩ ⟨17,.write 10⟩ =
    ((10,118,[5],[6]),(9,118,[5],[6])) := by rfl
example : orders ⟨17,.read⟩ ⟨17,.read⟩ =
    ((117,118,[5,117],[6,117]),(117,118,[5,117],[6,117])) := by rfl

-- 前缀刚改过左段，后缀读取右段。只交换中间两条指令。
def contextual (middle : List Tagged) :=
  report ([.inl ⟨17,.write 73⟩] ++ middle ++ [.inr ⟨18,.read⟩])
example : contextual [.inl ⟨17,.read⟩,.inr ⟨18,.write 84⟩] =
    (73,84,[5,73],[6,84]) := by rfl
example : contextual [.inr ⟨18,.write 84⟩,.inl ⟨17,.read⟩] =
    (73,84,[5,73],[6,84]) := by rfl

end SHITalgebra.Storage.SplitCommuteTests

namespace SHITalgebra.Storage.InterleaveTests
open Owner
open SplitCommute (Tagged)
open SplitCommuteTests (initial report)
open Interleave (Shuffle serial separate)
open ProtectionTests (pairWithRefs third)
open SplitPinsTests (halves)

-- 只在测试中枚举短轨迹。每步只从某一侧取头，保留两边各自的顺序。
def schedules : List Split.Event → List Split.Event → List (List Tagged)
  | [], b => [serial [] b]
  | p :: a, [] => [serial (p :: a) []]
  | p :: a, q :: b =>
    (schedules a (q :: b)).map (.inl p :: ·) ++
    (schedules (p :: a) b).map (.inr q :: ·)
termination_by a b => a.length + b.length

def arm (x i v : Nat) := SharedView.Code.seq (.access x i .read)
  (.seq (.access x i (.write v)) (.access x i .read))

-- 先从同一次拆分的两个段取得各自的事件，再交错。每段都在原地址上先读后写再读。
def allOrders := do
  let (a,_) ← pairWithRefs
  let (l,_) ← SplitPins.check ViewPinsTests.base a.store 42 halves (arm 51 1 11) (third a)
  let (r,_) ← SplitPins.check ViewPinsTests.base a.store 42 halves (arm 52 0 22) (third a)
  guard (separate (a.store.block 2).base halves 51 52 l r)
  let ts := schedules l r
  let result := report (serial l r)
  return (ts.length,ts.eraseDups.length,ts.all (fun t => decide (Shuffle l r t)),
    ts.all (fun t => report t == result),result)

#guard allOrders == some (20,20,true,true,(11,22,[5,117,11],[6,118,22]))

def p : Split.Event := ⟨17,.read⟩
def q : Split.Event := ⟨18,.write 22⟩
def w : Split.Event := ⟨17,.write 11⟩
def trace : List Tagged := [.inr q,.inl p,.inl w,.inl p]
example : Shuffle [p,w,p] [q] trace := by decide
example : report trace = (11,22,[5,117,11],[6]) := by rfl
example : Shuffle [p,p] [] [.inl p,.inl p] := by decide
example : Shuffle [] [q] [.inr q] := by decide
example : Shuffle [] [] [] := by decide
example : ¬ Shuffle [p,p] [] [.inl p] := by decide
example : ¬ Shuffle [p] [] [.inl p,.inl p] := by decide
example : ¬ Shuffle [p,w,p] [q] [.inl w,.inr q,.inl p,.inl p] := by decide
example : ¬ Shuffle [p] [q] [.inr p,.inl q] := by decide
example : separate 16 halves 51 52 [p,w] [q] = true := by rfl
example : separate 16 halves 51 52 [p,q] [w] = false := by rfl
example : separate 16 halves 51 51 [p] [w] = false := by rfl
example : separate 16 halves 51 52 [p] [⟨20,.read⟩] = false := by rfl

-- 只规定段内顺序，跨段同址读写仍会改变观察结果。
def early : List Tagged := [.inl p,.inr w]
def late : List Tagged := [.inr w,.inl p]
example : Shuffle [p] [w] early ∧ Shuffle [p] [w] late := by decide
example : report early ≠ report late := by decide
example : ¬ Interleave.Cross [p] [w] := by
  intro h
  have clash := h p (by simp) w (by simp)
  simp [SplitCommute.Independent,p,w] at clash

-- 同址双读单独适用一般交换定理，无需假设能拆成两个独占段。
example (o : SplitCommute.Observed) :
    SplitCommute.run o [.inr p,.inl p] = SplitCommute.run o (serial [p] [p]) := by
  apply Interleave.serialize _ (by decide)
  simp [Interleave.Cross,SplitCommute.Independent,p]

end SHITalgebra.Storage.InterleaveTests

namespace SHITalgebra.Storage.ReactiveTests

open Reactive

def initial : SplitCommute.Observed := {data := fun i => if i = 1 then 5 else 7}
def inc : Program := .act ⟨1,.read⟩ fun x => .act ⟨1,.write (x+1)⟩ fun _ => .done
def twice : Program := .act ⟨2,.read⟩ fun y => .act ⟨2,.write (2*y)⟩ fun _ => .done
def gated (a : Program) : Program := .act ⟨0,.read⟩ fun v => if v = 0 then .done else a
def rights (cell : Nat) : Rights :=
  fun i => if i = 0 then some .shared else if i = cell then some .excl else none

example : compatible (rights 1) (rights 2) := by
  intro i
  simp only [rights]
  grind
example : within (rights 1) inc := by simp [within,allowed,inc,rights]
example : within (rights 2) twice := by simp [within,allowed,twice,rights]
example (a : Program) (h : within (rights 1) a) : within (rights 1) (gated a) := by
  rw [gated,within]
  refine ⟨by rfl,?_⟩
  intro v
  split <;> simp [within,h]
example : ¬ compatible (rights 1) (rights 1) := by
  intro h
  simpa [rights] using h 1

def report (a b : Program) (ts : List Turn) (o := initial) := do
  let t ← play o.data a b ts
  let last := SplitCommute.run o t
  return (last.data 1,last.data 2,last.left,last.right)

def mixed : List Turn := [.left,.right,.right,.left]
example : report inc twice mixed = some (6,14,[5],[7]) := by rfl
example : report inc twice [.left,.left,.right,.right] = some (6,14,[5],[7]) := by rfl
example : report inc twice [.left,.right] = none := by rfl
example : report inc twice [.left,.left,.left,.right] = none := by rfl
example : report (gated inc) (gated twice) [.left,.right] {} = some (0,0,[0],[0]) := by rfl
#guard report (gated inc) (gated twice) (.right :: .left :: mixed) == some (6,14,[7,5],[7,7])

-- 当前读值为 5 时跳过写入。权限必须覆盖其他读值才能允许所有输入。
def branch : Program := .act ⟨1,.read⟩ fun v =>
  if v = 5 then .done else .act ⟨2,.write v⟩ fun _ => .done
def change : Program := .act ⟨1,.write 9⟩ fun _ => .done
example : ¬ within (rights 1) branch := by
  intro h
  rw [branch,within] at h
  have bad := h.2 9
  simp [within,allowed,rights] at bad
example : report branch change [.left,.right] = some (9,7,[5],[]) := by rfl
example : report branch change [.right,.left,.left] = some (9,9,[9],[]) := by rfl

end SHITalgebra.Storage.ReactiveTests

namespace SHITalgebra.Owner.TransferExitTests

open TransferExit

def env := put Owner.empty 10 (some 1)
def heap : Heap := {data := put (fun _ => none) 1 (some 84)}

def observe (route : List Name) := do
  let (e,y) ← relay {} env 10 route
  let ops ← finish {} e y
  let (after,k) ← evalWith Heap.step e heap ops
  let again ← finish {} after y
  return (y,e 10,e 11,e 12,ops.length,k.data 1,k.epoch 1,again.length)

example : observe [11,12] = some (12,none,none,some 1,1,none,1,0) := by rfl
example : observe [11,10] = some (10,some 1,none,none,1,none,1,0) := by rfl
example : observe [] = some (10,some 1,none,none,1,none,1,0) := by rfl
example : (send {} (put env 11 (some 2)) 10 11).isNone = true := by rfl
example : (relay {} env 10 [11,11]).isNone = true := by rfl
example : (do
    let e ← send {} env 10 11
    let ops ← finish {} e 10
    return (ops.length,(send {} e 10 12).isNone,(resolve e (.free 10)).isNone,
      (resolve e (.read 10)).isNone)) = some (0,true,true,true) := by rfl

def during := do
  let one ← Borrow.enter {} env .shared 10 20
  let two ← Borrow.enter one env .shared 10 21
  return ((Borrow.authorize two (.read 20)).isSome,(Borrow.authorize two (.read 21)).isSome,
    (Borrow.authorize two (.write 21 0)).isNone,(finish two env 10).isNone,
    (send two env 10 11).isNone,(send one env 10 11).isNone,(finish one env 10).isNone)

def afterReaders := do
  let (e,ops) ← Borrow.compile {} env (.borrow .shared 10 20 (.borrow .shared 10 21
    (.seq (.atom (.read 20)) (.atom (.read 21)))))
  let (_,h) ← evalWith Heap.step env heap ops
  let next ← send {} e 10 11
  let frees ← finish {} next 11
  let (_,k) ← evalWith Heap.step next h frees
  return (ops.length,h.acc,h.data 1,frees.length,k.data 1,k.epoch 1)

#guard during == some (true,true,true,true,true,true,true)
#guard afterReaders == some (2,84,some 84,1,none,1)

end SHITalgebra.Owner.TransferExitTests

namespace SHITalgebra.Owner.MailboxTests

open Mailbox (offer tryOffer take destroy exitReceiver)

-- 10 和 11 是发送者，20 是通道私有名，30 是接收者。
def initial : Mailbox.State 20 :=
  { env := put (put Owner.empty 10 (some 1)) 11 (some 2)
    heap := {data := put (put (fun _ => none) 1 (some 84)) 2 (some 42)} }

def queued := (tryOffer {} initial 10).2
def report (b : Mailbox.State 20) :=
  (b.destroyed,b.env 10,b.env 11,b.env 20,b.env 30,
    b.heap.data 1,b.heap.epoch 1,b.heap.data 2,b.heap.epoch 2)

example : (tryOffer {} initial 10).1 = true := by rfl
example : (take {} initial 30).isNone = true := by rfl
example : queued.env 10 = none ∧ queued.env 20 = some 1 := by constructor <;> rfl
example : (offer {} queued 10).isNone = true := by rfl
example : (take {} queued 11).isNone = true := by rfl
example : tryOffer {} queued 11 = (false,queued) := by rfl
example : (exitReceiver {} queued 20).isNone = true := by rfl

def discard := destroy {} queued
def deliver := do
  let held ← take {} queued 30
  let closed ← destroy {} held
  exitReceiver {} closed 30

example : deliver.map report = discard.map report := by rfl
example : (do
    let b ← discard
    return ((take {} b 30).isNone,(destroy {} b).isNone,(tryOffer {} b 11).1,b.env 11))
    = some (true,true,false,some 2) := by rfl
example : (do
    let r ← take {} queued 30
    let b ← destroy {} r
    return ((take {} r 31).isNone,b.env 30,b.heap.data 1,b.heap.epoch 1))
    = some (true,some 1,some 84,0) := by rfl
example : (do
    let l ← Borrow.enter {} queued.env .shared 20 40
    return ((destroy l queued).isNone,(take l queued 30).isNone))
    = some (true,true) := by rfl
example : (do
    let l ← Borrow.enter {} initial.env .shared 10 40
    let (ok,b) := tryOffer l initial 10
    return (ok,b.env 10,b.env 20)) = some (false,some 1,none) := by rfl

-- 第二个发送者在满槽时失败，空出槽后重试。销毁只清理第二条消息。
def retry := do
  let (ok,b) := tryOffer {} queued 11
  guard (!ok)
  let r ← take {} b 30
  let filled ← offer {} r 11
  let closed ← destroy {} filled
  let last ← exitReceiver {} closed 30
  return (closed.heap.data 1,closed.heap.epoch 1,closed.heap.data 2,closed.heap.epoch 2,
    last.heap.data 1,last.heap.epoch 1,last.heap.epoch 2)

#guard discard.map report == some (true,none,some 2,none,none,none,1,some 42,0)
#guard deliver.map report == some (true,none,some 2,none,none,none,1,some 42,0)
#guard retry == some (some 84,0,none,1,none,1,1)

end SHITalgebra.Owner.MailboxTests

namespace SHITalgebra.Owner.CloseSendTests

open Mailbox (closeSend tryOffer take poll destroy exitReceiver)
open MailboxTests (initial queued report)

example : poll {} initial 30 = some (.pending,initial) := by rfl
example : poll {} (closeSend initial) 30 = some (.eof,closeSend initial) := by rfl
example : tryOffer {} (closeSend initial) 10 = (false,closeSend initial) := by rfl
example : closeSend (closeSend queued) = closeSend queued := by rfl
example : (closeSend queued).env 20 = some 1 ∧ (closeSend queued).heap.data 1 = some 84 :=
  by constructor <;> rfl
example : poll {} (closeSend queued) 11 = none := by rfl
example : take {} (closeSend queued) 30 = (take {} queued 30).map closeSend := by rfl
example : (do
    let l ← Borrow.enter {} queued.env .shared 20 40
    let b := closeSend queued
    return ((poll l b 30).isNone,(destroy l b).isNone,(poll {} b 30).map Prod.fst))
    = some (true,true,some .received) := by rfl

-- 关闭后读出最后一项。此后空槽也不能接受第二条消息。
def drain := do
  let (first,r) ← poll {} (closeSend queued) 30
  let (sent,b) := tryOffer {} r 11
  let (second,empty) ← poll {} b 31
  let closed ← destroy {} empty
  let last ← exitReceiver {} closed 30
  return (first,sent,b.env 11,second,closed.heap.data 1,last.heap.data 1,last.heap.epoch 1)

def discard := do
  let last ← destroy {} (closeSend queued)
  return ((poll {} last 30).isNone,(destroy {} last).isNone,report last)

#guard drain == some (.received,false,some 2,.eof,some 84,none,1)
#guard discard == some (true,true,(true,none,some 2,none,none,none,1,some 42,0))

end SHITalgebra.Owner.CloseSendTests

namespace SHITalgebra.Owner.SendersTests

open Senders (start leave move trySend)
open MailboxTests (initial)

def three : Senders.State 20 := ⟨Senders.issue [1,2,3],initial⟩

example : start [1,2,3] initial = some three := by rfl
example : (start [] initial).map (·.box.sendClosed) = some true := by rfl
example : start [1] (Mailbox.closeSend initial) = none := by rfl
example : start (q := 20) [1] {initial with destroyed := true} = none := by rfl
example : trySend three {} 4 10 = (false,three) := by rfl
example : move three 1 2 = none := by rfl
example : (leave three [1,1,2]).map (·.box.sendClosed) = some false := by rfl
example : (leave three [3,1,2]).map (·.box.sendClosed) = some true := by rfl
example : (do
    let a ← start [1,1] initial
    let b ← leave a [1]
    let c ← leave b [1]
    return (b.box.sendClosed,c.grants.heap.epoch 1)) = some (true,1) := by rfl

-- 1 把权限交给 4，旧名与另外两位发送者退出。4 仍能发出最后一条消息。
def handover := do
  let a ← move three 1 4
  let b ← leave a [1,2,3]
  let (stale,c) := trySend b {} 1 10
  let (empty,_) ← Mailbox.poll {} c.box 30
  let (sent,d) := trySend c {} 4 10
  let (full,e) := trySend d {} 4 11
  let f ← leave e [4]
  let (first,r) ← Mailbox.poll {} f.box 30
  let (last,_) ← Mailbox.poll {} r 31
  let dead ← Mailbox.destroy {} r
  let done ← Mailbox.exitReceiver {} dead 30
  return (stale,empty,sent,full,e.box.env 11,f.box.sendClosed,
    f.grants.heap.epoch 1,first,last,dead.heap.data 1,done.heap.epoch 1)

-- 一位退出仍可发，权限全部退出后拒绝发送，未发出的载荷留在发送方。
def staggered := do
  let a ← leave three [1]
  let (old,b) := trySend a {} 1 10
  let (sent,c) := trySend b {} 2 10
  let d ← leave c [2,3]
  let (late,e) := trySend d {} 3 11
  let k ← Mailbox.destroy {} e.box
  return (old,sent,late,k.heap.data 1,k.heap.epoch 1,k.env 11,k.heap.data 2,k.heap.epoch 2)

#guard handover == some (false,.pending,true,false,some 2,true,1,.received,.eof,some 84,1)
#guard staggered == some (false,true,false,none,1,some 2,some 42,0)

end SHITalgebra.Owner.SendersTests

namespace SHITalgebra.Owner.SenderSpawnTests

open Senders (spawn move leave trySend)
open MailboxTests (initial)

def one : Senders.State 20 := ⟨Senders.issue [1],initial⟩
def two : Senders.State 20 :=
  ⟨⟨[7,1],put one.grants.env 2 (some 7),
    {one.grants.heap with data := put one.grants.heap.data 7 (some 0)}⟩,initial⟩

example : one.Valid := Senders.started (xs := [1]) (box := initial) rfl
example : spawn one 1 2 7 = some two := by rfl
example : Senders.Reach one two :=
  .next .refl (.create (x := 1) (y := 2) (s := 7) rfl)
example : spawn one 9 2 7 = none := by rfl
example : spawn one 1 1 7 = none := by rfl
example : spawn one 1 2 1 = none := by rfl
example : spawn two 1 2 8 = none := by rfl
example : spawn two 1 3 7 = none := by rfl
example : spawn (q := 20) {one with box := {initial with destroyed := true}} 1 2 7 = none := by rfl
example : (do
    let b ← move one 1 2
    return ((spawn b 1 3 7).isNone,(spawn b 2 3 7).isSome)) = some (true,true) := by rfl

-- 同一入口的两种顺序。先派生，子权限可继续派生且能发送。
def createFirst := do
  let a ← spawn one 1 2 7
  let b ← leave a [1]
  let c ← spawn b 2 3 8
  let d ← leave c [2]
  let (sent,e) := trySend d {} 3 10
  let f ← leave e [3]
  let (msg,r) ← Mailbox.poll {} f.box 30
  let (endOfStream,_) ← Mailbox.poll {} r 31
  return (b.box.sendClosed,d.box.sendClosed,sent,f.box.sendClosed,msg,endOfStream,r.heap.data 1)

def exitFirst := do
  let a ← leave one [1]
  let b ← leave a [1,2]
  let (status,_) ← Mailbox.poll {} b.box 30
  return (b.box.sendClosed,(spawn b 1 2 7).isNone,(spawn b 1 2 1).isNone,
    (trySend b {} 1 10).1,status,b.box.env 10)

-- 复用释放过的槽 7。旧名 2 已经失效，重复清理旧名不影响 3。
def reuse := do
  let a ← leave two [2]
  let b ← spawn a 1 3 7
  let c ← leave b [1,2]
  let (old,_) := trySend c {} 2 10
  let (fresh,_) := trySend c {} 3 10
  let d ← leave c [3]
  return (b.grants.issued,c.grants.heap.epoch 7,c.grants.env 3,
    (spawn c 2 4 8).isNone,old,fresh,d.grants.heap.epoch 7,d.box.sendClosed)

#guard createFirst == some (false,false,true,true,.received,.eof,some 84)
#guard exitFirst == some (true,true,true,false,.eof,some 1)
#guard reuse == some ([7,1],1,some 7,true,false,true,2,true)

end SHITalgebra.Owner.SenderSpawnTests

namespace SHITalgebra.ForkTreeTests

open ForkTree (Cut Plan views)
open ForkTree.Task (root canSend trySend fork)
open Owner.SendersTests (three)

-- 根保留 1，把 2 移给子任务，双方共享 3。子任务继续把 2 移给孙任务。
def outer : Cut := ⟨[2],[3]⟩
def inner : Cut := ⟨[2],[3]⟩
def tree : Plan := .fork outer .leaf (.fork inner .leaf .leaf)
def frame := fork three (.fork outer ⟨[10],[]⟩ .leaf (.fork inner ⟨[10],[]⟩ .leaf .leaf))
def grants := root three
def row (r : Storage.Reactive.Rights) := (r 1,r 2,r 3)
def layout := (views grants tree).map (List.map row)

#guard layout == some [(some .excl,none,some .shared),(none,none,some .shared),
  (none,some .excl,some .shared)]

example : canSend three frame 0 1 = true := by rfl
example : canSend three frame 2 2 = true := by rfl
example : trySend three frame 0 {} 2 10 = (false,three) := by rfl
example : trySend three frame 1 {} 2 10 = (false,three) := by rfl
example : trySend three frame 2 {} 1 10 = (false,three) := by rfl
example : trySend three frame 2 {} 3 10 = (false,three) := by rfl
example : trySend three frame 3 {} 1 10 = (false,three) := by rfl

-- 分叉不能从父侧偷回 2，不能把共享 3 升成独占，也不能借用祖先保留的 1。
example : views grants (.fork outer (.fork inner .leaf .leaf) .leaf) = none := by rfl
example : views grants (.fork outer .leaf (.fork ⟨[3],[]⟩ .leaf .leaf)) = none := by rfl
example : views grants (.fork outer .leaf (.fork ⟨[],[1]⟩ .leaf .leaf)) = none := by rfl
example : views grants (.fork ⟨[1],[1]⟩ .leaf .leaf) = none := by rfl

def child := outer.child grants
def afterInner := inner.resume child (inner.parent child)
example : row afterInner = (none,none,some .shared) := by rfl
example : row (outer.resume grants (outer.parent grants)) = (some .excl,none,some .excl) := by rfl
example : outer.resume grants (fun _ => none) 3 = none := by rfl
example : outer.resume grants (put (outer.parent grants) 1 none) 1 = none := by rfl

-- 孙任务发消息后退出。汇合时保留消息和根的权限，子树移走的 2 已清理。
def settle := do
  let (sent,b) := trySend three frame 2 {} 2 10
  let c ← Owner.Senders.leave b outer.moved
  let (again,_) := trySend c (fork c .leaf) 0 {} 2 11
  let (msg,r) ← Owner.Mailbox.poll {} c.box 30
  return (sent,row (root c),c.grants.heap.epoch 2,again,msg,r.env 30,r.heap.data 1)

#guard settle == some (true,(some .excl,none,some .excl),1,false,.received,some 1,some 84)

end SHITalgebra.ForkTreeTests

namespace SHITalgebra.TaskSendTests

open ForkTree.Task (fork canSend canGive trySend)
open Owner.SendersTests (three)

-- 发送权 1 留在父侧，载荷 10 移给子任务。全局表允许移动，任何一个任务都不行。
def apart := fork three (.fork ⟨[],[]⟩ ⟨[10],[]⟩ .leaf .leaf)
def together := fork three (.fork ⟨[1],[]⟩ ⟨[10,11],[]⟩ .leaf .leaf)
def readOnly := fork three (.fork ⟨[1],[]⟩ ⟨[],[10]⟩ .leaf .leaf)

example : (Owner.Senders.trySend three {} 1 10).1 = true := by rfl
example : canSend three apart 0 1 = true ∧ canGive three apart 1 10 = true :=
  by constructor <;> rfl
example : trySend three apart 0 {} 1 10 = (false,three) := by rfl
example : trySend three apart 1 {} 1 10 = (false,three) := by rfl
example : trySend three readOnly 1 {} 1 10 = (false,three) := by rfl
example : trySend three readOnly 0 {} 2 10 = (false,three) := by rfl
example : (trySend three together 1 {} 1 10).1 = true := by rfl
example : trySend three together 0 {} 1 10 = (false,three) := by rfl

-- 同一数字在两张表中互不授权。
def sameName : Owner.Senders.State 20 := ⟨Owner.Senders.issue [10],three.box⟩
example : trySend sameName (fork sameName (.fork ⟨[10],[]⟩ ⟨[],[]⟩ .leaf .leaf))
    1 {} 10 10 = (false,sameName) := by rfl

def loan (m : Owner.Borrow.Mode) := do
  let l ← Owner.Borrow.enter {} three.box.env m 10 40
  return ((Owner.Borrow.authorize l (.write 40 1)).isSome,
    (trySend three together 1 l 1 10).1,(trySend three together 1 l 1 40).1)
example : loan .shared = some (false,false,false) := by rfl
example : loan .excl = some (true,false,false) := by rfl

-- 两次发送沿用同一分叉。槽满时 11 不丢失，取走 10 后可以重试。
def twice := do
  let (first,b) := trySend three together 1 {} 1 10
  let (full,c) := trySend b together 1 {} 1 11
  let r ← Owner.Mailbox.take {} c.box 30
  let d := {c with box := r}
  let (old,_) := trySend d together 1 {} 1 10
  let (second,e) := trySend d together 1 {} 1 11
  return (first,b.box.env 10,b.box.env 20,canGive b together 1 20,full,c.box.env 11,
    old,second,e.grants.env 1,e.box.env 20,e.box.env 30)

-- 已释放的槽换代后即使重新绑定同名，旧分叉也不提供授权。
def replaced := do
  let (env,h) ← Owner.evalWith Heap.step three.box.env three.box.heap
    [.free 10,.create 10 1 99]
  let b := {three with box := {three.box with env,heap := h}}
  return (env 10,h.epoch 1,(trySend b together 1 {} 1 10).1,
    (trySend b (fork b .leaf) 0 {} 1 10).1)

def replacedSender := do
  let a ← Owner.Senders.leave three [1]
  let b ← Owner.Senders.spawn a 2 1 1
  return (b.grants.env 1,b.grants.heap.epoch 1,(trySend b together 1 {} 1 10).1,
    (trySend b (fork b .leaf) 0 {} 1 10).1)

#guard twice == some (true,none,some 1,false,false,some 2,false,true,some 1,some 2,some 1)
#guard replaced == some (some 1,1,false,true)
#guard replacedSender == some (some 1,1,false,true)

end SHITalgebra.TaskSendTests

namespace SHITalgebra.TaskReceiveTests

open ForkTree.Task (Session fork payloadRight canSend canGive)
open Owner.SendersTests (three)

-- 父任务持有发送端 1，子任务持有发送端 2 和载荷 10。载荷 11 始终共享只读。
def start : Session 20 :=
  ⟨three,fork three (.fork ⟨[2],[]⟩ ⟨[10],[11]⟩ .leaf .leaf)⟩
def queued := (start.send 1 {} 2 10).2
def parent := (queued.take 0 {} 30).2

example : start.take 0 {} 30 = (false,start) := by rfl
example : queued.take 2 {} 30 = (false,queued) := by rfl
example : queued.take 0 {} 11 = (false,queued) := by rfl
example : queued.take 0 {} 20 = (false,queued) := by rfl
example : parent.take 1 {} 31 = (false,parent) := by rfl
example : parent.send 1 {} 2 30 = (false,parent) := by rfl
example : parent.state.box.env 30 = some 1 ∧ parent.state.box.env 20 = none :=
  by constructor <;> rfl
example : payloadRight parent.state parent.frame 0 30 = some .excl := by rfl
example : payloadRight parent.state parent.frame 1 30 = none := by rfl
example : payloadRight parent.state parent.frame 0 11 = some .shared ∧
    payloadRight parent.state parent.frame 1 11 = some .shared := by constructor <;> rfl
example : canSend parent.state parent.frame 0 1 = true ∧
    canSend parent.state parent.frame 1 2 = true := by constructor <;> rfl

-- 父任务以原名接收，子任务虽有发送端且记得旧名、槽号、世代，仍不能代发。
def roundTrip :=
  let (first,a) := queued.take 0 {} 10
  let (old,b) := a.send 1 {} 2 10
  let (forward,c) := b.send 0 {} 1 10
  let (second,d) := c.take 1 {} 10
  let (stale,_) := d.send 0 {} 1 10
  let (again,_) := d.send 1 {} 2 10
  (first,old,forward,second,stale,again,d.state.box.env 10,
    d.state.box.heap.data 1,d.state.box.heap.epoch 1)

def held := do
  let l ← Owner.Borrow.enter {} queued.state.box.env .shared 20 40
  let (blocked,b) := queued.take 0 l 30
  let (retry,c) := b.take 0 {} 30
  return (blocked,b.state.box.env 20,retry,c.state.box.env 30)

def closeFirst := do
  let b ← Owner.Senders.leave queued.state [1,2,3]
  let a : Session 20 := {queued with state := b}
  let (ok,c) := a.take 0 {} 30
  let (status,_) ← Owner.Mailbox.poll {} c.state.box 31
  let closed ← Owner.Mailbox.destroy {} c.state.box
  let last ← Owner.Mailbox.exitReceiver {} closed 30
  return (ok,status,canGive c.state c.frame 0 30,closed.heap.data 1,last.heap.epoch 1)

#guard roundTrip == (true,false,true,true,false,true,some 1,some 84,0)
#guard held == some (false,some 1,true,some 1)
#guard closeFirst == some (true,.eof,true,some 84,1)

end SHITalgebra.TaskReceiveTests

namespace SHITalgebra.ChannelScopeTests

open ChannelScope (launch post take exitWorker exitReader)
open Owner.MailboxTests (initial)

def base : ForkTree.Task.Route := .fork ⟨[],[]⟩ ⟨[],[]⟩ .leaf .leaf
def single : ForkTree.Task.Route := .fork ⟨[2],[]⟩ ⟨[10],[]⟩ base .leaf
def both : ForkTree.Task.Route := .fork ⟨[3],[]⟩ ⟨[11],[]⟩ single .leaf

example : launch initial .leaf = none := by rfl
example : launch initial (.fork ⟨[],[]⟩ ⟨[10],[]⟩ base .leaf) = none := by rfl
example : (launch initial base).map (·.session.state.box.sendClosed) = some true := by rfl
example : (launch initial both).bind (fun a => post a 0 {} 10) = none := by rfl
example : (launch initial both).bind (fun a => post a 2 {} 11) = none := by rfl
example : (launch initial both).bind (fun a => exitReader a 1 {}) = none := by rfl
example : (launch initial both).bind (fun a => ChannelScope.join a 0 {}) = none := by rfl

def full := do
  let a ← launch initial both
  post a 2 {} 10

example : full.bind (fun a => take a 0 {} 30) = none := by rfl
example : full.bind (fun a => take a 3 {} 30) = none := by rfl
example : full.bind (fun a => post a 3 {} 11) = none := by rfl
example : (full.bind (exitWorker · 2)).bind (exitWorker · 2) = none := by rfl

-- 同一空槽，父任务留下一份发送端时仍在等待。只给生产者发放则已到 EOF。
def compareClose := do
  let bad ← Owner.Senders.start [0,2] initial
  let waiting ← Owner.Senders.leave bad [2]
  let (before,_) ← Owner.Mailbox.poll {} waiting.box 30
  let a ← launch initial single
  let b ← exitWorker a 2
  let (after,_) ← Owner.Mailbox.poll {} b.session.state.box 30
  return (before,after)

def normal := do
  let a ← full
  let b ← exitWorker a 2
  let c ← take b 1 {} 30
  let d ← post c 3 {} 11
  let e ← exitWorker d 3
  let f ← take e 1 {} 31
  let g ← exitReader f 1 {}
  let h ← ChannelScope.join g 0 {}
  return (b.session.state.box.sendClosed,e.session.state.box.sendClosed,e.session.state.box.env 20,
    (exitReader e 1 {}).isNone,(ChannelScope.join e 0 {}).isNone,(ChannelScope.join f 0 {}).isNone,
    f.session.state.box.heap.data 1,f.session.state.box.heap.data 2,g.session.state.box.destroyed,
    (ChannelScope.join g 1 {}).isNone,h.destroyed,h.heap.epoch 1,h.heap.epoch 2)

def held := do
  let a ← full
  let b ← exitWorker a 2
  let c ← exitWorker b 3
  let d ← take c 1 {} 30
  let l ← Owner.Borrow.enter {} d.session.state.box.env .shared 30 40
  return ((exitReader d 1 l).isNone,(exitReader d 1 {}).isSome)

#guard compareClose == some (.pending,.eof)
#guard normal == some (false,true,some 2,true,true,true,some 84,some 42,false,true,true,1,1)
#guard held == some (true,true)

end SHITalgebra.ChannelScopeTests

namespace SHITalgebra.ChannelMovesTests
open ChannelScopeTests (single full)
open Owner.MailboxTests (initial)
open ChannelScope (launch exitWorker cancelReader)
open ChannelMoves

-- 入口和终态的载荷完全相同。只看名字表会放行第二次发送。
private def same := do
  let a ← launch initial single
  let b ← ChannelScope.post a 2 {} 10
  let c ← ChannelScope.take b 1 {} 10
  return ((post a 2 {} 10).isSome, (move {} (payload c) 10 20).isSome,
    ForkTree.Task.canSend c.session.state c.session.frame 2 2,
    ForkTree.Task.canGive c.session.state c.session.frame 2 10,
    (post c 2 {} 10).isSome, (ChannelScope.post c 2 {} 10).isSome)

example : same = some (true,true,true,false,false,false) := by rfl

-- 队列满、接收者退出、载荷被借读，均拒绝发送。
example : full.bind (fun a => post a 3 {} 11) = none := by rfl
example : ((launch initial single).bind (cancelReader · 1 {})).bind
    (fun a => post a 2 {} 10) = none := by rfl
private def borrowed := do
  let a ← launch initial single
  let l ← Owner.Borrow.enter {} (payload a).1 .shared 10 40
  return (post a 2 l 10).isSome
example : borrowed = some false := by rfl

-- 正常接收和取消接收各清理一次。最后一个发送者离开不丢弃队列中的值。
private def last := do
  let a ← launch initial single
  let (emptyStatus,_) ← poll a {} 30
  let b ← ChannelScope.post a 2 {} 10
  let c ← exitWorker b 2
  let (ready,_) ← poll c {} 30
  let d ← ChannelScope.take c 1 {} 30
  let (endStatus,_) ← poll d {} 31
  let got ← ChannelScope.exitReader d 1 {}
  let (_,received) ← finish got 0 {}
  let gone ← cancelReader c 1 {}
  let (_,discarded) ← finish gone 0 {}
  return (emptyStatus,ready,endStatus,(finish c 0 {}).isNone,(take gone 1 {} 30).isNone,
    received.epoch 1,discarded.epoch 1,discarded.data 2)

example : last = some (.pending,.received,.eof,true,true,1,1,some 42) := by rfl

end SHITalgebra.ChannelMovesTests

namespace SHITalgebra.ScopeKeysTests
open ScopeKeys (access key only)
private def x : Fin 16 := 10
private def parent := key 1 x
private def child := key 2 x
private def sibling := key 3 x
private def grant : ForkTree.Cut := ⟨[8],[]⟩
private def share : ForkTree.Cut := ⟨[],[8]⟩

private def start (k : ForkTree.Cut) :=
  ScopeKeys.init k 8 (only parent 8) [] parent child

private def observe (k : ForkTree.Cut) := do
  let (e,rs) ← start k
  return (access e rs parent,access e rs child,e parent,e child)

example : observe ⟨[],[]⟩ = some (some .excl,none,some 8,none) := by rfl
example : observe grant = some (none,some .excl,none,some 8) := by rfl
example : observe share = some (some .shared,some .shared,some 8,none) := by rfl
example : start ⟨[8],[8]⟩ = none := by rfl

-- 同名的并存子帧各自得到读者。不可覆盖已有读者，也不可升级共享权限。
private def sharedTwice := do
  let (e,rs) ← start share
  let (out,ls) ← ScopeKeys.init share 8 e rs parent sibling
  return (access out ls child, access out ls sibling, Owner.SharedRows.readers ls parent,
    (ScopeKeys.init share 8 e rs parent child).isNone,
    (ScopeKeys.init grant 8 e rs child sibling).isNone)

example : sharedTwice = some (some .shared,some .shared,[sibling,child],true,true) := by rfl

-- 两次 Move 不产生槽位指令。生产者不能通过同名绑定重新读、发或清理。
private def received := do
  let (e,ops) ← Owner.lower (only parent 8)
    [.move parent (key 0 x),.move (key 0 x) child]
  return (ops,e child,e (key 0 x),(Owner.resolve e (.read parent)).isNone,
    (Owner.resolve e (.move parent (key 0 x))).isNone,(Owner.resolve e (.free parent)).isNone,
    (Owner.resolve e (.read child)).isSome)

example : received = some ([],some 8,none,true,true,true,true) := by rfl

end SHITalgebra.ScopeKeysTests

namespace SHITalgebra.ForkBatchTests
open ForkBatch (Layout State mode slot)
open ScopeKeys (key)
open Owner.SharedRows (add readers)

-- 镜像分配父子帧的局部名。键 8 移交，9 从已有读者再借，10 留在父帧。
private def src (i : Nat) := key 1 (⟨i % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
private def dst (i : Nat) := key 2 (⟨i % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
private def d : Layout := ⟨src,dst⟩
private def a : State :=
  (put (put (put Owner.empty (src 8) (some 8)) 3 (some 9)) (src 10) (some 10),
    add [] 3 (src 9))
private def plan : ForkTree.Cut := ⟨[8],[9]⟩
private def inspect (ids : List Nat) := do
  let b ← ForkBatch.check d ids plan a
  return (mode b (src 8),mode b (dst 8),slot b (dst 8),
    mode b (src 9),mode b (dst 9),slot b (dst 9),mode b 3,
    mode b (src 10),mode b (dst 10),slot b (src 10))

example : inspect [8,9,10] = some (none,some .excl,some 8,some .shared,some .shared,
    some 9,some .shared,some .excl,none,some 10) := by rfl
example : inspect [10,9,8] = inspect [8,9,10] := by rfl
example : ForkBatch.check d [8,10] plan a = none := by rfl
example : ForkBatch.check d [8,9,9] plan a = none := by rfl
example : ForkBatch.check d [8,9] ⟨[8,9],[]⟩ a = none := by rfl
example : ForkBatch.check d [8,9] ⟨[8],[8,9]⟩ a = none := by rfl
example : ForkBatch.check d [8,9] plan (put a.1 (dst 8) (some 11),a.2) = none := by rfl

-- 单看两个移交都能通过，若子名相撞，按序写表时第二次就失败。
private def clash : Layout := ⟨src,fun _ => dst 8⟩
private def moves : ForkTree.Cut := ⟨[8,10],[]⟩
example : (ForkBatch.run clash moves [8] a).isSome = true := by rfl
example : (ForkBatch.run clash moves [10] a).isSome = true := by rfl
example : ForkBatch.run clash moves [8,10] a = none := by rfl
example : ForkBatch.check clash [8,10] moves a = none := by rfl

-- 两个别名指向同一个根。再借出的顺序只改变读者排列。
private def aliases : State := (a.1,add a.2 3 (src 11))
private def ordered (ids : List Nat) := do
  let b ← ForkBatch.check d ids ⟨[],[9,11]⟩ aliases
  return (readers b.2 3, slot b (dst 9),slot b (dst 11))
example : ordered [9,11] = some ([dst 11,dst 9,src 11,src 9],some 9,some 9) := by rfl
example : ordered [11,9] = some ([dst 9,dst 11,src 11,src 9],some 9,some 9) := by rfl

end SHITalgebra.ForkBatchTests

namespace SHITalgebra.ForkExitTests
open ForkBatch (Layout State mode slot)
open Owner.SharedRows (Rows add)

private def d : Layout := ⟨id,fun i => 100 + i⟩
private def ids := [1,2,3]
private def plan : ForkTree.Cut := ⟨[1],[2]⟩
private def entry (rs : Rows) : State :=
  (put (put (put Owner.empty 1 (some 8)) 2 (some 9)) 3 (some 10),rs)
private def heap : Heap := {data := fun s => if s ∈ [8,9,10] then some (s + 10) else none}

-- 1 移交，2 只读，3 保留。子帧可以先把 101 移给返回名 50，父侧也可移走 3。
private def inspect (rs : Rows) (moves : List Owner.Instr) := do
  let a := entry rs
  let b ← ForkBatch.check d ids plan a
  let (env,h) ← Owner.evalWith Heap.step b.1 heap moves
  let (out,last) ← ForkExit.close d ids a b (env,b.2) h
  return (slot out 1,mode out 2,slot out 3,slot out 50,mode out 101,mode out 102,
    last.data 8,last.epoch 8,last.data 9,last.epoch 9)

example : inspect [] [] =
    some (none,some .excl,some 10,none,none,none,none,1,some 19,0) := by rfl
example : inspect [] [.move 101 50,.move 3 51] =
    some (none,some .excl,none,some 8,none,none,some 18,0,some 19,0) := by rfl
-- 外层读者还在，不能把 2 升为独占。
example : inspect (add [] 2 30) [] =
    some (none,some .shared,some 10,none,none,none,none,1,some 19,0) := by rfl

-- 若另一个读者仍在，直接退到入口行会错误地开放写入。
private def pending := do
  let a := entry []
  let b ← ForkBatch.check d ids plan a
  let extra : State := (b.1,add b.2 2 40)
  return (mode extra 2,mode (b.1,a.2) 2,(ForkExit.close d ids a b extra heap).isSome)

example : pending = some (some .shared,some .excl,false) := by rfl

-- 子帧继续移交并再借。内层退出后仍有外层读者，外层退出才恢复独占。
private def nested (backwards : Bool) := do
  let a := entry []
  let b ← ForkBatch.check d ids plan a
  let inner : Layout := ⟨d.dst,fun i => 200 + i⟩
  let c ← ForkBatch.check inner ids plan b
  let outerFrame : ForkExit.Frame := ⟨d,ids,plan,a,b⟩
  let innerFrame : ForkExit.Frame := ⟨inner,ids,plan,b,c⟩
  let (e,h) ← Owner.evalWith Heap.step c.1 heap [.move 201 50]
  let (mid,_) ← ForkExit.close inner ids b c (e,c.2) h
  let frames := if backwards then [outerFrame,innerFrame] else [innerFrame,outerFrame]
  let (out,last) ← ForkExit.unwind frames (e,c.2) h
  return (mode mid 2,mode out 2,slot out 1,slot out 101,slot out 201,slot out 50,last.data 8)

example : nested false =
    some (some .shared,some .excl,none,none,none,some 8,some 18) := by rfl
example : nested true = none := by rfl

end SHITalgebra.ForkExitTests

namespace SHITalgebra.ChannelCancelTests

open ChannelScope (launch post tryPost take cancelReader leaveWorkers)
open ChannelScopeTests (single both full)
open Owner.MailboxTests (initial)

def stopped := do
  let a ← launch initial single
  cancelReader a 1 {}

example : (launch initial single).bind (cancelReader · 0 {}) = none := by rfl
example : (launch initial single).bind (cancelReader · 2 {}) = none := by rfl
example : stopped.bind (cancelReader · 1 {}) = none := by rfl
example : stopped.bind (fun a => post a 2 {} 10) = none := by rfl
example : stopped.bind (fun a => ChannelScope.join a 0 {}) = none := by rfl
example : (full.bind (cancelReader · 1 {})).bind (fun a => take a 1 {} 30) = none := by rfl
example : stopped.bind (leaveWorkers · [2,2]) = none := by rfl

-- 同一消息，只有在接收者还在时才能发送。失败后仍可在原作用域清理。
def beforePost := do
  let a ← launch initial single
  let b ← cancelReader a 1 {}
  let (sent,c) := tryPost b 2 {} 10
  let box := c.session.state.box
  let ops ← Owner.TransferExit.finish {} box.env 10
  let (_,h) ← Owner.evalWith Heap.step box.env box.heap ops
  return ((tryPost a 2 {} 10).1,sent,box.env 10,box.env 20,box.heap.data 1,
    box.heap.epoch 1,h.data 1,h.epoch 1)

-- 两个值分别由接收端和通道清理。生产者按反向次序退出。
def mixed := do
  let a ← full
  let b ← take a 1 {} 30
  let c ← post b 3 {} 11
  let busy ← Owner.Borrow.enter {} c.session.state.box.env .shared 30 40
  let d ← cancelReader c 1 {}
  let e ← leaveWorkers d [3,2]
  let box := e.session.state.box
  let held ← Owner.Borrow.enter {} box.env .shared 20 41
  let last ← ChannelScope.join e 0 {}
  return ((cancelReader c 1 busy).isNone,box.env 30,box.heap.epoch 1,box.env 20,box.heap.data 2,
    box.heap.epoch 2,(ChannelScope.join e 0 held).isNone,last.env 20,last.heap.epoch 1,
    last.heap.epoch 2,last.heap.data 2,(Owner.Mailbox.destroy {} last).isNone)

-- 发送方遇到满槽，消费者随后退出。重试不会消费第二个值。
def retry := do
  let a ← full
  let (first,b) := tryPost a 3 {} 11
  let c ← cancelReader b 1 {}
  let (again,d) := tryPost c 3 {} 11
  let e ← leaveWorkers d [2,3]
  let last ← ChannelScope.join e 0 {}
  return (first,again,last.heap.epoch 1,last.env 11,last.heap.data 2,last.heap.epoch 2)

#guard beforePost == some (true,false,some 1,none,some 84,0,none,1)
#guard mixed == some (true,none,1,some 2,some 42,0,true,none,1,1,none,true)
#guard retry == some (false,false,1,some 2,some 42,0)

open ChannelScope (finishWorker)

def senderExit (cancel : Bool) := do
  let a ← launch initial single
  let b ← if cancel then cancelReader a 1 {} else some a
  let (sent,c) := tryPost b 2 {} 10
  let d ← finishWorker c 2 {} 10
  let box := d.session.state.box
  return (sent,d.workers,d.session.state.grants.env 2,box.env 10,box.env 20,
    box.heap.data 1,box.heap.epoch 1,(finishWorker d 2 {} 10).isNone)

#guard senderExit false == some (true,[],none,none,some 1,some 84,0,true)
#guard senderExit true == some (false,[],none,none,none,none,1,true)

-- 满槽时只清理第二个值。若接收者用原名取回第一个值，旧任务不得凭名字清理。
def senderRights := do
  let a ← full
  let (sent,b) := tryPost a 3 {} 11
  let held ← Owner.Borrow.enter {} b.session.state.box.env .shared 11 40
  let c ← finishWorker b 3 {} 11
  let d ← take c 1 {} 10
  let box := d.session.state.box
  return (sent,(finishWorker b 3 held 11).isNone,(finishWorker b 2 {} 11).isNone,
    box.env 10,box.heap.data 1,box.heap.epoch 1,box.heap.data 2,box.heap.epoch 2,
    (finishWorker d 2 {} 10).isNone)

#guard senderRights == some (false,true,true,some 1,some 84,0,none,1,true)
example : full.bind (fun a => finishWorker a 2 {} 20) = none := by rfl
example : (stopped.bind (fun a => finishWorker a 2 {} 10)).isSome = true := by rfl

end SHITalgebra.ChannelCancelTests
