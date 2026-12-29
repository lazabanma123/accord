import SHITalgebra.Core.Concurrency.TaskReceive

/-! 结构化单槽 MPSC。父任务 0 保留存储，叶子 1 独占接收端，
其余叶子各持一份同号发送权限。编号为消除遮蔽后的任务名。接收端可提前退出。 -/
namespace SHITalgebra.ChannelScope

open ForkTree.Task (Session Route)
open Owner (Name)

def width : Route → Nat
  | .leaf => 1
  | .fork _ _ a b => width a + width b

structure Running (q : Name) where
  session : Session q
  workers : List Nat
  receiver : Option Nat
  received : List Name := []

variable {q i : Nat} {a b : Running q} {x : Name} {l : Owner.Borrow.Loans}

-- 从父作用域进入并行区。只给实际生产者发放权限，路由必须把每份权限交给对应叶子。
def launch (box : Owner.Mailbox.State q) (plan : Route) : Option (Running q) := do
  let ids := (List.range (width plan - 2)).map (· + 2)
  let state ← Owner.Senders.start ids box
  let f := ForkTree.Task.fork state plan
  if f.leaf 1 && ids.all (fun j => ForkTree.Task.canSend state f j j) then
    some {session := ⟨state,f⟩, workers := ids, receiver := some 1}
  else none

structure Running.Valid (a : Running q) : Prop where
  state : a.session.state.Valid
  live : a.session.state.box.destroyed = false
  producer : ∀ j, j ∈ a.workers → 2 ≤ j
  grants : ∀ j, j ∈ a.workers ↔ ∃ r, a.session.state.grants.env j = some r
  reader : a.receiver = some 1 ∨ a.receiver = none
  privateSlot : q ∉ a.received

def post (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) (x : Name) : Option (Running q) :=
  if i ∈ a.workers ∧ a.receiver = some 1 then
    let (ok,next) := a.session.send i l i x
    if ok then some {a with session := next} else none
  else none

-- 失败时返回入口状态，调用方保留未交出的载荷。
def tryPost (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) (x : Name) : Bool × Running q :=
  match post a i l x with
  | some next => (true,next)
  | none => (false,a)

def take (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) (x : Name) : Option (Running q) :=
  if a.receiver = some i then do
    let (s,f) ← ForkTree.Task.receive a.session.state a.session.frame i l x
    return {a with session := ⟨s,f⟩, received := x :: a.received}
  else none

def exitWorker (a : Running q) (i : Nat) : Option (Running q) :=
  if i ∈ a.workers then do
    let s ← Owner.Senders.leave a.session.state [i]
    return {a with workers := a.workers.filter (· != i), session := {a.session with state := s}}
  else none

-- 两种退出路径都只清理已取走的值。队列槽仍归通道。
def cancelReader (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) : Option (Running q) :=
  let box := a.session.state.box
  if a.receiver = some i ∧ a.received.all l.available then do
    let (env,heap) ← Owner.evalWith Heap.step box.env box.heap (Owner.cleanup box.env a.received)
    let state := {a.session.state with box := {box with env,heap}}
    return {a with session := {a.session with state}, receiver := none, received := []}
  else none

def exitReader (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) : Option (Running q) :=
  if a.session.state.box.sendClosed ∧ a.session.state.box.env q = none then
    cancelReader a i l
  else none

-- 只有父任务在子任务全部退出后才可以执行这一步。
def join (a : Running q) (actor : Nat) (l : Owner.Borrow.Loans) :=
  if actor = 0 ∧ a.workers = [] ∧ a.receiver = none then
    Owner.Mailbox.destroy l a.session.state.box
  else none

theorem launched {box : Owner.Mailbox.State q} {plan : Route} (h : launch box plan = some a) :
    a.Valid ∧ a.receiver = some 1 ∧
    (∀ j ∈ a.workers, ForkTree.Task.canSend a.session.state a.session.frame j j = true) := by
  let ids := (List.range (width plan - 2)).map (· + 2)
  obtain ⟨s,start,ok⟩ := Option.bind_eq_some_iff.mp h
  have valid := Owner.Senders.started start
  change Owner.Senders.start ids box = some s at start
  unfold Owner.Senders.start at start
  split at start
  · contradiction
  rename_i openBox
  simp at openBox
  dsimp only at ok
  split at ok
  · rename_i routes
    cases ok
    cases start
    refine ⟨⟨valid,?_,?_,?_,.inl rfl,by simp⟩,rfl,List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp routes).2⟩
    · cases (Owner.Senders.issue ids).active <;> simp [openBox.1,Owner.Mailbox.closeSend]
    · intro j mem
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
      omega
    · intro j
      simp [Owner.Senders.issue,ids]
  · contradiction

-- WAIT 不持有发送端。关闭只看仍未退出的生产者，和父作用域是否退出无关。
theorem last_sender (ok : a.Valid) :
    a.session.state.box.sendClosed = true ↔ a.workers = [] := by
  rw [ok.state.2,Bool.not_eq_true']
  have active := Owner.Senders.active_iff ok.state.1
  constructor
  · intro off
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j mem
    have on := active.mpr ⟨j,(ok.grants j).mp mem⟩
    simp [on] at off
  · intro empty
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨j,held⟩ := active.mp on
    have mem := (ok.grants j).mpr held
    simp [empty] at mem

theorem parent_waits (ok : a.Valid) (l : Owner.Borrow.Loans) (x : Name) :
    a.session.state.grants.env 0 = none ∧ post a 0 l x = none ∧ take a 0 l x = none ∧
    post a 1 l x = none ∧ ∀ j ∈ a.workers, take a j l x = none := by
  have absent (j : Nat) (low : j < 2) : j ∉ a.workers :=
    fun h => Nat.not_le_of_lt low (ok.producer j h)
  have gone : a.session.state.grants.env 0 = none := by
    cases h : a.session.state.grants.env 0 with
    | none => rfl
    | some r => exact (absent 0 (by decide) ((ok.grants 0).mpr ⟨r,h⟩)).elim
  refine ⟨gone,by simp [post,absent 0 (by decide)],?_,by simp [post,absent 1 (by decide)],?_⟩
  · rcases ok.reader with h | h <;> simp [take,h]
  · intro j mem
    have ne : 1 ≠ j := by have := ok.producer j mem; omega
    rcases ok.reader with h | h <;> simp [take,h,ne]

theorem worker_left (ok : a.Valid) (mem : i ∈ a.workers) :
    ∃ b, exitWorker a i = some b ∧ b.Valid ∧ b.receiver = a.receiver ∧
      b.workers = a.workers.filter (· != i) ∧ b.session.state.box.env = a.session.state.box.env ∧
      b.session.state.box.heap = a.session.state.box.heap := by
  obtain ⟨s,ran,valid,spec,box,_⟩ := Owner.Senders.scope ok.state [i]
  let b := {a with workers := a.workers.filter (· != i), session := {a.session with state := s}}
  refine ⟨b,by simp [exitWorker,mem,ran,b],⟨valid,?_,?_,?_,ok.reader,ok.privateSlot⟩,rfl,rfl,?_,?_⟩
  · change s.box.destroyed = false
    rw [box]; split <;> exact ok.live
  · intro j h
    exact ok.producer j (List.mem_filter.mp h).1
  · intro j
    by_cases eq : j = i <;> simp [b,spec.names,eq,ok.grants]
  · change s.box.env = _
    rw [box]; split <;> rfl
  · change s.box.heap = _
    rw [box]; split <;> rfl

theorem post_spec (ok : a.Valid) (pass : post a i l x = some b) :
    (b.Valid ∧ b.workers = a.workers ∧ b.receiver = a.receiver) ∧
    Owner.Mailbox.offer l a.session.state.box x = some b.session.state.box := by
  unfold post at pass
  split at pass
  · cases send : ForkTree.Task.trySend a.session.state a.session.frame i l i x with
    | mk flag s =>
      cases flag <;> simp [Session.send,send] at pass
      subst b
      obtain ⟨_,_,raw⟩ := ForkTree.Task.accepted.mp send
      obtain ⟨valid,same,_,offered⟩ := Owner.Senders.sent ok.state raw
      obtain ⟨_,_,_,_,shape⟩ := Owner.Mailbox.offered offered
      exact ⟨⟨⟨valid,by simp [shape,ok.live],ok.producer,by simp [same,ok.grants],
        ok.reader,ok.privateSlot⟩,rfl,rfl⟩,offered⟩
  · contradiction

theorem posted (ok : a.Valid) (pass : post a i l x = some b) :
    b.Valid ∧ b.workers = a.workers ∧ b.receiver = a.receiver :=
  (post_spec ok pass).1

theorem taken (ok : a.Valid) (pass : take a i l x = some b) :
    i = 1 ∧ b.Valid ∧ b.workers = a.workers ∧ b.receiver = some i ∧
    b.session.state.box.env q = none := by
  unfold take at pass
  split at pass
  · rename_i who
    obtain ⟨⟨s,f⟩,got,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    have actor : i = 1 := by
      rcases ok.reader with h | h <;> simp [h] at who
      exact who.symm
    unfold ForkTree.Task.receive at got
    split at got
    · obtain ⟨box,read,rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
      cases pair
      obtain ⟨_,move,shape⟩ := Owner.Mailbox.taken read
      have alive : box.destroyed = false := by rw [shape]; exact ok.live
      have flag : box.sendClosed = !a.session.state.grants.active := by rw [shape]; exact ok.state.2
      obtain ⟨_,_,⟨slot,src⟩,vacant,changeEnv⟩ := Owner.TransferExit.send_iff.mp move
      have ne : q ≠ x := by rintro rfl; simp [src] at vacant
      refine ⟨actor,⟨⟨ok.state.1,flag⟩,alive,ok.producer,ok.grants,ok.reader,?_⟩,rfl,who,?_⟩
      · simpa using And.intro ne ok.privateSlot
      change box.env q = none
      rw [← changeEnv]
      simp [Owner.transfer,Owner.swap,vacant]
    · contradiction
  · contradiction

theorem cancelled (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (pass : cancelReader a i l = some b) :
    b.Valid ∧ b.workers = a.workers ∧ b.receiver = none ∧ b.received = [] ∧
    b.session.state.box.env q = a.session.state.box.env q ∧
    Owner.OwnOK b.session.state.box.env (project b.session.state.box.heap) ∧
    NoFuture b.session.state.box.heap ∧
    Owner.Exit a.received a.session.state.box.env a.session.state.box.heap
      b.session.state.box.env b.session.state.box.heap := by
  unfold cancelReader at pass
  dsimp only at pass
  split at pass
  · obtain ⟨⟨e,h⟩,ran,pair⟩ := Option.bind_eq_some_iff.mp pass
    cases pair
    obtain ⟨_,_,_,exec,spec,next,safe⟩ := Owner.cleanup_spec a.received wf owns
    rw [ran] at exec
    cases exec
    refine ⟨⟨ok.state,ok.live,ok.producer,ok.grants,.inr rfl,by simp⟩,rfl,rfl,rfl,?_,next,safe,spec⟩
    simp [spec.names,ok.privateSlot]
  · contradiction

-- 正常结束必须已经关闭发送并取完最后一条。消费者退出不销毁底层通道。
theorem reader_left (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (pass : exitReader a i l = some b) :
    a.workers = [] ∧ b.Valid ∧ b.workers = [] ∧ b.receiver = none ∧
    b.received = [] ∧ b.session.state.box.env q = none ∧
    Owner.Exit a.received a.session.state.box.env a.session.state.box.heap
      b.session.state.box.env b.session.state.box.heap := by
  unfold exitReader at pass
  split at pass
  · rename_i ready
    have done := (last_sender ok).mp ready.1
    obtain ⟨valid,same,gone,empty,slot,_,_,spec⟩ := cancelled ok wf owns pass
    exact ⟨done,valid,same.trans done,gone,empty,slot.trans ready.2,spec⟩
  · contradiction

theorem join_guard {box : Owner.Mailbox.State q} (pass : join a i l = some box) :
    i = 0 ∧ a.workers = [] ∧ a.receiver = none ∧ box.destroyed = true := by
  unfold join at pass
  split at pass
  · rename_i ready
    refine ⟨ready.1,ready.2.1,ready.2.2,?_⟩
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rfl
  · contradiction

theorem eof (ok : a.Valid) (loans : Owner.Borrow.Loans) (y : Name) :
    Owner.Mailbox.poll loans a.session.state.box y = some (.eof,a.session.state.box) ↔
      a.session.state.box.env q = none ∧ a.workers = [] := by
  rw [Owner.Mailbox.eof_iff,last_sender ok]
  simp [ok.live]

theorem join_after (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (pass : exitReader a i l = some b) (ready : l.available q = true) :
    join b 0 l = some {b.session.state.box with destroyed := true} := by
  obtain ⟨_,valid,done,closed,_,vacant,_⟩ := reader_left ok wf owns pass
  have free := (Owner.Mailbox.drained (b := b.session.state.box) (y := 0) valid.live vacant ready).2
  simpa [join,done,closed] using free

-- 分发后，父任务也不能通过别人的发送端代发。
theorem sender_owner {box : Owner.Mailbox.State q} {plan : Route}
    (h : launch box plan = some a)
    (right : ForkTree.Task.canSend a.session.state a.session.frame i x = true) :
    i = x ∧ 2 ≤ i := by
  obtain ⟨ok,_,routed⟩ := launched h
  obtain ⟨slot,bound,_⟩ := ForkTree.Task.current right
  have mem := (ok.grants x).mpr ⟨slot,bound⟩
  have eq : i = x := ForkTree.Task.owns_unique right (routed x mem)
  exact ⟨eq,eq.symm ▸ ok.producer x mem⟩

theorem disconnected (gone : a.receiver = none) (actor : Nat) (loans : Owner.Borrow.Loans)
    (name : Name) :
    tryPost a actor loans name = (false,a) ∧ take a actor loans name = none ∧
    cancelReader a actor loans = none := by
  simp [tryPost,post,take,cancelReader,gone]

-- 在合法状态中，消费者可以主动结束，不要求生产者已结束或队列为空。
theorem can_cancel (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (reader : a.receiver = some i) (ready : a.received.all l.available = true) :
    ∃ b, cancelReader a i l = some b := by
  obtain ⟨_,_,_,ran,_⟩ := Owner.cleanup_spec a.received wf owns
  simp [cancelReader,reader,ready,ran]

-- 任意有限个成功的生产者退出步骤只改变发送权限与关闭标志。
def leaveWorkers (a : Running q) (order : List Nat) := order.foldlM exitWorker a

theorem workers_left {order : List Nat} (ok : a.Valid) (pass : leaveWorkers a order = some b) :
    b.Valid ∧ b.receiver = a.receiver ∧
    b.session.state.box.env = a.session.state.box.env ∧
    b.session.state.box.heap = a.session.state.box.heap := by
  induction order generalizing a with
  | nil =>
    change some a = some b at pass
    cases pass
    exact ⟨ok,rfl,rfl,rfl⟩
  | cons j rest ih =>
    have mem : j ∈ a.workers := by
      by_cases missing : j ∈ a.workers
      · exact missing
      simp [leaveWorkers,exitWorker,missing] at pass
    obtain ⟨next,ran,valid,same,_,env,heap⟩ := worker_left ok mem
    have tail : leaveWorkers next rest = some b := by
      simpa [leaveWorkers,ran] using pass
    obtain ⟨last,reader,names,data⟩ := ih valid tail
    exact ⟨last,reader.trans same,names.trans env,data.trans heap⟩

-- 从提前退出到父任务销毁。仍在槽中的值只在最后一步释放一次。
theorem cancel_join {order : List Nat} {c : Running q} {slot : Slot}
    (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (queued : a.session.state.box.env q = some slot)
    (stop : cancelReader a 1 l = some b)
    (left : leaveWorkers b order = some c) (done : c.workers = [])
    {finalLoans : Owner.Borrow.Loans} (ready : finalLoans.available q = true) :
    c.receiver = none ∧ c.session.state.box.env q = some slot ∧
    c.session.state.box.heap.data slot = a.session.state.box.heap.data slot ∧
    ∃ last, join c 0 finalLoans = some last ∧ last.destroyed = true ∧
      last.heap.data slot = none ∧ last.heap.epoch slot = a.session.state.box.heap.epoch slot + 1 ∧
      Owner.Exit [q] c.session.state.box.env c.session.state.box.heap last.env last.heap ∧
      Owner.OwnOK last.env (project last.heap) ∧ NoFuture last.heap := by
  obtain ⟨valid,_,gone,_,keep,owned,safe,exit⟩ := cancelled ok wf owns stop
  obtain ⟨vc,receiver,env,heap⟩ := workers_left valid left
  have closed := receiver.trans gone
  have bound : c.session.state.box.env q = some slot := by rw [env,keep,queued]
  have outside : ¬ Owner.localSlot a.session.state.box.env a.received slot := by
    rintro ⟨x,mem,src⟩
    exact ok.privateSlot (owns.unique src queued ▸ mem)
  obtain ⟨data,epoch⟩ := exit.kept slot outside
  rw [← heap] at data epoch safe owned
  rw [← env] at owned
  obtain ⟨last,ran,endFlag,spec,finalOwn,finalSafe⟩ :=
    Owner.Mailbox.destroy_cleanup safe owned vc.live ready
  obtain ⟨dead,once⟩ := spec.freed slot ⟨q,by simp,bound⟩
  rw [epoch] at once
  exact ⟨closed,bound,data,last,by simpa [join,done,closed] using ran,
    endFlag,dead,once,spec,finalOwn,finalSafe⟩

-- 先取消再尝试发送。生产者手上尚未交出的值不会被空队列的销毁吞掉。
theorem cancel_first {order : List Nat} {c : Running q} {slot : Slot}
    (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (empty : a.session.state.box.env q = none) (outside : x ∉ a.received)
    (src : a.session.state.box.env x = some slot)
    (stop : cancelReader a 1 l = some b)
    (left : leaveWorkers b order = some c) (done : c.workers = [])
    {finalLoans : Owner.Borrow.Loans} (ready : finalLoans.available q = true) (actor : Nat) :
    tryPost b actor finalLoans x = (false,b) ∧
    join c 0 finalLoans = some {c.session.state.box with destroyed := true} ∧
    c.session.state.box.env x = some slot ∧
    c.session.state.box.heap.data slot = a.session.state.box.heap.data slot ∧
    c.session.state.box.heap.epoch slot = a.session.state.box.heap.epoch slot := by
  obtain ⟨valid,_,gone,_,keep,_,_,exit⟩ := cancelled ok wf owns stop
  obtain ⟨vc,receiver,env,heap⟩ := workers_left valid left
  have closed := receiver.trans gone
  have vacant : c.session.state.box.env q = none := by rw [env,keep,empty]
  have free := (Owner.Mailbox.drained (b := c.session.state.box) (y := x) vc.live vacant ready).2
  refine ⟨(disconnected gone actor finalLoans x).1,by simpa [join,done,closed] using free,?_,?_⟩
  · simp [env,exit.names,outside,src]
  · rw [heap]
    apply exit.kept
    rintro ⟨y,mem,bound⟩
    exact outside (owns.unique bound src ▸ mem)

theorem failed_post (failed : (tryPost a i l x).1 = false) :
    tryPost a i l x = (false,a) := by
  cases h : post a i l x <;> simp [tryPost,h] at failed ⊢

-- 生产者退出时只有一个局部消息名。已移出的名字不再清理。
-- 若名字仍有绑定，必须核对当前任务的独占权及借用，不能仅凭旧名释放。
def finishWorker (a : Running q) (i : Nat) (l : Owner.Borrow.Loans) (x : Name) :
    Option (Running q) :=
  let box := a.session.state.box
  if i ∈ a.workers ∧ x ≠ q ∧
      (box.env x = none ∨
        (ForkTree.Task.canGive a.session.state a.session.frame i x = true ∧ l.available x = true)) then do
    let (env,heap) ← Owner.evalWith Heap.step box.env box.heap (Owner.cleanup box.env [x])
    let state := {a.session.state with box := {box with env,heap}}
    exitWorker {a with session := {a.session with state}} i
  else none

theorem finish_worker (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (mem : i ∈ a.workers) (privateName : x ≠ q)
    (ready : a.session.state.box.env x = none ∨
      (ForkTree.Task.canGive a.session.state a.session.frame i x = true ∧ l.available x = true)) :
    ∃ b, finishWorker a i l x = some b ∧ b.Valid ∧ i ∉ b.workers ∧
      b.session.state.grants.env i = none ∧ b.receiver = a.receiver ∧
      b.session.state.box.env q = a.session.state.box.env q ∧
      Owner.OwnOK b.session.state.box.env (project b.session.state.box.heap) ∧
      NoFuture b.session.state.box.heap ∧
      Owner.Exit [x] a.session.state.box.env a.session.state.box.heap
        b.session.state.box.env b.session.state.box.heap := by
  obtain ⟨env,heap,_,run,exit,next,safe⟩ := Owner.cleanup_spec [x] wf owns
  let state : Owner.Senders.State q := {a.session.state with box := {a.session.state.box with env,heap}}
  let mid := {a with session := {a.session with state}}
  have valid : mid.Valid := ⟨ok.state,ok.live,ok.producer,ok.grants,ok.reader,ok.privateSlot⟩
  obtain ⟨b,left,v,reader,workers,names,data⟩ := worker_left valid (i := i) mem
  have gone : i ∉ b.workers := by simp [workers]
  have revoked : b.session.state.grants.env i = none := by
    cases h : b.session.state.grants.env i with
    | none => rfl
    | some r => exact (gone ((v.grants i).mpr ⟨r,h⟩)).elim
  refine ⟨b,?_,v,gone,revoked,reader,?_⟩
  · unfold finishWorker
    dsimp only
    rw [ite_eq_left ⟨mem,privateName,ready⟩,run]
    exact left
  · rw [names,data]
    exact ⟨by simpa [Ne.symm privateName] using exit.names q,next,safe,exit⟩

-- 发送后立即退出。成功时队列接管同一槽，失败时原槽只释放一次。
theorem post_exit {slot : Slot} (ok : a.Valid) (wf : NoFuture a.session.state.box.heap)
    (owns : Owner.OwnOK a.session.state.box.env (project a.session.state.box.heap))
    (mem : i ∈ a.workers) (privateName : x ≠ q) (src : a.session.state.box.env x = some slot)
    (right : ForkTree.Task.canGive a.session.state a.session.frame i x = true)
    (free : l.available x = true) :
    let result := tryPost a i l x
    ∃ b, finishWorker result.2 i l x = some b ∧ b.Valid ∧ i ∉ b.workers ∧
      b.session.state.grants.env i = none ∧ b.session.state.box.env x = none ∧
      Owner.OwnOK b.session.state.box.env (project b.session.state.box.heap) ∧
      NoFuture b.session.state.box.heap ∧
      if result.1 then
        b.session.state.box.env q = some slot ∧
        b.session.state.box.heap.data slot = a.session.state.box.heap.data slot ∧
        b.session.state.box.heap.epoch slot = a.session.state.box.heap.epoch slot
      else
        b.session.state.box.env q = a.session.state.box.env q ∧
        b.session.state.box.heap.data slot = none ∧
        b.session.state.box.heap.epoch slot = a.session.state.box.heap.epoch slot + 1 := by
  unfold tryPost
  cases h : post a i l x with
  | none =>
    obtain ⟨b,ran,v,gone,revoked,_,keep,next,safe,exit⟩ :=
      finish_worker ok wf owns mem privateName (.inr ⟨right,free⟩)
    exact ⟨b,ran,v,gone,revoked,by simp [exit.names],next,safe,keep,
      exit.freed slot ⟨x,by simp,src⟩⟩
  | some c =>
    obtain ⟨⟨vc,same,_⟩,offer⟩ := post_spec ok h
    obtain ⟨_,heap,owned,empty,queued,_⟩ := Owner.Mailbox.queued owns src offer
    obtain ⟨b,ran,v,gone,revoked,_,keep,next,safe,exit⟩ :=
      finish_worker (i := i) (l := l) vc (heap.symm ▸ wf) owned (same.symm ▸ mem) privateName (.inl empty)
    have kept := exit.kept slot (by simp [Owner.localSlot,empty])
    rw [heap] at kept
    exact ⟨b,ran,v,gone,revoked,by simp [exit.names],next,safe,keep.trans queued,kept⟩

end SHITalgebra.ChannelScope
