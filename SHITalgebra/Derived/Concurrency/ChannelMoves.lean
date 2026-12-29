import SHITalgebra.Core.Concurrency.ChannelScope

/-! 同步后的单槽通道。仅比较一次操作是否获准及其载荷表和堆。
任务路由、端点和借用仍取自入口，操作后的路由更新沿用 ChannelScope。 -/
namespace SHITalgebra.ChannelMoves
open Owner (Name Env)
open Owner.Borrow (Loans)
open ChannelScope (Running)
open ForkTree.Task (canSend canGive)

variable {q : Name} {a : Running q}
abbrev Payload := Env × Heap
def data (b : Owner.Mailbox.State q) : Payload := (b.env,b.heap)
def payload (a : Running q) := data a.session.state.box

def move (l : Loans) (p : Payload) (x y : Name) : Option Payload := do
  let e ← Owner.TransferExit.send l p.1 x y
  return (e,p.2)

-- 发送者当前拥有发送权时，该通道必然还有生产者。
def post (a : Running q) (i : Nat) (l : Loans) (x : Name) : Option Payload :=
  let s := a.session.state
  let f := a.session.frame
  if a.receiver = some 1 ∧ canSend s f i i ∧ canGive s f i x then
    move l (payload a) x q
  else none

def take (a : Running q) (i : Nat) (l : Loans) (x : Name) : Option Payload :=
  if a.receiver = some i ∧ a.session.frame.leaf i then move l (payload a) q x
  else none

-- 只在有效 Running 中比较。父任务须等所有端点退出才能回收私有槽。
def finish (a : Running q) (i : Nat) (l : Loans) : Option Payload :=
  let p := payload a
  if i = 0 ∧ a.workers = [] ∧ a.receiver = none ∧ l.available q then
    Owner.evalWith Heap.step p.1 p.2 (Owner.cleanup p.1 [q])
  else none

private theorem offer_eq {b : Owner.Mailbox.State q} (live : b.destroyed = false)
    (enabled : b.sendClosed = false) (l : Loans) (x : Name) :
    Owner.Mailbox.offer l b x =
      (Owner.TransferExit.send l b.env x q).bind (fun e => some {b with env := e}) := by
  rcases b with ⟨env,heap,d,c⟩
  change d = false at live
  change c = false at enabled
  subst d c
  rfl

private theorem take_eq {b : Owner.Mailbox.State q} (live : b.destroyed = false)
    (l : Loans) (x : Name) :
    Owner.Mailbox.take l b x =
      (Owner.TransferExit.send l b.env q x).bind (fun e => some {b with env := e}) := by
  rcases b with ⟨env,heap,d,c⟩
  change d = false at live
  subst d
  rfl

theorem post_eq (ok : a.Valid) (i : Nat) (l : Loans) (x : Name) :
    (ChannelScope.post a i l x).map payload = post a i l x := by
  by_cases can : canSend a.session.state a.session.frame i i = true
  · obtain ⟨slot,grant,_⟩ := ForkTree.Task.current can
    have mem := (ok.grants i).mpr ⟨slot,grant⟩
    have enabled : a.session.state.box.sendClosed = false := by
      apply Bool.eq_false_iff.mpr
      intro closed
      simp [(ChannelScope.last_sender ok).mp closed] at mem
    cases step : Owner.TransferExit.send l a.session.state.box.env x q <;>
      by_cases give : canGive a.session.state a.session.frame i x = true <;>
      by_cases recv : a.receiver = some 1 <;>
      simp [ChannelScope.post, post, ForkTree.Task.Session.send, ForkTree.Task.trySend,
        Owner.Senders.trySend, Owner.Mailbox.tryOffer, offer_eq ok.live enabled,
        can, grant, give, mem, recv, move, payload, data, step]
  · simp [ChannelScope.post, post, ForkTree.Task.Session.send, ForkTree.Task.trySend, can]

theorem receive_eq (ok : a.Valid) (i : Nat) (l : Loans) (x : Name) :
    (ChannelScope.take a i l x).map payload = take a i l x := by
  by_cases recv : a.receiver = some i
  · by_cases leaf : a.session.frame.leaf i = true
    · cases step : Owner.TransferExit.send l a.session.state.box.env q x with
      | none => simp [ChannelScope.take, take, ForkTree.Task.receive, recv, leaf, take_eq ok.live,
          step, move, payload, data]
      | some e =>
        obtain ⟨_,_,⟨s,src⟩,dst,rfl⟩ := Owner.TransferExit.send_iff.mp step
        have ne : x ≠ q := by grind
        simp [ChannelScope.take, take, ForkTree.Task.receive, recv, leaf, take_eq ok.live,
          step, move, payload, data, ForkTree.Task.identityAt, Owner.transfer, Owner.swap, ne, src]
    · simp [ChannelScope.take, take, ForkTree.Task.receive, recv, leaf]
  · simp [ChannelScope.take, take, recv]

private theorem destroy_eq {b : Owner.Mailbox.State q} (live : b.destroyed = false)
    (l : Loans) :
    (Owner.Mailbox.destroy l b).map data =
      if l.available q then Owner.evalWith Heap.step b.env b.heap (Owner.cleanup b.env [q])
      else none := by
  rcases b with ⟨env,heap,d,c⟩
  change d = false at live
  subst d
  let leave := (Owner.TransferExit.finish l env q).bind fun ops =>
    (Owner.evalWith Heap.step env heap ops).bind fun p =>
      some (⟨p.1,p.2,false,c⟩ : Owner.Mailbox.State q)
  change (leave.bind fun next => some {next with destroyed := true}).map data = _
  cases h : l.available q <;> cases ran : Owner.evalWith Heap.step env heap (Owner.cleanup env [q]) <;>
    simp [leave, Owner.TransferExit.finish, h, ran, data]

theorem finish_eq (ok : a.Valid) (i : Nat) (l : Loans) :
    (ChannelScope.join a i l).map data = finish a i l := by
  unfold ChannelScope.join finish
  split <;> simp [destroy_eq ok.live, payload, data] <;> grind

-- Mailbox.poll 是队列层的查询。任务是否持有接收端仍由外层 take 判断。
def poll (a : Running q) (l : Loans) (x : Name) : Option (Owner.Mailbox.Status × Payload) :=
  let p := payload a
  if p.1 q = none then some (if a.workers = [] then .eof else .pending, p)
  else (move l p q x).map fun out => (.received,out)

theorem poll_eq (ok : a.Valid) (l : Loans) (x : Name) :
    (Owner.Mailbox.poll l a.session.state.box x).map (fun p => (p.1,data p.2)) =
      poll a l x := by
  cases step : Owner.TransferExit.send l a.session.state.box.env q x <;>
    by_cases vacant : a.session.state.box.env q = none <;>
    simp [Owner.Mailbox.poll, poll, payload, data, ok.live, vacant, ChannelScope.last_sender ok,
      take_eq ok.live, move, step]

-- 同名接收让载荷表和堆完全复原。原生产者是否还能发送必须再看任务权限。
theorem same_name {b c : Running q} {i x : Nat} {l : Loans} (ok : a.Valid)
    (sent : ChannelScope.post a i l x = some b)
    (received : ChannelScope.take b 1 l x = some c) : payload c = payload a := by
  have first := (post_eq ok i l x).symm
  have next := (receive_eq (ChannelScope.posted ok sent).1 1 l x).symm
  rw [sent, Option.map_some] at first
  rw [received, Option.map_some] at next
  unfold post at first
  unfold take at next
  dsimp only at first
  split at first <;> try contradiction
  split at next <;> try contradiction
  obtain ⟨e,push,eq⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨f,pop,eq'⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,⟨_,src⟩,dst,rfl⟩ := Owner.TransferExit.send_iff.mp push
  obtain ⟨_,_,_,_,rfl⟩ := Owner.TransferExit.send_iff.mp pop
  have ne : x ≠ q := by grind
  have before : payload b = _ := (Option.some.inj eq).symm
  have after : payload c = _ := (Option.some.inj eq').symm
  rw [after, before]
  apply Prod.ext
  · funext z
    simp only [Owner.transfer, Owner.swap]
    grind
  · rfl

end SHITalgebra.ChannelMoves
