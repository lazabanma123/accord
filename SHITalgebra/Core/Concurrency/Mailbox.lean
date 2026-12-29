import SHITalgebra.Core.Concurrency.TransferExit

/-! 单槽通道。每一步已经同步，q 是通道私有的所有者名。
销毁指丢弃尚未取走的消息，区别于仅停止发送但允许继续接收。 -/
namespace SHITalgebra.Owner.Mailbox

open Borrow (Loans)
open TransferExit (send finish)

structure State (q : Name) where
  env : Env
  heap : Heap
  destroyed : Bool := false
  sendClosed : Bool := false

variable {q x y : Name} {s : Slot} {l : Loans} {b c : State q}

private def handoff (l : Loans) (b : State q) (src dst : Name) : Option (State q) := do
  guard (!b.destroyed)
  let e ← send l b.env src dst
  return {b with env := e}

-- 单一发送权限。关闭只撤销这项权限，保留已经入槽的消息。
def closeSend (b : State q) : State q := {b with sendClosed := true}

def offer (l : Loans) (b : State q) (x : Name) :=
  if b.sendClosed then none else handoff l b x q
def take (l : Loans) (b : State q) (y : Name) := handoff l b q y

inductive Status where
  | pending | received | eof
  deriving Repr, DecidableEq

-- 空槽才区分暂时无消息和发送结束。已销毁或无法交接均拒绝操作。
def poll (l : Loans) (b : State q) (y : Name) : Option (Status × State q) :=
  if b.destroyed then none
  else if b.env q = none then some (if b.sendClosed then .eof else .pending,b)
  else (take l b y).map fun next => (.received,next)

-- 失败不交出资源，发送方仍可重试或在自己的作用域退出时清理。
def tryOffer (l : Loans) (b : State q) (x : Name) : Bool × State q :=
  match offer l b x with
  | none => (false,b)
  | some next => (true,next)

private def leave (l : Loans) (b : State q) (x : Name) : Option (State q) := do
  let ops ← finish l b.env x
  let (env,heap) ← evalWith Heap.step b.env b.heap ops
  return {b with env,heap}

def destroy (l : Loans) (b : State q) : Option (State q) := do
  guard (!b.destroyed)
  let next ← leave l b q
  return {next with destroyed := true}

def exitReceiver (l : Loans) (b : State q) (y : Name) : Option (State q) := do
  guard (y != q)
  leave l b y

theorem taken (h : take l b y = some c) :
    b.destroyed = false ∧ send l b.env q y = some c.env ∧ c = {b with env := c.env} := by
  cases live : b.destroyed <;> simp [take,handoff,guard,live,Option.bind_eq_some_iff] at h
  obtain ⟨e,pass,rfl⟩ := h
  exact ⟨rfl,pass,rfl⟩

theorem offered (h : offer l b x = some c) :
    b.destroyed = false ∧ b.sendClosed = false ∧
    ∃ e, send l b.env x q = some e ∧ c = {b with env := e} := by
  cases closed : b.sendClosed <;> simp only [offer,closed] at h
  case true => contradiction
  cases live : b.destroyed <;> simp [handoff,guard,live,Option.bind_eq_some_iff] at h
  obtain ⟨e,pass,rfl⟩ := h
  exact ⟨rfl,rfl,e,pass,by simp [closed]⟩

theorem queued (ok : OwnOK b.env (project b.heap)) (src : b.env x = some s)
    (sent : offer l b x = some c) :
    c.destroyed = false ∧ c.heap = b.heap ∧ OwnOK c.env (project c.heap) ∧
    c.env x = none ∧ c.env q = some s ∧ l.available q = true ∧
    finish l c.env x = some [] ∧ ∀ z, c.env z = some s → z = q := by
  obtain ⟨live,_,e,pass,rfl⟩ := offered sent
  obtain ⟨_,owns,gone,here,skip,_⟩ := TransferExit.moved ok src pass
  exact ⟨live,rfl,owns,gone,here,(TransferExit.send_iff.mp pass).2.1,skip,
    fun _ bound => owns.unique bound here⟩

theorem rejected (stop : b.destroyed = true ∨ b.env q ≠ none ∨ l.available x = false) :
    tryOffer l b x = (false,b) := by
  unfold tryOffer
  cases h : offer l b x with
  | none => rfl
  | some next =>
    obtain ⟨live,_,_,pass,_⟩ := offered h
    obtain ⟨ready,_,_,vacant,_⟩ := TransferExit.send_iff.mp pass
    simp [ready,vacant,live] at stop

-- 接收端退出后，通道仍可能持有最后一条消息。销毁只清理私有槽。
theorem destroy_cleanup (wf : NoFuture b.heap) (ok : OwnOK b.env (project b.heap))
    (live : b.destroyed = false) (ready : l.available q = true) :
    ∃ last, destroy l b = some last ∧ last.destroyed = true ∧
      Exit [q] b.env b.heap last.env last.heap ∧
      OwnOK last.env (project last.heap) ∧ NoFuture last.heap := by
  obtain ⟨e,k,_,ran,spec,owns,safe⟩ := cleanup_spec [q] wf ok
  refine ⟨⟨e,k,true,b.sendClosed⟩,?_,rfl,spec,owns,safe⟩
  simp [destroy,guard,live,leave,finish,ready,ran]

theorem sealed (stop : b.destroyed = true) (x : Name) (l : Loans) :
    offer l b x = none ∧ take l b x = none ∧ destroy l b = none := by
  simp [offer,take,handoff,destroy,guard,stop]

theorem drained (live : b.destroyed = false) (vacant : b.env q = none)
    (ready : l.available q = true) :
    take l b y = none ∧ destroy l b = some {b with destroyed := true} := by
  simp [take,handoff,guard,live,send,Borrow.authorize,ready,resolve,vacant,destroy,leave,
    finish,cleanup,evalWith,lower,execute]
  split <;> simp [vacant]

-- 消息仍在通道内且有未结束的借用，不能接收或销毁。
theorem held (busy : l.available q = false) (y : Name) :
    take l b y = none ∧ destroy l b = none := by
  cases live : b.destroyed <;>
    simp [take,handoff,send,Borrow.authorize,destroy,leave,finish,busy,live]

-- 两个名字交接后，清理新名等于直接清理旧名。堆中的值不参与分派。
private theorem erase_move {e : Env} (vacant : e y = none) :
    put (transfer e q y) y none = put e q none := by
  funext z
  by_cases h : z = y
  · subst z
    simp [put,vacant]
  · by_cases k : z = q <;> simp [put,transfer,swap,h,k,vacant]

-- 比较两条完整清理路径。接收后立即退出，期间没有额外载荷操作。
theorem receive_or_discard (wf : NoFuture b.heap) (ok : OwnOK b.env (project b.heap))
    (live : b.destroyed = false) (full : b.env q = some s) (ready : l.available q = true)
    (dst : l.available y = true) (vacant : b.env y = none) :
    ∃ received last : State q,
      take l b y = some received ∧ received.env y = some s ∧ received.env q = none ∧
      received.heap = b.heap ∧ take l received y = none ∧
      destroy l received = some {received with destroyed := true} ∧
      exitReceiver l {received with destroyed := true} y = some last ∧
      destroy l b = some last ∧ last.destroyed = true ∧
      last.heap.data s = none ∧ last.heap.epoch s = b.heap.epoch s + 1 ∧
      OwnOK last.env (project last.heap) ∧ NoFuture last.heap := by
  have ne : y ≠ q := by rintro rfl; simp [full] at vacant
  let r : State q := {b with env := transfer b.env q y}
  have pass : send l b.env q y = some r.env :=
    TransferExit.send_iff.mpr ⟨ready,dst,⟨s,full⟩,vacant,rfl⟩
  obtain ⟨_,_,gone,here,_,emit,_⟩ := TransferExit.moved ok full pass
  obtain ⟨emptyTake,emptyDrop⟩ := drained (b := r) (y := y) live gone ready
  obtain ⟨e,k,_,ran,exit,owns,safe⟩ := cleanup_spec [q] wf ok
  obtain ⟨dead,epoch⟩ := exit.freed s ⟨q,by simp,full⟩
  refine ⟨r,⟨e,k,true,b.sendClosed⟩,?_,here,gone,rfl,emptyTake,emptyDrop,?_,?_,
    rfl,dead,epoch,owns,safe⟩
  · simp [take,handoff,guard,live,pass,r]
  · have same : evalWith Heap.step r.env b.heap [.free y] = some (e,k) := by
      simp only [cleanup,full,evalWith,lower,resolve] at ran
      simp only [evalWith,lower,resolve,here]
      rw [erase_move (q := q) vacant]
      exact ran
    simp [exitReceiver,guard,ne,leave,emit,show r.heap = b.heap from rfl,same]
    rfl
  · simp [destroy,guard,live,leave,finish,ready,ran]

theorem close_only (b : State q) (l : Loans) (x : Name) :
    closeSend (closeSend b) = closeSend b ∧ (closeSend b).env = b.env ∧
    (closeSend b).heap = b.heap ∧ (closeSend b).destroyed = b.destroyed ∧
    tryOffer l (closeSend b) x = (false,closeSend b) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- 关闭与接收的先后不影响交接是否成功，也不改变接收方最终取得的资源。
theorem close_take (b : State q) (l : Loans) (y : Name) :
    take l (closeSend b) y = (take l b y).map closeSend := by
  cases hd : b.destroyed with
  | true => simp [take,handoff,guard,closeSend,hd]; rfl
  | false => cases hs : send l b.env q y <;> simp [take,handoff,guard,closeSend,hd,hs]

theorem eof_iff : poll l b y = some (.eof,c) ↔
    b.destroyed = false ∧ b.env q = none ∧ b.sendClosed = true ∧ b = c := by
  cases hd : b.destroyed <;> cases he : b.env q <;> cases hs : b.sendClosed <;>
    simp [poll,hd,he,hs,Option.map_eq_some_iff]

-- 非空且被借用时不能把暂时无法接收误认成结束。
theorem close_held (full : b.env q = some s) (busy : l.available q = false) (y : Name) :
    poll l (closeSend b) y = none ∧ destroy l (closeSend b) = none := by
  obtain ⟨deny,keep⟩ := held (b := closeSend b) busy y
  exact ⟨by simp [poll,show (closeSend b).env q = some s from full,deny],keep⟩

-- 取出最后一条后才能看到 EOF，发送权仍未恢复。沿用原有的两条清理路径。
theorem last_message (wf : NoFuture b.heap) (ok : OwnOK b.env (project b.heap))
    (live : b.destroyed = false) (full : b.env q = some s) (ready : l.available q = true)
    (dst : l.available y = true) (vacant : b.env y = none) :
    ∃ r last : State q,
      poll l (closeSend b) y = some (.received,r) ∧ r.env y = some s ∧ r.heap = b.heap ∧
      (∀ z, poll l r z = some (.eof,r) ∧ tryOffer l r z = (false,r)) ∧
      destroy l r = some {r with destroyed := true} ∧
      exitReceiver l {r with destroyed := true} y = some last ∧
      destroy l (closeSend b) = some last ∧ last.heap.data s = none ∧
      last.heap.epoch s = b.heap.epoch s + 1 ∧ OwnOK last.env (project last.heap) ∧
      NoFuture last.heap := by
  obtain ⟨r,last,took,here,empty,heap,_,clear,exit,drop,_,gone,epoch,owns,safe⟩ :=
    receive_or_discard (b := closeSend b) wf ok live full ready dst vacant
  have flags : r.destroyed = false ∧ r.sendClosed = true := by
    simp [take,handoff,guard,closeSend,live,Option.bind_eq_some_iff] at took
    obtain ⟨_,_,rfl⟩ := took
    exact ⟨rfl,rfl⟩
  refine ⟨r,last,?_,here,heap,?_,clear,exit,drop,gone,epoch,owns,safe⟩
  · simp [poll,show (closeSend b).destroyed = false from live,
      show (closeSend b).env q = some s from full,took]
  · intro z
    exact ⟨eof_iff.mpr ⟨flags.1,empty,flags.2,rfl⟩,by simp [tryOffer,offer,flags.2]⟩

end SHITalgebra.Owner.Mailbox
