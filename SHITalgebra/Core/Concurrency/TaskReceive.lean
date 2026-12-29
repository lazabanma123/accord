import SHITalgebra.Core.Concurrency.TaskSend

/-! 调度方选定一个已获准接收的叶子。接收成功时同时更新名字表与任务权限。
这里只处理取走消息，等待和结束仍由 Mailbox.poll 区分。 -/
namespace SHITalgebra.ForkTree.Task

open Owner (Name)
open Owner.Senders (State)

variable {q i : Nat} {s t : State q} {f g : Frame q} {l : Owner.Borrow.Loans} {y : Name}

-- 两份分叉计划都要有效，越界的任务号不能创造接收者。
def Frame.leaf (f : Frame q) (i : Nat) : Bool :=
  let p : Storage.Reactive.Rights := fun x => (f.senders x).map fun _ => .excl
  let senders := views p (f.route.project fun a _ => a)
  let payloads := views f.payloadRoot f.payloadPlan
  senders.any (fun xs => i < xs.length) && payloads.any (fun xs => i < xs.length)

def receive (s : State q) (f : Frame q) (i : Nat) (l : Owner.Borrow.Loans) (y : Name) :
    Option (State q × Frame q) :=
  if f.leaf i then do
    let box ← Owner.Mailbox.take l s.box y
    let id ← identityAt box.env box.heap y
    return ({s with box},{f with received := put f.received y (some (i,id))})
  else none

theorem received (ok : s.Valid) (owns : Owner.OwnOK s.box.env (SHITalgebra.project s.box.heap))
    (pass : receive s f i l y = some (t,g)) :
    t.Valid ∧ t.grants = s.grants ∧ t.box.heap = s.box.heap ∧ t.box.env q = none ∧
    s.box.env y = none ∧
    Owner.OwnOK t.box.env (SHITalgebra.project t.box.heap) ∧
    (∃ slot, s.box.env q = some slot ∧ t.box.env y = some slot ∧
      ∀ z, t.box.env z = some slot → z = y) ∧
    (∀ j, payloadRight t g j y = if j = i then some .excl else none) ∧
    (∀ j z, z ≠ y → payloadRight t g j z = payloadRight s f j z) ∧
    (∀ j x, canSend t g j x = canSend s f j x) := by
  cases leaf : f.leaf i <;> simp [receive,leaf,Option.bind_eq_some_iff] at pass
  obtain ⟨box,took,id,epoch,ident,rfl,rfl⟩ := pass
  obtain ⟨_,handoff,shape⟩ := Owner.Mailbox.taken took
  obtain ⟨_,_,⟨slot,full⟩,vacant,eq⟩ := Owner.TransferExit.send_iff.mp handoff
  have ne : y ≠ q := by rintro rfl; simp [full] at vacant
  obtain ⟨_,after,empty,here,_⟩ := Owner.TransferExit.moved owns full handoff
  have heap : box.heap = s.box.heap := by rw [shape]
  have flag : box.sendClosed = s.box.sendClosed := by rw [shape]
  have same := (Owner.move_spec owns full vacant).2.2.2.2
  rw [eq] at same
  refine ⟨⟨ok.1,flag.trans ok.2⟩,rfl,heap,empty,vacant,?_,⟨slot,full,here,fun z h => after.unique h here⟩,
    ?_,?_,fun _ _ => rfl⟩
  · change Owner.OwnOK box.env (SHITalgebra.project box.heap)
    rw [heap]
    exact after
  · intro j
    simp [payloadRight,ne,ident,put,eq_comm]
  · intro j z other
    by_cases privateName : z = q
    · simp [payloadRight,privateName]
    · simp [payloadRight,privateName,identityAt,heap,same z privateName other,put,other]
      rfl

theorem others (ok : s.Valid) (owns : Owner.OwnOK s.box.env (SHITalgebra.project s.box.heap))
    (pass : receive s f i l y = some (t,g)) (j : Nat) (other : j ≠ i) :
    payloadRight t g j = payloadRight s f j ∧ canSend t g j = canSend s f j := by
  obtain ⟨_,_,_,_,vacant,_,_,right,keep,senders⟩ := received ok owns pass
  refine ⟨?_,funext (senders j)⟩
  funext z
  by_cases same : z = y
  · subst z
    rw [right]
    simp [other,payloadRight,identityAt,vacant]
  · exact keep j z same

-- 即使发送和接收恰好使用同名，也只能由本次接收者继续转交。
theorem handoff {u : State q} {actor x z : Nat} {loans : Owner.Borrow.Loans}
    (ok : s.Valid) (owns : Owner.OwnOK s.box.env (SHITalgebra.project s.box.heap))
    (send : trySend s f actor l x z = (true,t))
    (take : receive t f i loans y = some (u,g)) :
    u.Valid ∧ u.grants = s.grants ∧ u.box.heap = s.box.heap ∧
    ∃ slot, s.box.env z = some slot ∧ t.box.env q = some slot ∧
      u.box.env y = some slot ∧ u.box.env q = none ∧
      (∀ name, u.box.env name = some slot → name = y) ∧
      (∀ j, canGive u g j y = true ↔ j = i) ∧
      (∀ j, j ≠ i → ∀ sender, trySend u g j loans sender y = (false,u)) := by
  obtain ⟨valid,grants,_,slot,before,_,queued,heap,after,_⟩ := sent ok owns send
  obtain ⟨done,same,kept,empty,_,_,⟨r,src,here,only⟩,right,_⟩ := received valid after take
  rw [queued] at src
  cases src
  refine ⟨done,same.trans grants,kept.trans heap,slot,before,queued,here,empty,only,?_,?_⟩
  · intro j
    by_cases eq : j = i <;> simp [canGive,right,eq]
  · intro j ne sender
    simp [trySend,canGive,right,ne]

-- 串接操作时让通道状态和当前任务视图一同流转。失败保留二者。
structure Session (q : Name) where
  state : State q
  frame : Frame q

def Session.send (a : Session q) (i : Nat) (l : Owner.Borrow.Loans) (x y : Name) :
    Bool × Session q :=
  let (ok,next) := trySend a.state a.frame i l x y
  (ok,{a with state := next})

def Session.take (a : Session q) (i : Nat) (l : Owner.Borrow.Loans) (y : Name) :
    Bool × Session q :=
  match receive a.state a.frame i l y with
  | none => (false,a)
  | some (next,frame) => (true,⟨next,frame⟩)

theorem take_failed {a : Session q} (h : (a.take i l y).1 = false) :
    a.take i l y = (false,a) := by
  cases ran : receive a.state a.frame i l y <;> simp [Session.take,ran] at h ⊢

end SHITalgebra.ForkTree.Task
