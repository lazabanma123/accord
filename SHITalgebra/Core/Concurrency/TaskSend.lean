import SHITalgebra.Core.Concurrency.ForkTree

/-! 发送端和消息属于两个名字空间。两份权限必须落在同一棵树的同一叶子。
分叉计划和当前任务号由调度方给出。载荷按整槽移动，不允许通过借用名发送。 -/
namespace SHITalgebra.ForkTree.Task

open Owner (Name Env)
open Owner.Senders (State)
open Storage.Reactive (Rights)

inductive Route where
  | leaf
  | fork (senders payloads : Cut) (parent child : Route)

def Route.project (pick : Cut → Cut → Cut) : Route → Plan
  | .leaf => .leaf
  | .fork a b l r => .fork (pick a b) (l.project pick) (r.project pick)

-- 记录分叉时的身份，不复制载荷内容。一个名字交出后，其他名字的路由仍有效。
abbrev Ids := Name → Option (Slot × Nat)

def identityAt (e : Env) (h : Heap) (x : Name) : Option (Slot × Nat) :=
  (e x).map fun slot => (slot,h.epoch slot)

structure Frame (q : Name) where
  route : Route
  senders : Ids
  payloads : Ids
  received : Name → Option (Nat × Slot × Nat) := fun _ => none

variable {q i j : Nat} {s t : State q} {x y : Name} {f : Frame q} {l : Owner.Borrow.Loans}

def fork (s : State q) (route : Route) : Frame q :=
  { route, senders := identityAt s.grants.env s.grants.heap,
    payloads := fun y => if y = q then none else identityAt s.box.env s.box.heap y }

def owns (ids : Ids) (plan : Plan) (i : Nat) (e : Env) (h : Heap) (x : Name) : Bool :=
  let rights : Rights := fun z => (ids z).map fun _ => .excl
  exclusive rights plan i x && (ids x).isSome && ids x == identityAt e h x

def canSend (s : State q) (f : Frame q) (i : Nat) (x : Name) : Bool :=
  owns f.senders (f.route.project fun a _ => a) i s.grants.env s.grants.heap x

def Frame.payloadRoot (f : Frame q) : Rights := fun z => (f.payloads z).map fun _ => .excl

def Frame.payloadPlan (f : Frame q) := f.route.project fun _ b => b

def Frame.initialRight (f : Frame q) (i : Nat) (y : Name) : Option Owner.Borrow.Mode := do
  let out ← views f.payloadRoot f.payloadPlan
  let v ← out[i]?
  v y

-- 当前绑定优先。即使消息以原名返回同一槽，也只给新的接收任务。
def payloadRight (s : State q) (f : Frame q) (i : Nat) (y : Name) :
    Option Owner.Borrow.Mode :=
  if y = q then none else
  match identityAt s.box.env s.box.heap y with
  | none => none
  | some id =>
    match f.received y with
    | some binding => if binding = (i,id) then some .excl else none
    | none => if f.payloads y = some id then f.initialRight i y else none

def canGive (s : State q) (f : Frame q) (i : Nat) (y : Name) : Bool :=
  payloadRight s f i y == some .excl

def trySend (s : State q) (f : Frame q) (i : Nat) (l : Owner.Borrow.Loans) (x y : Name) :=
  if canSend s f i x && canGive s f i y then Owner.Senders.trySend s l x y else (false,s)

theorem owns_unique {ids : Ids} {plan : Plan} {e : Env} {h : Heap}
    (a : owns ids plan i e h x = true) (b : owns ids plan j e h x = true) : i = j := by
  simp only [owns,Bool.and_eq_true] at a b
  exact unique a.1.1 b.1.1

theorem current {ids : Ids} {plan : Plan} {e : Env} {h : Heap}
    (a : owns ids plan i e h x = true) :
    ∃ slot, e x = some slot ∧ ids x = some (slot,h.epoch slot) := by
  cases bound : e x <;> simp [owns,identityAt,bound] at a ⊢
  · simp [a.2] at a
  · exact a.2

theorem initial_excl : f.initialRight i y = some .excl ↔
    exclusive f.payloadRoot f.payloadPlan i y = true := by
  cases h : views f.payloadRoot f.payloadPlan with
  | none => simp [Frame.initialRight,exclusive,h]
  | some out =>
    cases atI : out[i]? <;> simp [Frame.initialRight,exclusive,h,atI]

theorem give_unique (a : canGive s f i y = true) (b : canGive s f j y = true) : i = j := by
  cases id : identityAt s.box.env s.box.heap y <;> cases h : f.received y <;>
    simp [canGive,payloadRight,id,h] at a b
  · exact unique (initial_excl.mp a.2.2) (initial_excl.mp b.2.2)
  · grind

theorem accepted :
    trySend s f i l x y = (true,t) ↔
      canSend s f i x = true ∧ canGive s f i y = true ∧
      Owner.Senders.trySend s l x y = (true,t) := by
  unfold trySend
  split <;> simp_all

-- 即使两位任务分别有发送端和载荷，任何叶子也不能把这两份权限拼起来。
theorem separate (a : canSend s f i x = true) (b : canGive s f j y = true) (ne : i ≠ j)
    (actor : Nat) (loans : Owner.Borrow.Loans) :
    trySend s f actor loans x y = (false,s) := by
  unfold trySend
  split
  · rename_i allow
    obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp allow
    exact (ne ((owns_unique a left).trans (give_unique right b))).elim
  · rfl

-- 授权、借用或通道任一检查失败，整份状态不变。
theorem failed (h : (trySend s f i l x y).1 = false) :
    trySend s f i l x y = (false,s) := by
  unfold trySend at h ⊢
  split
  · rename_i allow
    rw [ite_eq_left allow] at h
    cases src : s.grants.env x <;> cases queued : Owner.Mailbox.offer l s.box y <;>
      simp [Owner.Senders.trySend,src,Owner.Mailbox.tryOffer,queued] at h ⊢
  · rfl

theorem borrowed (busy : l.available y = false) (s : State q) (f : Frame q)
    (i : Nat) (x : Name) : trySend s f i l x y = (false,s) := by
  have stop := Owner.Mailbox.rejected (b := s.box) (Or.inr (Or.inr busy))
  simp [trySend,Owner.Senders.trySend,stop]

-- 两种借用都不能交出所有权。根和借用名分别受约束。
theorem loan_blocked {m : Owner.Borrow.Mode} {inner : Owner.Borrow.Loans} {alias : Name}
    (entry : Owner.Borrow.enter l s.box.env m y alias = some inner)
    (f : Frame q) (i : Nat) (x : Name) :
    trySend s f i inner x (l.root y) = (false,s) ∧ trySend s f i inner x alias = (false,s) := by
  obtain ⟨_,_,closed,_⟩ := Owner.Borrow.access_granted entry
  constructor
  · apply borrowed
    simp [Owner.Borrow.Loans.available,closed]
  · apply borrowed
    rw [← (Owner.Borrow.enter_iff.mp entry).2.2.2.2]
    simp [Owner.Borrow.Loans.available,Owner.Borrow.Loans.extend,put]

theorem sent (ok : s.Valid) (owned : Owner.OwnOK s.box.env (SHITalgebra.project s.box.heap))
    (pass : trySend s f i l x y = (true,t)) :
    t.Valid ∧ t.grants = s.grants ∧ canSend t f i x = true ∧
    ∃ slot, s.box.env y = some slot ∧ t.box.env y = none ∧ t.box.env q = some slot ∧
      t.box.heap = s.box.heap ∧ Owner.OwnOK t.box.env (SHITalgebra.project t.box.heap) ∧
      (∀ z, t.box.env z = some slot → z = q) ∧
      (∀ j, canGive t f j y = false ∧ canGive t f j q = false) := by
  obtain ⟨a,b,raw⟩ := accepted.mp pass
  obtain ⟨valid,same,_,offered⟩ := Owner.Senders.sent ok raw
  obtain ⟨_,_,_,handoff,_⟩ := Owner.Mailbox.offered offered
  obtain ⟨_,_,⟨slot,bound⟩,_⟩ := Owner.TransferExit.send_iff.mp handoff
  obtain ⟨_,heap,after,gone,here,_,_,only⟩ := Owner.Mailbox.queued owned bound offered
  refine ⟨valid,same,by simpa [canSend,same] using a,slot,bound,gone,here,heap,after,only,?_⟩
  intro j
  simp [canGive,payloadRight,identityAt,gone]

end SHITalgebra.ForkTree.Task
