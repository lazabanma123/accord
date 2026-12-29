import SHITalgebra.Core.Concurrency.Mailbox

/-! 同一单槽通道的一组发送权限。权限使用独立的证明用堆，与消息数据分开。
初始持有人各有一份，之后只能转交或归还。所有交接点均已同步。 -/
namespace SHITalgebra.Owner.Senders

structure Grants where
  issued : List Slot
  env : Env
  heap : Heap

def Grants.active (g : Grants) : Bool := g.issued.any (project g.heap).live

structure Grants.Valid (g : Grants) : Prop where
  wf : NoFuture g.heap
  owns : OwnOK g.env (project g.heap)
  covers : ∀ x s, g.env x = some s → s ∈ g.issued

-- 只在初始化时使用名字作为权限号，移动后两者可不同。重复名字不增发。
def issue (xs : List Name) : Grants :=
  ⟨xs,fun x => if x ∈ xs then some x else none,
    {data := fun s => if s ∈ xs then some 0 else none}⟩

theorem initial (xs : List Name) : (issue xs).Valid := by
  constructor
  · simp [NoFuture,issue]
  · constructor
    · intro s
      simp [project,issue]
    · intro x y s a b
      simp [issue] at a b
      grind
  · intro x s a
    simp [issue] at a ⊢
    grind

theorem active_iff {g : Grants} (ok : g.Valid) :
    g.active = true ↔ ∃ x s, g.env x = some s := by
  rw [Grants.active,List.any_eq_true]
  constructor
  · rintro ⟨s,_,live⟩
    obtain ⟨x,held⟩ := (ok.owns.cover s).mp live
    exact ⟨x,s,held⟩
  · rintro ⟨x,s,held⟩
    exact ⟨s,ok.covers x s held,(ok.owns.cover s).mpr ⟨x,held⟩⟩

structure State (q : Name) where
  grants : Grants
  box : Mailbox.State q

variable {q x y : Name} {s : Slot} {b c : State q} {xs : List Name}

def State.Valid (b : State q) : Prop :=
  b.grants.Valid ∧ b.box.sendClosed = !b.grants.active

-- 只从未关闭且未销毁的通道建立初态。零份权限对应立即关闭发送端。
def start (ids : List Name) (box : Mailbox.State q) : Option (State q) :=
  if box.destroyed || box.sendClosed then none
  else some ⟨issue ids,if (issue ids).active then box else Mailbox.closeSend box⟩

theorem started {box : Mailbox.State q} (h : start xs box = some b) : b.Valid := by
  cases hd : box.destroyed <;> cases hc : box.sendClosed <;>
    simp [start,hd,hc] at h
  subst b
  exact ⟨initial xs,by cases (issue xs).active <;> simp [Mailbox.closeSend,hc]⟩

def move (b : State q) (x y : Name) : Option (State q) := do
  let e ← TransferExit.send {} b.grants.env x y
  return {b with grants := {b.grants with env := e}}

theorem moved (ok : b.Valid) (src : b.grants.env x = some s) (h : move b x y = some c) :
    c.Valid ∧ c.box = b.box ∧ c.grants.heap = b.grants.heap ∧
    c.grants.env x = none ∧ c.grants.env y = some s ∧ c.grants.active = b.grants.active := by
  obtain ⟨e,pass,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨_,owns,gone,here,_⟩ := TransferExit.moved ok.1.owns src pass
  refine ⟨⟨⟨ok.1.wf,owns,?_⟩,ok.2⟩,rfl,rfl,gone,here,rfl⟩
  intro z r bound
  obtain ⟨_,_,_,_,rfl⟩ := TransferExit.send_iff.mp pass
  exact ok.1.covers (swap x y z) r bound

-- sender 和 payload 属于两张表。出示发送权限不会消费该权限。
def trySend (b : State q) (l : Borrow.Loans) (sender payload : Name) : Bool × State q :=
  if (b.grants.env sender).isSome then
    let (sent,box) := Mailbox.tryOffer l b.box payload
    (sent,{b with box})
  else (false,b)

theorem denied (absent : b.grants.env x = none) (l : Borrow.Loans) (payload : Name) :
    trySend b l x payload = (false,b) := by simp [trySend,absent]

theorem sent {l : Borrow.Loans} (ok : b.Valid) (h : trySend b l x y = (true,c)) :
    c.Valid ∧ c.grants = b.grants ∧ (∃ r, b.grants.env x = some r) ∧
    Mailbox.offer l b.box y = some c.box := by
  cases hx : b.grants.env x <;> cases ha : Mailbox.offer l b.box y <;>
    simp [trySend,hx,Mailbox.tryOffer,ha] at h
  subst c
  obtain ⟨_,_,e,_,eq⟩ := Mailbox.offered ha
  exact ⟨⟨ok.1,by simp [eq,ok.2]⟩,rfl,⟨_,rfl⟩,rfl⟩

def leave (b : State q) (xs : List Name) : Option (State q) := do
  let g := b.grants
  let (env,heap) ← evalWith Heap.step g.env g.heap (cleanup g.env xs)
  let next := {g with env,heap}
  return ⟨next,if next.active then b.box else Mailbox.closeSend b.box⟩

-- 退出任意一批作用域。是否关闭只取决于仍有无持有人，不依赖退出次数。
theorem scope (ok : b.Valid) (xs : List Name) :
    ∃ c, leave b xs = some c ∧ c.Valid ∧
      Exit xs b.grants.env b.grants.heap c.grants.env c.grants.heap ∧
      c.box = (if c.grants.active then b.box else Mailbox.closeSend b.box) ∧
      (c.box.sendClosed = true ↔ ∀ x s, b.grants.env x = some s → x ∈ xs) := by
  obtain ⟨e,k,_,ran,spec,owns,wf⟩ := cleanup_spec xs ok.1.wf ok.1.owns
  let g : Grants := {b.grants with env := e, heap := k}
  have remains (x s : Nat) : g.env x = some s ↔ x ∉ xs ∧ b.grants.env x = some s := by
    simp [g,spec.names]
  have valid : g.Valid :=
    ⟨wf,owns,fun x s h => ok.1.covers x s ((remains x s).mp h).2⟩
  let next := if g.active then b.box else Mailbox.closeSend b.box
  have flag : next.sendClosed = !g.active := by
    cases hg : g.active with
    | false => simp [next,hg,Mailbox.closeSend]
    | true =>
      obtain ⟨x,s,held⟩ := (active_iff valid).mp hg
      have was := (active_iff ok.1).mpr ⟨x,s,((remains x s).mp held).2⟩
      simp [next,hg,ok.2,was]
  refine ⟨⟨g,next⟩,by simp [leave,ran,g,next],⟨valid,flag⟩,spec,rfl,?_⟩
  change next.sendClosed = true ↔ _
  rw [flag,Bool.not_eq_true']
  constructor
  · intro off x s held
    apply Classical.byContradiction
    intro absent
    have on := (active_iff valid).mpr ⟨x,s,(remains x s).mpr ⟨absent,held⟩⟩
    simp [on] at off
  · intro all
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨x,s,held⟩ := (active_iff valid).mp on
    exact ((remains x s).mp held).1 (all x s ((remains x s).mp held).2)

-- 发送权限全部退出且空槽时才报告 EOF。销毁后的访问单独拒绝。
theorem eof_after (ok : b.Valid) (done : leave b xs = some c)
    (l : Borrow.Loans) (y : Name) :
    Mailbox.poll l c.box y = some (.eof,c.box) ↔
      b.box.destroyed = false ∧ b.box.env q = none ∧
      ∀ x s, b.grants.env x = some s → x ∈ xs := by
  obtain ⟨next,ran,_,_,box,closed⟩ := scope ok xs
  rw [done] at ran
  cases ran
  rw [Mailbox.eof_iff,closed]
  split at box <;> simp [box,Mailbox.closeSend]

-- 最后一批权限退出后，未取走的消息交给原有单槽定理处理。
theorem drain_last {l : Borrow.Loans} (ok : b.Valid) (done : leave b xs = some c)
    (all : ∀ x r, b.grants.env x = some r → x ∈ xs)
    (wf : NoFuture b.box.heap) (owns : OwnOK b.box.env (project b.box.heap))
    (live : b.box.destroyed = false) (full : b.box.env q = some s)
    (ready : l.available q = true) (dest : l.available y = true) (vacant : b.box.env y = none) :
    ∃ r last : Mailbox.State q,
      Mailbox.poll l c.box y = some (.received,r) ∧ r.env y = some s ∧
      r.heap = b.box.heap ∧ (∀ z, Mailbox.poll l r z = some (.eof,r)) ∧
      Mailbox.destroy l r = some {r with destroyed := true} ∧
      Mailbox.exitReceiver l {r with destroyed := true} y = some last ∧
      Mailbox.destroy l c.box = some last ∧ last.heap.data s = none ∧
      last.heap.epoch s = b.box.heap.epoch s + 1 := by
  obtain ⟨next,ran,valid,_,box,closed⟩ := scope ok xs
  rw [done] at ran
  cases ran
  have off := closed.mpr all
  rw [valid.2,Bool.not_eq_true'] at off
  rw [box,off]
  obtain ⟨r,last,took,here,heap,endOfStream,clear,exit,drop,gone,epoch,_⟩ :=
    Mailbox.last_message wf owns live full ready dest vacant
  exact ⟨r,last,took,here,heap,fun z => (endOfStream z).1,clear,exit,drop,gone,epoch⟩

end SHITalgebra.Owner.Senders
