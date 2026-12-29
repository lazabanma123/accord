import SHITalgebra.Core.Storage.SplitPins

/-! 两个独占段各做一次字节访问。复用 Split.apply，读到的值按所属段
分别记录。记录只供证明观察，不能把两段最后一次读取共用一个寄存器。 -/
namespace SHITalgebra.Storage.SplitCommute

open Owner hiding check run
open Split (Event)

structure Observed where
  data : Nat → Nat := fun _ => 0
  left : List Nat := []
  right : List Nat := []

abbrev Tagged := Sum Event Event

def event : Tagged → Event
  | .inl p | .inr p => p

def step (o : Observed) (op : Tagged) : Observed :=
  let e := event op
  let b := Split.apply {data := o.data} e
  match e.action, op with
  | .read, .inl _ => {o with data := b.data, left := o.left ++ [b.acc]}
  | .read, .inr _ => {o with data := b.data, right := o.right ++ [b.acc]}
  | .write _, _ => {o with data := b.data}

def run (o : Observed) (ops : List Tagged) := ops.foldl step o

-- 擦除左右标记，任意有限轨迹的整个字节存储与原串行执行一致。
theorem project (o : Observed) (ops : List Tagged) (acc : Nat) :
    (run o ops).data = ((ops.map event).foldl Split.apply ⟨o.data,acc⟩).data := by
  induction ops generalizing o acc with
  | nil => rfl
  | cons e rest ih =>
    change (run (step o e) rest).data =
      ((rest.map event).foldl Split.apply (Split.apply ⟨o.data,acc⟩ (event e))).data
    rw [ih _ (Split.apply ⟨o.data,acc⟩ (event e)).acc]
    cases e with
    | inl p | inr p => cases p with
      | mk _ action => cases action <;> rfl

variable {p q : Event}

-- 只交换来自两侧的指令。两读同址时也可以交换。
def Independent (p q : Event) : Prop :=
  p.addr ≠ q.addr ∨ (p.action = .read ∧ q.action = .read)

theorem commute (safe : Independent p q) (o : Observed) :
    step (step o (.inl p)) (.inr q) = step (step o (.inr q)) (.inl p) := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := q
  cases u <;> cases v
  · rfl
  · simp [Independent] at safe
    simp [step,event,Split.apply,put,safe]
  · simp [Independent] at safe
    simp [step,event,Split.apply,put,Ne.symm safe]
  · simp [Independent] at safe
    simp [step,event,Split.apply]
    funext k
    unfold put
    grind

def sample (o : Observed) (e : Event) : List Nat :=
  match e.action with
  | .read => [o.data e.addr]
  | .write _ => []

-- 通过交换让每一侧分别先执行，证明两边实际看到的都是入口处的值。
theorem observations (safe : Independent p q) (o : Observed) :
    let last := step (step o (.inl p)) (.inr q)
    last.left = o.left ++ sample o p ∧ last.right = o.right ++ sample o q := by
  dsimp only
  constructor
  · cases hp : p.action <;> cases hq : q.action <;>
      simp [step,event,Split.apply,sample,hp,hq]
  · rw [commute safe]
    cases hp : p.action <;> cases hq : q.action <;>
      simp [step,event,Split.apply,sample,hp,hq]

-- 段归属由同一份有效的拆分环境给出。两个名字不同本身不足以证明地址不同。
theorem distinct {e : Split.Env} {x y : Name} (exclusive : Split.Exclusive e)
    (hp : Split.Can e x p.addr) (hq : Split.Can e y q.addr) (ne : x ≠ y) :
    p.addr ≠ q.addr := by
  intro same
  rw [same] at hp
  exact ne (exclusive hp hq)

theorem segments {e : Split.Env} {x y : Name} (exclusive : Split.Exclusive e)
    (hp : Split.Can e x p.addr) (hq : Split.Can e y q.addr) (ne : x ≠ y) (o : Observed) :
    step (step o (.inl p)) (.inr q) = step (step o (.inr q)) (.inl p) :=
  commute (.inl (distinct exclusive hp hq ne)) o

-- 共同的前缀可改变任意字节和观察记录。相邻交换后，任意相同后缀仍得到相同结果。
theorem adjacent (safe : Independent p q) (o : Observed) (before after : List Tagged) :
    run o (before ++ .inl p :: .inr q :: after) =
      run o (before ++ .inr q :: .inl p :: after) := by
  simp only [run,List.foldl_append,List.foldl_cons,commute safe]

-- 分配计划的任意前缀上，同一次拆分产生的两条事件都仍有原块支撑。
-- 交换所需的段名由第一层路由给出，同段的两个操作没有交换承诺。
theorem checked {env : Env} {f : ViewPins.Frame env} {st out : State} {root : Name}
    {ps : Split.Pieces} {body : SharedView.Code} {plan : Protection.Code}
    {events : List Event} {part : List Proposal}
    (cover : Covers st) (valid : Valid st) (ok : ViewPins.OK st f)
    (pass : SplitPins.check f st root ps body plan = some (events,out))
    (pre : part <+: Protection.erase plan) (hp : p ∈ events) (hq : q ∈ events) :
    ∃ s mid x y, env (f.owner.loans.root root) = some s ∧
      Storage.run st part = some mid ∧ mid.table.live s = true ∧ mid.block s = st.block s ∧
      mid.memory p.addr = some (st.block s).backing ∧
      mid.memory q.addr = some (st.block s).backing ∧
      Split.route (st.block s).base p.addr ps = some x ∧
      Split.route (st.block s).base q.addr ps = some y ∧
      (x ≠ y → ∀ o before after,
        run o (before ++ .inl p :: .inr q :: after) =
        run o (before ++ .inr q :: .inl p :: after)) := by
  obtain ⟨s,mid,inner,bind,ran,live,same,_,_,exclusive,paths⟩ :=
    SplitPins.sound cover valid ok pass pre
  obtain ⟨_,memP,_,x,left,_,routeP,_⟩ := paths p hp
  obtain ⟨_,memQ,_,y,right,_,routeQ,_⟩ := paths q hq
  exact ⟨s,mid,x,y,bind,ran,live,same,memP,memQ,routeP,routeQ,
    fun ne => adjacent (.inl (distinct exclusive left right ne))⟩

end SHITalgebra.Storage.SplitCommute
