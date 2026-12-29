import SHITalgebra.Core.Storage.LoanJoin

/-! 整槽词法借用在进入时解析根绑定。只在检查期间保存有限列表，
同槽转借可重复出现。独立视图不一定有借用名，另行合入。 -/
namespace SHITalgebra.Storage.LoanPins

open Owner hiding check run
open Borrow (Loans Mode)

-- 尚未开放给所有者的根必须有绑定，且受保护槽恰好来自这些绑定。
structure Frame (env : Env) where
  loans : Loans
  pins : List Slot
  bound : ∀ r, (loans.gate r).openOwner = false → ∃ s, env r = some s
  exactPins : ∀ s, s ∈ pins ↔ ∃ r, (loans.gate r).openOwner = false ∧ env r = some s

def start (env : Env) : Frame env :=
  ⟨{}, [], by simp [Borrow.Gate.openOwner], by simp [Borrow.Gate.openOwner]⟩

variable {env next : Env} {f g : Frame env} {x y r : Name} {m : Mode}
  {l : Loans} {s : Slot}

theorem closed_iff (entered : Borrow.enter f.loans env m x y = some l) :
    (l.gate r).openOwner = false ↔
      r = f.loans.root x ∨ (f.loans.gate r).openOwner = false := by
  by_cases eq : r = f.loans.root x
  · subst r
    simp [(Borrow.access_granted entered).2.2.1]
  obtain ⟨_,_,_,_,rfl⟩ := Borrow.enter_iff.mp entered
  simp [Loans.extend,put,eq]

private def push (entered : Borrow.enter f.loans env m x y = some l)
    (found : env (f.loans.root x) = some s) : Frame env where
  loans := l
  pins := s :: f.pins
  bound := by
    intro r closed
    rcases (closed_iff entered).mp closed with eq | old
    · exact ⟨s,eq.symm ▸ found⟩
    · exact f.bound r old
  exactPins := by
    intro t
    rw [List.mem_cons,f.exactPins]
    constructor
    · rintro (rfl | ⟨r,closed,slot⟩)
      · exact ⟨_,(closed_iff entered).mpr (.inl rfl),found⟩
      · exact ⟨r,(closed_iff entered).mpr (.inr closed),slot⟩
    · rintro ⟨r,closed,slot⟩
      rcases (closed_iff entered).mp closed with eq | old
      · rw [eq,found] at slot
        exact .inl (Option.some.inj slot).symm
      · exact .inr ⟨r,old,slot⟩

def enter (f : Frame env) (m : Mode) (x y : Name) : Option (Frame env) :=
  match h : Borrow.enter f.loans env m x y with
  | none => none
  | some _ =>
    match e : env (f.loans.root x) with
    | none => none
    | some _ => some (push h e)

theorem entered (ok : enter f m x y = some g) :
    Borrow.enter f.loans env m x y = some g.loans ∧
    ∃ s, env (f.loans.root x) = some s ∧ g.pins = s :: f.pins := by
  unfold enter at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      exact ⟨by assumption,_,by assumption,rfl⟩

theorem complete (ok : Borrow.enter f.loans env m x y = some l) :
    ∃ g, enter f m x y = some g ∧ g.loans = l := by
  obtain ⟨s,found⟩ := (Borrow.enter_iff.mp ok).1
  unfold enter
  split
  · grind
  · split
    · grind
    · exact ⟨_,rfl,by simp only [push]; grind⟩

variable {body : Borrow.Code} {ops : List Instr} {t u : Table}

-- 即使子块移动了其他资源，父层所有借出根的绑定保持不变。
theorem stable (compiled : Borrow.compile f.loans env body = some (next,ops))
    (typed : evalWith Table.step env t ops = some (next,u))
    (closed : (f.loans.gate r).openOwner = false) : next r = env r := by
  apply (frame_effect typed).1
  intro mem
  obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp mem
  have safe := Borrow.protected_ops (r := r) compiled (by simp [Loans.available,closed]) i hi
  cases i <;> simp [touched,Borrow.Protect] at safe hit <;> grind

-- 在父层编译整个借用块，随后用实际出口环境继续。证明参数在执行时擦除。
def resume (f : Frame env) (compiled : Borrow.compile f.loans env body = some (next,ops))
    (typed : evalWith Table.step env t ops = some (next,u)) : Frame next where
  loans := f.loans
  pins := f.pins
  bound := by
    intro r closed
    rw [stable compiled typed closed]
    exact f.bound r closed
  exactPins := by
    intro s
    rw [f.exactPins]
    exact exists_congr fun r => and_congr_right fun h => by rw [stable compiled typed h]

variable {views : List Slot} {st out : State} {c : Protection.Code}
  {names : SharedScope.View} {i : Nat} {plans : List Protection.Code}

def context (f : Frame env) (views : List Slot) (names : SharedScope.View) :
    WriteJoin.Context := ⟨f.loans,f.pins ++ views,names⟩

theorem active_iff :
    s ∈ (context f views names).active ↔
      (∃ r, (f.loans.gate r).openOwner = false ∧ env r = some s) ∨ s ∈ views := by
  simp only [context,List.mem_append,f.exactPins]

def check (f : Frame env) (views : List Slot) (st : State) (c : Protection.Code) :=
  Protection.check (f.pins ++ views) st c

-- 每次词法进入与旧检查器显式加一层 scope 完全一致，包括失败情况。
theorem scope (ok : enter f m x y = some g) (found : env (f.loans.root x) = some s) :
    check g views st c = check f views st (.scope s c) := by
  obtain ⟨_,_,slot,pins⟩ := entered ok
  rw [found] at slot
  cases slot
  simp only [check,pins,List.cons_append,Protection.check]

-- 任意层同根转借都无需多加限制。退回外层也不能解开外层或独立视图的保护。
theorem already_held (ok : enter f m x y = some g)
    (found : env (f.loans.root x) = some s) (held : s ∈ f.pins ∨ s ∈ views) :
    check g views st c = some out ↔ check f views st c = some out := by
  rw [scope ok found]
  unfold check
  rw [Protection.check]
  apply Protection.same_set
  intro a
  simp only [List.mem_cons,List.mem_append]
  grind

theorem retained (pass : check f views st c = some out)
    {part : List Proposal} (pre : part <+: Protection.erase c)
    (cover : Covers st) (valid : Valid st) :
    ∃ mid, run st part = some mid ∧ Valid mid ∧ Impact.Held views st.block mid ∧
      ∀ r, (f.loans.gate r).openOwner = false →
        ∃ s, env r = some s ∧ mid.table.live s = true ∧ mid.block s = st.block s ∧
          (st.block s).valid mid.memory := by
  obtain ⟨mid,ran,safe,kept⟩ := Protection.all_prefix cover valid pass pre
  refine ⟨mid,ran,safe,fun a ha => kept a (List.mem_append_right _ ha),?_⟩
  intro r closed
  obtain ⟨a,bound⟩ := f.bound r closed
  exact ⟨a,bound,kept a (List.mem_append_left _ ((f.exactPins a).mpr ⟨r,closed,bound⟩))⟩

-- 接入已有的独占写入检查。调用者给出独立视图和候选，词法保护由 Frame 提供。
def prepare (st : State) (f : Frame env) (views : List Slot) (names : SharedScope.View)
    (r x : Name) (s : Slot) (i : Nat) (plans : List Protection.Code) : Option (Frame env) :=
  if env r = some s ∧
      WriteJoin.allow st (context f views names) r s i (plans.map (.scope s)) = true then
    enter f .excl r x
  else none

theorem prepare_iff :
    prepare st f views names r x s i plans = some g ↔
      LoanJoin.prepare st (context f views names) env r x s i plans = some g.loans ∧
      enter f .excl r x = some g := by
  unfold prepare LoanJoin.prepare
  split
  · exact ⟨fun h => ⟨(entered h).1,h⟩,And.right⟩
  · simp

theorem prepare_exact :
    (prepare st f views names r x s i plans).map Frame.loans =
      LoanJoin.prepare st (context f views names) env r x s i plans := by
  unfold prepare LoanJoin.prepare
  split
  · change (enter f .excl r x).map Frame.loans = Borrow.enter f.loans env .excl r x
    cases e : Borrow.enter f.loans env .excl r x with
    | some l =>
      obtain ⟨g,h,same⟩ := complete e
      simp [h,same]
    | none =>
      cases h : enter f .excl r x with
      | none => rfl
      | some g =>
        have eq := (entered h).1
        rw [e] at eq
        contradiction
  · rfl

-- 进入后直接用推导出的保护检查任一候选，无须再次手写 scope。
theorem prepared_plan (ok : prepare st f views names r x s i plans = some g)
    (chosen : c ∈ plans) :
    ∃ last, check g views st c = some last ∧ i < (last.block s).size := by
  obtain ⟨pass,entry⟩ := prepare_iff.mp ok
  obtain ⟨bound,allow,_⟩ := LoanJoin.prepare_iff.mp pass
  obtain ⟨avail,_,_,_,lim⟩ := WriteJoin.allow_iff.mp allow
  change f.loans.available r = true at avail
  simp [Loans.available] at avail
  have root : env (f.loans.root r) = some s := by simp [Loans.root,avail.1,bound]
  obtain ⟨last,checked,_,_,size⟩ := ReadJoin.extent_iff.mp
    ((ReadJoin.limit_iff.mp lim).2 (.scope s c) (List.mem_map_of_mem chosen))
  exact ⟨last, by rw [scope entry root]; exact checked, size⟩

end SHITalgebra.Storage.LoanPins
