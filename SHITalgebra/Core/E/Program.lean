import SHITalgebra.Core.Call.StackReturn

/-! E 的顺序核心。程序给出资源操作和控制结构。检查生成的执行计划可独立观察。
片段出口可携带资源，闭合程序必须将所有责任结清。 -/
namespace SHITalgebra.E
open Owner
open Aggregate (Value leaves)

abbrev State := Frame []

-- 调用点从当前所有者表借入根。外部不传入借用表或声称已验证的执行计划。
structure Mixed where
  root : Name
  lender : Name
  chain : List Name
  arg : Value
  ret : Name
  body : StackReturn.Program

def Mixed.context (p : Mixed) (f : State) : Option StackReturn.Context := do
  let loans ← Borrow.enter {} f.env .excl p.root p.lender
  return ⟨loans,p.lender,⟨f,p.chain⟩,p.arg,p.ret⟩

inductive Program where
  | block (ops : List Instr)
  | call (arg : Value) (ret : Name) (body : ScopeStack.Path) (shared excl : List Name)
  | mixed (p : Mixed)
  | seq (a b : Program)
  | branch (a b : Program)
  | loop (body : Program)

inductive Plan where
  | block (ops : List Instr)
  | call (c : Structured.Code)
  | mixed (p : StackReturn.Program) (q : StackReturn.Plan)
  | seq (a b : Plan)
  | branch (a b : Plan)
  | loop (body : Plan)

-- false 表示执行暂停。函数的 caller 出口在这里完成一次调用。
-- 任意有限次循环均可观察，允许停在任一轮内部。
inductive Observe : Plan → List Instr → Bool → Prop where
  | cut {xs ys} : xs <+: ys → Observe (.block ys) xs false
  | done {xs} : Observe (.block xs) xs true
  | pause {c xs} : Structured.Observe c xs none → Observe (.call c) xs false
  | returned {c xs} : Structured.Observe c xs (some .caller) → Observe (.call c) xs true
  | mixed {p q xs full} (bs : List Bool) :
      StackSeries.Trace (StackReturn.run p q bs) xs full → Observe (.mixed p q) xs full
  | left {a b xs full} : Observe a xs full → Observe (.branch a b) xs full
  | right {a b xs full} : Observe b xs full → Observe (.branch a b) xs full
  | first {a b xs} : Observe a xs false → Observe (.seq a b) xs false
  | next {a b xs ys full} : Observe a xs true → Observe b ys full →
      Observe (.seq a b) (xs ++ ys) full
  | stop {body} : Observe (.loop body) [] true
  | inside {body xs} : Observe body xs false → Observe (.loop body) xs false
  | again {body xs ys full} : Observe body xs true → Observe (.loop body) ys full →
      Observe (.loop body) (xs ++ ys) full

-- 只需比较可能改变所有者绑定的名字。调用内部临时名不进入外层。
def names : Program → List Name
  | .block ops => ops.flatMap touched
  | .call arg ret _ _ _ => ret :: leaves arg
  | .mixed p => p.ret :: leaves p.arg
  | .seq a b | .branch a b => names a ++ names b
  | .loop _ => []

def same (f g : State) (xs : List Name) := xs.all fun x => f.env x == g.env x

def build (f : State) : Program → Option (State × Plan)
  | .block ops => do return (← f.advance ops,.block ops)
  | .call arg ret body shared excl => do
    let (g,c) ← StackCall.link f arg ret body shared excl
    return (g,.call c)
  | .mixed p => do
    let w ← p.context f
    let (g,q) ← StackReturn.check w p.body
    return (g,.mixed p.body q)
  | .seq a b => do
    let (m,l) ← build f a
    let (g,r) ← build m b
    return (g,.seq l r)
  | .branch a b => do
    let (g,l) ← build f a
    let (k,r) ← build f b
    if same g k (names a ++ names b) then some (g,.branch l r) else none
  | .loop body => do
    let (g,c) ← build f body
    if same f g (names body) then some (f,.loop c) else none

def Member (f : State) (p : Program) (g : State) : Prop := ∃ q, build f p = some (g,q)
def Program.check (p : Program) : Option Plan := do
  let (g,q) ← build Frame.start p
  if same Frame.start g (names p) then some q else none

variable {f m g k : State} {p a b : Program} {q l r : Plan} {xs ys : List Instr}
  {full : Bool} {h : Heap} {ns ms : List Name}

def Outside (f g : State) (ns : List Name) : Prop := ∀ z, z ∉ ns → g.env z = f.env z

theorem same_iff (left : Outside f g ns) (right : Outside f k ms) :
    same g k (ns ++ ms) = true ↔ g = k := by
  simp only [same,List.all_eq_true,beq_iff_eq]
  constructor
  · intro agree
    apply Frame.same_frame _ (by simp)
    funext z
    by_cases mem : z ∈ ns ++ ms
    · exact agree z mem
    simp only [List.mem_append,not_or] at mem
    rw [left z mem.1,right z mem.2]
  · rintro rfl
    exact fun _ _ => rfl

theorem unchanged (stable : Outside f g ns) : same f g ns = true ↔ f = g :=
  same_iff (ns := []) (fun _ _ => rfl) stable

-- 任意观察前缀都能通过表检查，完整执行到达同一帧。
def Typed (f : State) (q : Plan) (g : State) : Prop :=
  ∀ ⦃ops done⦄, Observe q ops done →
    ∃ mid, f.advance ops = some mid ∧ (done = true → mid = g)

theorem Typed.seq (left : Typed f l m) (right : Typed m r g) : Typed f (.seq l r) g := by
  intro ops done seen
  cases seen with
  | first pre =>
    obtain ⟨u,pass,_⟩ := left pre
    exact ⟨u,pass,by simp⟩
  | next first rest =>
    obtain ⟨u,one,eq⟩ := left first
    obtain ⟨v,two,post⟩ := right rest
    exact ⟨v,Target.cat (eq rfl ▸ one) two,post⟩

theorem Typed.loop (body : Typed f q f) : Typed f (.loop q) f := by
  intro ops done seen
  generalize eq : Plan.loop q = current at seen
  induction seen <;> cases eq
  · exact ⟨_,Frame.advance_iff.mpr rfl,fun _ => rfl⟩
  · apply body; assumption
  · rename_i step _ _ ih
    obtain ⟨_,start,same⟩ := body step
    obtain ⟨v,rest,post⟩ := ih rfl
    exact ⟨v,Target.cat (same rfl ▸ start) rest,post⟩

private theorem call_outside {arg : Value} {ret : Name}
    (only : ScopeStack.Only g ret (StackCall.retained f arg)) :
    Outside f g (ret :: leaves arg) := by
  intro z away
  simp only [List.mem_cons,not_or] at away
  rw [only.2 z away.1]
  simp [StackCall.retained,away.2]

theorem verified (ok : build f p = some (g,q)) : Outside f g (names p) ∧ Typed f q g := by
  induction p generalizing f g q with
  | block ops =>
    rw [build] at ok
    obtain ⟨_,step,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨(frame_effect (Frame.advance_iff.mp step)).1,?_⟩
    intro xs full seen
    cases seen with
    | done => exact ⟨_,step,fun _ => rfl⟩
    | cut pre =>
      have valid : Structured.E f (.block ops .next) g g := .next step
      obtain ⟨u,pass⟩ := Structured.checked valid (.cut pre)
      exact ⟨u,pass,by simp⟩
  | call arg ret path shared excl =>
    rw [build] at ok
    obtain ⟨⟨_,c⟩,step,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,_,only,valid⟩ := StackCall.linked step
    refine ⟨call_outside only,?_⟩
    intro xs full seen
    cases seen with
    | returned done => exact ⟨_,Structured.checked (valid g) done,fun _ => rfl⟩
    | pause cut =>
      obtain ⟨u,pass⟩ := Structured.checked (valid g) cut
      exact ⟨u,pass,by simp⟩
  | mixed spec =>
    rw [build] at ok
    obtain ⟨w,init,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,plan⟩,step,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨loans,_,eq⟩ := Option.bind_eq_some_iff.mp init
    cases eq
    refine ⟨call_outside (StackReturn.checked step).2.1,?_⟩
    intro xs full seen
    cases seen with
    | mixed bs obs => exact (StackReturn.unroll step bs).typed obs
  | seq a b ih jh =>
    rw [build] at ok
    obtain ⟨⟨u,l⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,r⟩,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨left,first⟩ := ih one
    obtain ⟨right,last⟩ := jh two
    refine ⟨?_,first.seq last⟩
    intro z away
    simp only [names,List.mem_append,not_or] at away
    exact (right z away.2).trans (left z away.1)
  | branch a b ih jh =>
    rw [build] at ok
    obtain ⟨⟨u,l⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨v,r⟩,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨left,first⟩ := ih one
    obtain ⟨right,last⟩ := jh two
    dsimp only at eq
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases (same_iff left right).mp agree
    cases eq
    refine ⟨fun z away => left z (fun mem => away (List.mem_append_left _ mem)),?_⟩
    intro xs full seen
    cases seen with
    | left obs => exact first obs
    | right obs => exact last obs
  | loop body ih =>
    rw [build] at ok
    obtain ⟨⟨u,c⟩,one,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨support,valid⟩ := ih one
    change (if same f u (names body) then some (f,.loop c) else none) = some (g,q) at eq
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases (unchanged support).mp agree
    cases eq
    exact ⟨fun _ _ => rfl,valid.loop⟩

-- 组合律双向成立。片段本身可以留下活资源，但接收方必须接受那张表。
theorem seq_iff : Member f (.seq a b) g ↔ ∃ mid, Member f a mid ∧ Member mid b g := by
  constructor
  · rintro ⟨plan,ok⟩
    rw [build] at ok
    obtain ⟨⟨u,c⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,d⟩,second,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨u,⟨c,first⟩,⟨d,second⟩⟩
  · rintro ⟨u,⟨c,first⟩,⟨d,second⟩⟩
    exact ⟨.seq c d,by simp [build,first,second]⟩

theorem branch_iff : Member f (.branch a b) g ↔ Member f a g ∧ Member f b g := by
  constructor
  · rintro ⟨plan,ok⟩
    rw [build] at ok
    obtain ⟨⟨u,c⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨v,d⟩,second,eq⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at eq
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases (same_iff (verified first).1 (verified second).1).mp agree
    cases eq
    exact ⟨⟨c,first⟩,⟨d,second⟩⟩
  · rintro ⟨⟨c,first⟩,⟨d,second⟩⟩
    exact ⟨.branch c d,by simp [build,first,second,same]⟩

theorem loop_iff : Member f (.loop p) g ↔ f = g ∧ Member f p f := by
  constructor
  · rintro ⟨plan,ok⟩
    rw [build] at ok
    obtain ⟨⟨u,c⟩,one,eq⟩ := Option.bind_eq_some_iff.mp ok
    change (if same f u (names p) then some (f,.loop c) else none) = some (g,plan) at eq
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases (unchanged (verified one).1).mp agree
    cases eq
    exact ⟨rfl,c,one⟩
  · rintro ⟨rfl,c,one⟩
    exact ⟨.loop c,by simp [build,one,same]⟩

theorem Program.check_iff : Program.check p = some q ↔ build Frame.start p = some (Frame.start,q) := by
  constructor
  · intro ok
    obtain ⟨⟨u,c⟩,one,eq⟩ := Option.bind_eq_some_iff.mp ok
    change (if same Frame.start u (names p) then some c else none) = some q at eq
    split at eq
    case isFalse => contradiction
    rename_i agree
    rw [← (unchanged (verified one).1).mp agree] at one
    cases eq
    exact one
  · intro ok
    simp [Program.check,ok,same]

theorem Program.closed_iff : (Program.check p).isSome = true ↔ Member Frame.start p Frame.start := by
  simp only [Option.isSome_iff_exists,Program.check_iff,Member]

-- 安全性只谈计划的观察与参考堆。这里不以检查成功作为安全的定义。
def Safe (f : State) (q : Plan) (g : State) : Prop :=
  ∀ ⦃h xs full⦄, NoFuture h → project h = f.table → Observe q xs full →
    ∃ e k, evalWith Heap.step f.env h xs = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
      (full = true → e = g.env ∧ project k = g.table)

theorem sound (ok : build f p = some (g,q)) : Safe f q g := by
  intro heap ops done wf entry seen
  obtain ⟨u,pass,last⟩ := (verified ok).2 seen
  have typed := Frame.advance_iff.mp pass
  rw [← entry] at typed
  obtain ⟨valid,final,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ f.owns) typed
  exact ⟨_,final,ran,proj.symm ▸ valid,safe,fun eq => last eq ▸ ⟨rfl,proj⟩⟩

-- 任一有限观察还可以在任一条整槽指令后截断，包括调用和清理内部。
theorem prefix_sound (ok : build f p = some (g,q)) (wf : NoFuture h)
    (entry : project h = f.table) (seen : Observe q xs full) (pre : ys <+: xs) :
    ∃ e k, evalWith Heap.step f.env h ys = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨u,pass,_⟩ := (verified ok).2 seen
  obtain ⟨tail,rfl⟩ := pre
  have typed := Frame.advance_iff.mp pass
  rw [← entry,eval_append] at typed
  obtain ⟨⟨e,t⟩,first,_⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨valid,final,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ f.owns) first
  exact ⟨_,final,ran,proj.symm ▸ valid,safe⟩

-- 空入口执行到任意前缀时，允许仍有活对象。
theorem Program.safe_prefix (ok : Program.check p = some q) (seen : Observe q xs full)
    (pre : ys <+: xs) : Owner.SafeRun ys :=
  prefix_sound (Program.check_iff.mp ok) (by intro a r gen hit; cases hit) rfl seen pre

-- 真正返回时，只需从出口契约中取出空环境。
theorem Program.closed (ok : Program.check p = some q) (seen : Observe q xs true) :
    Owner.ClosedRun xs := by
  have wf : NoFuture {} := by intro a r gen hit; cases hit
  obtain ⟨e,k,ran,_,_,exit⟩ := sound (Program.check_iff.mp ok) wf rfl seen
  have eq : e = empty := (exit rfl).1
  subst e
  exact Owner.closedRun_iff.mpr ⟨k,ran⟩

-- 空入口、无外部别名的直线块。接受时计划仍是原指令序列。
theorem Program.block_iff :
    Program.check (.block xs) = some (.block xs) ↔ Owner.ClosedRun xs := by
  rw [Program.check_iff,Owner.closedRun_iff,← Frame.start_iff]
  simp [build,Option.bind_eq_some_iff]

-- 只有闭合性或边界匹配才能保证组合，不从两个片段各自可执行推断可串接。
theorem Program.closed_seq (left : (Program.check a).isSome = true) (right : (Program.check b).isSome = true) :
    (Program.check (.seq a b)).isSome = true :=
  Program.closed_iff.mpr (seq_iff.mpr ⟨Frame.start,Program.closed_iff.mp left,Program.closed_iff.mp right⟩)

theorem Program.closed_branch : (Program.check (.branch a b)).isSome = true ↔
    (Program.check a).isSome = true ∧ (Program.check b).isSome = true := by
  simp only [Program.closed_iff,branch_iff]

theorem Program.closed_loop : (Program.check (.loop p)).isSome = true ↔ (Program.check p).isSome = true := by
  simp only [Program.closed_iff,loop_iff,true_and]

end SHITalgebra.E
