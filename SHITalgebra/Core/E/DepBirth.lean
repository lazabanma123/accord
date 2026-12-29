import SHITalgebra.Core.E.DepJump

/-! 从空入口恢复当前实例的创建次序。只有生成清理时才需要这份顺序。
Move 经 Owner.lower 只改变名字。已释放的槽再次创建时排在末尾。 -/
namespace SHITalgebra.E.Dep.Flow.Birth
open Owner
open Renew (Cmd Cursor OK)
open Jumps (Loop)

abbrev Order := List Slot

def step (age : Order) : Op → Option Order
  | .create s _ => if s ∈ age then none else some (age ++ [s])
  | .use (.slot s) .free => if s ∈ age then some (age.erase s) else none
  | .use (.slot _) .read | .use (.slot _) (.write _) => some age
  | _ => none

variable {env : Env} {a d : Order} {x y : Name} {z : Slot} {n : Nat}
  {s u : Cursor} {c : Code} {xs : List Instr}

theorem move (src : env x = some z) (dst : env y = none) :
    evalWith step env a [.move x y] = some (transfer env x y,a) := by
  simp [evalWith,lower,resolve,src,dst,execute]

theorem reuse (old : z ∈ a) (unique : a.Nodup) :
    execute step a [.use (.slot z) .free,.create z n] = some (a.erase z ++ [z]) := by
  simp [execute,step,old,List.Nodup.not_mem_erase unique]

-- 只为整个片段有共同顺序的情况返回一份静态名单。原有 Flow.build 不变。
def scan (s : Cursor) (age : Order) : Code → Option Order
  | .block cmds => (evalWith step s.frame.env age (cmds.map Cmd.instr)).map Prod.snd
  | .seq l r => do
    let mid ← build s l
    let between ← scan s age l
    scan mid between r
  | .branch l r => do
    let left ← scan s age l
    let right ← scan s age r
    if left = right then some left else none
  | .loop body => do
    let out ← scan s age body
    if out = age then some age else none

private theorem repeat_order {p : Plan}
    (one : ∀ ⦃ys⦄, Observe p ys true → evalWith step env a ys = some (env,a))
    (seen : Observe (.loop p) xs true) : evalWith step env a xs = some (env,a) := by
  generalize eq : Plan.loop p = current at seen
  generalize done : true = full at seen
  induction seen <;> cases eq <;> cases done
  · rfl
  · rename_i first _ _ ih
    rw [eval_append,one first]
    exact ih rfl rfl

-- 每个实际走完的分支和任意有限轮次均得到同一份顺序。
theorem observed (initial : OK s) (pass : build s c = some u)
    (order : scan s a c = some d) (seen : Observe c.plan xs true) :
    evalWith step s.frame.env a xs = some (u.frame.env,d) := by
  induction c generalizing s u a d xs with
  | block cmds =>
    cases seen
    have first := Frame.advance_iff.mp (Renew.advanced (xs := cmds) initial pass).1
    rw [scan] at order
    unfold evalWith at first order ⊢
    cases lo : lower s.frame.env (cmds.map Cmd.instr) with
    | none => simp [lo] at order
    | some pair =>
      obtain ⟨mid,ops⟩ := pair
      cases tab : execute Table.step s.frame.table ops <;> simp [lo,tab] at first
      cases run : execute step a ops <;> simp [lo,run] at order
      simp [run,first.1,order]
  | seq l r ih jh =>
    obtain ⟨mid,one,two⟩ := seq_iff.mp pass
    rw [scan,one] at order
    obtain ⟨between,left,right⟩ := Option.bind_eq_some_iff.mp (show
      (scan s a l).bind (fun m => scan mid m r) = some d from order)
    cases seen with
    | next front rest =>
      rw [eval_append,ih initial one left front]
      exact jh (Flow.verified initial one).1 two right rest
  | branch l r ih jh =>
    obtain ⟨v,w,one,two,align,rfl⟩ := (branch_iff initial).mp pass
    rw [scan] at order
    obtain ⟨left,h1,more⟩ := Option.bind_eq_some_iff.mp order
    obtain ⟨right,h2,last⟩ := Option.bind_eq_some_iff.mp more
    split at last
    case isFalse => contradiction
    rename_i eq
    subst right
    cases last
    cases seen with
    | left obs => exact ih (u := v) initial one h1 obs
    | right obs =>
      change _ = some (v.frame.env,d)
      rw [align]
      exact jh initial two h2 obs
  | loop body ih =>
    obtain ⟨rfl,v,one,align,_⟩ := (loop_iff initial).mp pass
    rw [scan] at order
    obtain ⟨out,first,last⟩ := Option.bind_eq_some_iff.mp order
    split at last
    case isFalse => contradiction
    rename_i eq
    subst out
    cases last
    apply repeat_order _ seen
    intro ys obs
    have result := ih initial one first obs
    rw [← align] at result
    exact result

structure Point where
  state : Cursor
  age : Order

def start : Point := ⟨emptyState,[]⟩

def advance (i : Point) (c : Code) : Option Point := do
  let out ← build i.state c
  let age ← scan i.state i.age c
  return ⟨out,age⟩

variable {i j : Point} {locals : List Name} {clean : List Cmd}

theorem advanced (pass : advance i c = some j) :
    build i.state c = some j.state ∧ scan i.state i.age c = some j.age := by
  obtain ⟨out,one,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨age,two,last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  exact ⟨one,two⟩

-- 与执行表独立核对，名单没有已释放槽、重项或遗漏的活槽。
def Current (t : Table) (age : Order) : Prop :=
  age.Nodup ∧ ∀ z, z ∈ age ↔ t.live z = true

private theorem preserve {t v : Table} {op : Op} (old : Current t a)
    (state : t.step op = some v) (track : step a op = some d) : Current v d := by
  obtain ⟨nd,live⟩ := old
  cases op with
  | create r n =>
    rw [step] at track
    split at track
    case isTrue => contradiction
    rename_i fresh
    cases track
    have absent : t.live r = false := by simpa [live] using fresh
    simp [Table.step,absent] at state
    subst v
    refine ⟨by simp [List.nodup_append,nd]; exact fun _ mem eq => fresh (eq ▸ mem),?_⟩
    intro z
    by_cases eq : z = r <;> simp [put,eq,live]
  | use place act =>
    cases place with
    | ref => cases act <;> contradiction
    | slot r =>
      cases h : t.live r <;> simp [Table.step,Table.lookup,h] at state
      subst v
      cases act with
      | bind => contradiction
      | read | write => cases track; exact ⟨nd,live⟩
      | free =>
        simp [step,(live r).mpr h] at track
        subst d
        refine ⟨nd.erase _,?_⟩
        intro z
        by_cases eq : z = r
        · subst z
          simp [Table.applyAt,put,nd.not_mem_erase]
        · simp [Table.applyAt,put,eq,List.mem_erase_of_ne eq,live]

private theorem executed {t v : Table} {os : List Op} (old : Current t a)
    (state : execute Table.step t os = some v) (track : execute step a os = some d) :
    Current v d := by
  induction os generalizing t a with
  | nil => cases state; cases track; exact old
  | cons op rest ih =>
    obtain ⟨_,one,two⟩ := Option.bind_eq_some_iff.mp state
    obtain ⟨_,first,last⟩ := Option.bind_eq_some_iff.mp track
    exact ih (preserve old one first) two last

theorem current (pass : advance start c = some j) (seen : Observe c.plan xs true) :
    Current j.state.frame.table j.age := by
  obtain ⟨one,two⟩ := advanced pass
  have track := observed empty_ok one two seen
  obtain ⟨mid,ok,post⟩ := (E.verified (Flow.verified empty_ok one).2).2 seen
  rw [post rfl] at ok
  have ran := Frame.advance_iff.mp ok
  obtain ⟨⟨e,os⟩,lo,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,state,last⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,lo',more⟩ := Option.bind_eq_some_iff.mp track
  cases Option.some.inj (lo.symm.trans lo')
  obtain ⟨d,order,eq⟩ := Option.bind_eq_some_iff.mp more
  have vEq := congrArg Prod.snd (Option.some.inj last)
  have dEq := congrArg Prod.snd (Option.some.inj eq)
  dsimp only at vEq dEq
  rw [← vEq,← dEq]
  exact executed (t := {}) (a := []) (by simp [Current]) state order

-- age 只含仍然存活的实例。生成前核对父子顺序与局部名覆盖，沿用原来的依赖检查。
def namesAt (i : Point) (locals : List Name) :=
  Bundle.owners i.state.frame.env locals i.age.reverse

def close (i : Point) (locals : List Name) : Option (List Cmd) := do
  let _ ← Bundle.generate i.state.links i.state.frame.env i.state.frame.table i.age locals []
  return Jumps.releases i.state.frame.env (namesAt i locals)

theorem ordered (pass : close i locals = some clean) :
    (∀ z ∈ locals, i.state.frame.env z = none ∨ z ∈ namesAt i locals) ∧
    ∃ last slots, slots.Sublist i.age.reverse ∧
      lower i.state.frame.env (clean.map Cmd.instr) = some (last,Bundle.frees slots) ∧
      Bundle.handoff i.state.links i.state.frame.env i.state.frame.table
        (namesAt i locals) [] = some (last,Bundle.frees slots) := by
  obtain ⟨⟨last,ops⟩,gen,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨safe,cover,slots,sub,rfl⟩ := Bundle.generate_sound i.state.frame.owns gen
  refine ⟨cover,last,slots,sub,?_,safe⟩
  rw [Jumps.erased_releases]
  unfold Bundle.handoff at safe
  split at safe
  case isFalse => contradiction
  obtain ⟨mid,move,rest⟩ := Option.bind_eq_some_iff.mp safe
  cases move
  obtain ⟨⟨e,os⟩,lo,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  exact lo

-- 静态名单来自实际前段。由此排除把 Move 当成重新创建，或复用已释放实例的旧位置。
theorem from_start (pass : advance start c = some j)
    (seen : Observe c.plan xs true) (done : close j locals = some clean) :
    evalWith step empty [] xs = some (j.state.frame.env,j.age) ∧
    ∃ last slots, slots.Sublist j.age.reverse ∧
      lower j.state.frame.env (clean.map Cmd.instr) = some (last,Bundle.frees slots) := by
  obtain ⟨one,two⟩ := advanced pass
  obtain ⟨last,slots,sub,lo,_⟩ := (ordered done).2
  exact ⟨observed empty_ok one two seen,last,slots,sub,lo⟩

-- 分支先清自己的名字。本轮清理时仍按原实例次序处理外层移入的资源。
def scope (i : Point) (body : List Cmd) (locals : List Name) : Option (List Cmd) := do
  let j ← advance i (.block body)
  let clean ← close j locals
  return body ++ clean

theorem scope_spec {body out : List Cmd} (pass : scope i body locals = some out) :
    ∃ j clean, advance i (.block body) = some j ∧ close j locals = some clean ∧
      out = body ++ clean := by
  obtain ⟨m,one,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨tail,two,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨m,tail,one,two,rfl⟩

def edge (p : Loop) (head : Point) (b : Bool) : Option (List Cmd) := do
  let mid ← advance head (.block p.before)
  let inner ← scope mid (p.arms b) (bindings ((p.arms b).map Cmd.instr))
  let rest := if p.dest b = .fallthrough then p.after else []
  let outer ← scope head (p.before ++ inner ++ rest) (bindings ((p.before ++ rest).map Cmd.instr))
  return outer ++ (if p.dest b = .breakLoop then [] else p.test)

variable {p : Loop} {ops : Bool → List Cmd} {b : Bool}

theorem skip_after (jump : p.dest b ≠ .fallthrough) (other : List Cmd) :
    edge {p with after := other} i b = edge p i b := by simp [edge,jump]

theorem break_skips_test (stop : p.dest b = .breakLoop) (other : List Cmd) :
    edge {p with test := other} i b = edge p i b := by simp [edge,stop]

-- 继续沿用 Jumps.rounds 的回边和出口，只有两层清理名单的生成方式改变。
def compile (i : Point) (p : Loop) : Option Code := do
  let head ← advance i (.block p.test)
  let l ← edge p head true
  let r ← edge p head false
  let body := Jumps.rounds p (fun b => if b then l else r)
  let _ ← advance head body
  return .seq (.block p.test) body

theorem compiled (pass : compile i p = some c) :
    ∃ head ops out, advance i (.block p.test) = some head ∧
      (∀ b, edge p head b = some (ops b)) ∧ advance head (Jumps.rounds p ops) = some out ∧
      c = .seq (.block p.test) (Jumps.rounds p ops) := by
  obtain ⟨head,start,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨l,left,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨r,right,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨out,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨head,(fun i => if i then l else r),out,start,by intro i; cases i <;> assumption,last,rfl⟩

theorem verified (ok : OK i.state) (pass : compile i p = some c) :
    ∃ out, advance i c = some out ∧
      E.build i.state.frame c.program = some (out.state.frame,c.plan) := by
  obtain ⟨head,_,out,start,_,last,rfl⟩ := compiled pass
  obtain ⟨one,first⟩ := advanced start
  obtain ⟨two,second⟩ := advanced last
  have both := seq_iff.mpr ⟨head.state,one,two⟩
  rw [scan] at first
  exact ⟨out,by simp [advance,both,scan,one,first,second],(Flow.verified ok both).2⟩

-- 选择序列在第一次 break 处结束。只观察选中臂实际产生的指令。
def trace (p : Loop) (ops : Bool → List Cmd) : List Bool → List Instr
  | [] => []
  | b :: rest => (ops b).map Cmd.instr ++
      (if p.dest b = .breakLoop then [] else trace p ops rest)

theorem path (choices : List Bool) :
    Observe (Jumps.rounds p ops).plan (trace p ops choices) true := by
  induction choices with
  | nil => exact .next .stop (.left .done)
  | cons b bs ih =>
    rw [trace]
    by_cases stop : p.dest b = .breakLoop
    · simp only [stop,↓reduceIte,List.append_nil]
      exact .next .stop (Jumps.exit_iff.mpr (.inr ⟨b,stop,rfl⟩))
    simp only [stop,↓reduceIte]
    have go : Observe (Jumps.back p ops).plan ((ops b).map Cmd.instr) true :=
      Jumps.picked.mpr (.inl ⟨b,by simp [Jumps.stops,stop],rfl⟩)
    generalize trace p ops bs = tail at ih ⊢
    cases ih with
    | next front last =>
      rw [← List.append_assoc]
      exact .next (.again go front) last

-- 给整个片段加最外层作用域。名字候选由 E.names 提供，所有清理都要再经过 Flow.check。
def finish (c : Code) : Option Code := do
  let out ← advance start c
  let clean ← close out (E.names c.program)
  let whole := Code.seq c (.block clean)
  let _ ← Flow.check whole
  return whole

def check (before : Code) (p : Loop) (after : Code) : Option Code := do
  let point ← advance start before
  let loop ← compile point p
  finish (.seq before (.seq loop after))

variable {whole before after : Code}

theorem finished (pass : finish c = some whole) :
    Flow.check whole = some whole.plan ∧
    ∃ out clean, advance start c = some out ∧ close out (E.names c.program) = some clean ∧
      whole = .seq c (.block clean) := by
  obtain ⟨out,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨tail,done,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨q,ok,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have align : q = (Code.seq c (.block tail)).plan := by
    unfold Flow.check at ok
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
    split at e
    · exact (Option.some.inj e).symm
    · contradiction
  exact ⟨align ▸ ok,out,tail,first,done,rfl⟩

theorem checked (pass : check before p after = some whole) :
    Flow.check whole = some whole.plan ∧ E.Program.check whole.program = some whole.plan := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,endAt⟩ := Option.bind_eq_some_iff.mp more
  have good := (finished endAt).1
  exact ⟨good,(Flow.checked good).1⟩

theorem closed (pass : check before p after = some whole) (seen : Observe whole.plan xs true) :
    Owner.ClosedRun xs :=
  Flow.closed (checked pass).1 seen

theorem execution {ys : List Instr} (pass : check before p after = some whole)
    (front : Observe before.plan xs true) (tail : Observe after.plan ys true) (choices : List Bool) :
    ∃ point head ops, ∃ clean : List Cmd, advance start before = some point ∧
      advance point (.block p.test) = some head ∧ (∀ b, edge p head b = some (ops b)) ∧
      Observe whole.plan ((xs ++ ((p.erase.test ++ trace p ops choices) ++ ys)) ++
        clean.map Cmd.instr) true := by
  obtain ⟨point,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨loop,loopOk,endAt⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨head,ops,_,test,gen,_,rfl⟩ := compiled loopOk
  obtain ⟨_,_,clean,_,_,rfl⟩ := finished endAt
  exact ⟨point,head,ops,clean,first,test,gen,.next
    (.next front (.next (.next .done (path choices)) tail)) .done⟩

end SHITalgebra.E.Dep.Flow.Birth
