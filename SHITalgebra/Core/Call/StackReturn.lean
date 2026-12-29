import SHITalgebra.Core.Call.StackJump
import SHITalgebra.Core.Control.ReturnExit

/-! 同根混合借用循环的函数出口。跳转位置在完整轮次之间。
函数拥有移入的整槽，借用一条独占链。内层再借用在交接前结束。 -/
namespace SHITalgebra.Owner.StackReturn
open Aggregate (Value leaves)
open Borrow (Loans)
open StackSeries (State Trace)
open StackRounds (Round)
open Structured (Code)
open StackCall (retained)

-- 一个调用序列的每次正常返回都接到下一段。暂停只需有合法的当前帧。
def Typed (f : Frame []) (cs : List Code) (out : Frame []) : Prop :=
  ∀ ⦃ops full⦄, Trace cs ops full →
    ∃ m, f.advance ops = some m ∧ (full = true → m = out)

variable {f mid out : Frame []} {a b head : State} {base : Loans} {x : Name}
  {cs ds : List Code} {c : Code} {rs : List Round} {ops : List Instr} {full : Bool}

theorem Typed.append (left : Typed f cs mid) (right : Typed mid ds out) :
    Typed f (cs ++ ds) out := by
  intro xs done seen
  rcases seen.split with ⟨cut,rfl⟩ | ⟨us,vs,rfl,first,rest⟩
  · obtain ⟨m,pass,_⟩ := left cut
    exact ⟨m,pass,by simp⟩
  · obtain ⟨m,start,eq⟩ := left first
    obtain ⟨last,finish,post⟩ := right rest
    exact ⟨last,Target.cat (eq rfl ▸ start) finish,post⟩

private theorem single (valid : Structured.E f c out out) : Typed f [c] out := by
  intro xs done seen
  cases seen with
  | pause cut =>
    obtain ⟨m,pass⟩ := Structured.checked valid cut
    exact ⟨m,pass,by simp⟩
  | next first rest =>
    cases rest
    rw [List.append_nil]
    exact ⟨out,Structured.checked valid first,fun _ => rfl⟩

private theorem series {chain : StackSeries.Chain} {ps : List StackSeries.Site}
    (pass : StackSeries.checkWith chain base x a ps = some (b,cs)) :
    Typed a.frame cs b.frame := by
  induction ps generalizing a cs with
  | nil =>
    cases pass
    intro xs done seen
    cases seen
    exact ⟨_,Frame.advance_iff.mpr rfl,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨m,k⟩,step,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨last,tail⟩,later,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,_,_,_,_,linked⟩ := StackSeries.checkedWith step
    obtain ⟨_,_,_,called⟩ := StackLoan.resolved linked
    exact Typed.append (single ((StackCall.linked called).2.2.2 m.frame)) (ih later)

theorem rounds (pass : StackRounds.check base x a rs = some (b,cs)) :
    Typed a.frame cs b.frame := by
  induction rs generalizing a cs with
  | nil =>
    cases pass
    intro xs done seen
    cases seen
    exact ⟨_,Frame.advance_iff.mpr rfl,fun _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨⟨m,us⟩,step,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨last,vs⟩,later,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,_,_,_,_,_,_,first,_,second,rfl⟩ := StackMixed.linked step
    have left := series first
    have right := series second
    exact Typed.append (Typed.append left right) (ih later)

structure Context where
  base : Loans
  lender : Name
  start : State
  arg : Value
  ret : Name

def Context.keep (w : Context) := retained w.start.frame w.arg
def Context.root (w : Context) := w.base.root w.lender

-- 参数以外只开放借入根的读写，具体使用哪个借用名仍由每一轮的检查决定。
def Context.permit (w : Context) := StackCall.access w.keep [] [w.root]
def Context.clean (w : Context) (cs : List Code) :=
  cs.all (StackCall.inspect w.permit)

def Context.legal (w : Context) : Bool :=
  decide (Call.Separate w.start.frame (Lexical.boundary w.arg)) &&
    (leaves w.arg).all w.base.available && w.base.available w.ret &&
    (w.start.frame.env w.ret).isNone && (w.keep w.root).isSome &&
    (w.base.gate w.root).allows w.root w.lender .excl &&
    (StackExclusive.descend w.base w.start.frame.env w.lender w.start.names).isSome

structure Exit where
  src : Name
  scopes : ScopeStack.Stack

inductive Dest where
  | loop (flow : Jump.Flow)
  | caller (result : Exit)

structure Program where
  test : List Round
  before : List Round
  arms : Bool → List Round
  dest : Bool → Dest
  after : List Round
  tail : List Round
  result : Exit

-- 复用原来的正常、continue 和 break 边。返回臂只运行前段和所选分支。
def Program.edge (p : Program) (i : Bool) :=
  StackJump.edge ⟨p.test,p.before,fun j => ⟨p.arms j,match p.dest j with
    | .loop flow => flow
    | .caller _ => .breakLoop⟩,p.after⟩ i

structure Plan where
  first : List Code
  normal : List Code
  edges : Bool → List Code

def follow (p : Program) (q : Plan) : List Bool → List Code
  | [] => q.normal
  | i :: is => match p.dest i with
    | .caller _ => q.edges i
    | .loop .breakLoop => q.edges i ++ q.normal
    | .loop _ => q.edges i ++ follow p q is

def run (p : Program) (q : Plan) (bs : List Bool) := q.first ++ follow p q bs

variable {w : Context} {p : Program} {q : Plan} {i : Bool} {r : Exit}

theorem skips_after (jump : p.dest i = .caller r) (q : Plan) (bs : List Bool) :
    p.edge i = p.before ++ p.arms i ∧ run p q (i :: bs) = q.first ++ q.edges i := by
  simp [Program.edge,StackJump.edge,run,follow,jump]

theorem reaches_after (jump : p.dest i = .loop .breakLoop) (q : Plan) (bs : List Bool) :
    p.edge i = p.before ++ p.arms i ∧
    run p q (i :: bs) = q.first ++ (q.edges i ++ q.normal) := by
  simp [Program.edge,StackJump.edge,run,follow,jump]

theorem continue_edge (jump : p.dest i = .loop .continueLoop) (q : Plan) (bs : List Bool) :
    p.edge i = p.before ++ p.arms i ++ p.test ∧
    follow p q (i :: bs) = q.edges i ++ follow p q bs := by
  simp [Program.edge,StackJump.edge,follow,jump]

theorem fallthrough_edge (jump : p.dest i = .loop .fallthrough) (q : Plan) (bs : List Bool) :
    p.edge i = p.before ++ p.arms i ++ (p.after ++ p.test) ∧
    follow p q (i :: bs) = q.edges i ++ follow p q bs := by
  simp [Program.edge,StackJump.edge,follow,jump]

-- 只比较从首次条件到本次退出可能改变的名字。中间完整回边已经恢复判断点。
def finish (w : Context) (head : State) (test rs : List Round) (r : Exit) :
    Option (Frame [] × List Code) := do
  let (m,cs) ← StackRounds.check w.base w.lender head rs
  let tail ← Target.unwind m.frame.env r.scopes.flatten (some (r.src,w.ret))
  let out ← m.frame.advance tail
  let names := leaves w.arg ++ StackBackedge.candidates (test ++ rs) ++ tail.flatMap touched
  let code := cs ++ [.block tail .caller]
  if (tail.flatMap touched).all (fun z => w.base.available z && !m.names.contains z) &&
      w.clean code && (out.env w.ret).isSome &&
      names.all (fun z => z == w.ret || out.env z == w.keep z)
    then some (out,code) else none

def arm (w : Context) (p : Program) (head : State) (out : Frame []) (i : Bool) :
    Option (List Code) := do
  match p.dest i with
  | .caller r =>
    let (last,cs) ← finish w head p.test (p.edge i) r
    if last.env w.ret == out.env w.ret then some cs else none
  | .loop _ =>
    let cs ← StackBackedge.loop? w.base w.lender head (p.edge i)
    if w.clean cs then some cs else none

def check (w : Context) (p : Program) : Option (Frame [] × Plan) := do
  let (head,first) ← StackRounds.check w.base w.lender w.start p.test
  guard (w.legal && w.clean first)
  let (out,normal) ← finish w head p.test p.tail p.result
  let yes ← arm w p head out true
  let no ← arm w p head out false
  return (out,⟨first,normal,fun i => if i then yes else no⟩)

structure Piece (w : Context) (f : Frame []) (cs : List Code) (out : Frame []) : Prop where
  typed : Typed f cs out
  clean : w.clean cs = true

theorem Piece.append (a : Piece w f cs mid) (b : Piece w mid ds out) :
    Piece w f (cs ++ ds) out :=
  ⟨Typed.append a.typed b.typed,by simpa [Context.clean] using And.intro a.clean b.clean⟩

variable {first : List Code} {test : List Round}

theorem finished (start : StackRounds.check w.base w.lender w.start test = some (head,first))
    (ok : finish w head test rs r = some (out,cs)) :
    Piece w head.frame cs out ∧ ScopeStack.Only out w.ret w.keep := by
  obtain ⟨⟨m,body⟩,pass,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨last,exit,done⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at done
  split at done
  case isFalse => contradiction
  rename_i valid
  cases done
  simp only [Bool.and_eq_true,Option.isSome_iff_exists,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq] at valid
  obtain ⟨⟨⟨_,clean⟩,dst⟩,same⟩ := valid
  refine ⟨⟨Typed.append (rounds pass) (single (.caller exit)),clean⟩,dst,?_⟩
  intro z diff
  by_cases mem : z ∈ leaves w.arg ++ StackBackedge.candidates (test ++ rs) ++ tail.flatMap touched
  · exact (same z mem).resolve_left diff
  simp only [List.mem_append,not_or] at mem
  have both : StackRounds.check w.base w.lender w.start (test ++ rs) =
      some (m,first ++ body) := by rw [StackRounds.check_append,start]; simp [pass]
  rw [(frame_effect (Frame.advance_iff.mp exit)).1 z mem.2,
    StackBackedge.outside both mem.1.2]
  simp [Context.keep,retained,mem.1.1]

def target (p : Program) (i : Bool) (head out : Frame []) : Frame [] :=
  match p.dest i with
  | .caller _ => out
  | .loop _ => head

theorem arm_checked (start : StackRounds.check w.base w.lender w.start p.test = some (head,first))
    (only : ScopeStack.Only out w.ret w.keep) (ok : arm w p head out i = some cs) :
    Piece w head.frame cs (target p i head.frame out) := by
  unfold arm at ok
  cases jump : p.dest i with
  | loop flow =>
    rw [jump] at ok
    obtain ⟨ds,pass,done⟩ := Option.bind_eq_some_iff.mp ok
    change (if w.clean ds then some ds else none) = some cs at done
    split at done
    · cases done
      simp only [target,jump]
      exact ⟨rounds (StackBackedge.loop_iff.mp pass),by assumption⟩
    · contradiction
  | caller result =>
    rw [jump] at ok
    obtain ⟨⟨last,ds⟩,pass,done⟩ := Option.bind_eq_some_iff.mp ok
    change (if last.env w.ret == out.env w.ret then some ds else none) = some cs at done
    split at done
    case isFalse => contradiction
    rename_i equal
    cases done
    obtain ⟨part,also⟩ := finished start pass
    have eq : last = out := by
      apply Frame.same_frame _ (by simp)
      funext z
      by_cases same : z = w.ret
      · subst z; exact eq_of_beq equal
      · rw [also.2 z same,only.2 z same]
    simpa only [target,jump,eq] using part

theorem checked (ok : check w p = some (out,q)) :
    w.legal = true ∧ ScopeStack.Only out w.ret w.keep ∧
    ∃ h, Piece w w.start.frame q.first h ∧ Piece w h q.normal out ∧
      ∀ j, Piece w h (q.edges j) (target p j h out) := by
  obtain ⟨⟨h,init⟩,start,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨last,normal⟩,done,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨yes,left,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨no,right,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have both : w.legal = true ∧ w.clean init = true := by
    simp only [guard,Bool.and_eq_true] at valid
    split at valid
    · assumption
    · contradiction
  obtain ⟨post,only⟩ := finished start done
  refine ⟨both.1,only,h.frame,⟨rounds start,both.2⟩,post,?_⟩
  intro j
  cases j
  · exact arm_checked start only right
  · exact arm_checked start only left

theorem unroll (ok : check w p = some (out,q)) (bs : List Bool) :
    Piece w w.start.frame (run p q bs) out := by
  obtain ⟨_,_,h,init,normal,each⟩ := checked ok
  apply init.append
  induction bs with
  | nil => exact normal
  | cons j bs ih =>
    have part := each j
    cases dest : p.dest j with
    | caller result => simpa [follow,target,dest] using part
    | loop flow =>
      simp only [target,dest] at part
      cases flow <;> simp only [follow,dest]
      · exact part.append ih
      · exact part.append ih
      · exact part.append normal

-- 清理沿用已证明的跨层返回操作，先移交结果，再按由内到外的顺序清理。
theorem handoff (ok : finish w head test rs r = some (out,cs)) :
    ∃ m body tail, StackRounds.check w.base w.lender head rs = some (m,body) ∧
      cs = body ++ [.block tail .caller] ∧
      Target.unwind m.frame.env r.scopes.flatten (some (r.src,w.ret)) = some tail ∧
      Return.stage m.frame.env r.src w.ret r.scopes.flatten = lower m.frame.env tail ∧
      m.frame.advance tail = some out := by
  obtain ⟨⟨m,body⟩,pass,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail,gen,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨last,exit,done⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at done
  split at done
  case isFalse => contradiction
  cases done
  refine ⟨m,body,tail,pass,rfl,gen,?_,exit⟩
  rw [← Target.handoff,gen]
  rfl

-- 由实际生成并检查过的尾段推出 Move 的前提。局部名列表可以包含原名。
theorem handoff_sound (ok : finish w head test rs r = some (out,cs)) :
    ∃ m body tail s, StackRounds.check w.base w.lender head rs = some (m,body) ∧
      cs = body ++ [.block tail .caller] ∧ m.frame.env r.src = some s ∧
      ∀ h, NoFuture h → project h = m.frame.table →
        ∃ e k, evalWith Heap.step m.frame.env h tail = some (e,k) ∧
          e w.ret = some s ∧ e r.src = none ∧ k.data s = h.data s ∧ k.epoch s = h.epoch s ∧
          Owner.Exit r.scopes.flatten (transfer m.frame.env r.src w.ret) h e k ∧
          OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨m,body,tail,pass,eq,gen,_,advance⟩ := handoff ok
  have outside : w.ret ∉ r.scopes.flatten := by
    intro inside
    simp [Target.unwind,inside] at gen
  have moved : (resolve m.frame.env (.move r.src w.ret)).isSome = true := by
    obtain ⟨_,lo⟩ := Target.lower_of_advance advance
    simp [Target.unwind,outside] at gen
    rw [← gen,lower] at lo
    obtain ⟨v,step,_⟩ := Option.bind_eq_some_iff.mp lo
    exact Option.isSome_iff_exists.mpr ⟨v,step⟩
  obtain ⟨⟨s,bound⟩,vac⟩ := (move_iff ..).mp moved
  refine ⟨m,body,tail,s,pass,eq,bound,?_⟩
  intro h wf entry
  obtain ⟨xs,e,k,built,rest⟩ := Target.kept_result wf (entry.symm ▸ m.frame.owns) bound vac outside
  rw [gen] at built
  cases built
  exact ⟨e,k,rest⟩

private theorem permitted (clean : w.clean cs = true) (seen : Trace cs ops full) :
    ops.all w.permit = true := by
  induction seen with
  | done => rfl
  | pause cut => exact StackCall.inspected (Bool.and_eq_true_iff.mp clean).1 cut
  | next first _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp clean
    rw [List.all_append,StackCall.inspected one first,ih rest]
    rfl

-- 包括调用内、Move 后及各次清理之间的暂停。借入根可写，其余保留实例不变。
theorem prefix_sound {h : Heap} (wf : NoFuture h) (entry : project h = w.start.frame.table)
    (ok : check w p = some (out,q)) (bs : List Bool) (seen : Trace (run p q bs) ops full) :
    ∃ e k, evalWith Heap.step w.start.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧
      Call.Pinned w.start.frame (Lexical.boundary w.arg) h e k [w.root] ∧
      (full = true → e = out.env ∧ project k = out.table) := by
  obtain ⟨typed,clean⟩ := unroll ok bs
  obtain ⟨m,advance,last⟩ := typed seen
  have guarded : ∀ z s, w.start.frame.env z = some s → z ∉ leaves w.arg →
      ∀ j ∈ ops, Borrow.Protect z (decide (z ∉ [w.root])) j := by
    intro z s bound keep j mem
    have allow := List.all_eq_true.mp (permitted clean seen) j mem
    have live : w.keep z = some s := by simp [Context.keep,retained,keep,bound]
    simp only [Context.permit,StackCall.access,Bool.or_eq_true] at allow
    rcases allow with (hidden | read) | write
    · have absent : z ∉ Call.names j := fun hit => by
        have none := List.all_eq_true.mp hidden z hit
        simp [live] at none
      cases j <;> simp [Call.names,touched,Borrow.Protect] at absent ⊢ <;> grind
    · cases j <;> simp [SharedCall.accepts,Borrow.Protect] at read ⊢
    · cases j <;> simp [Borrow.Protect] at write ⊢ <;> grind
  obtain ⟨k,ran,proj,owns,safe,pinned⟩ := Call.stable_with (d := Lexical.boundary w.arg)
    (writable := [w.root]) wf entry (Frame.advance_iff.mp advance) guarded
  exact ⟨_,k,ran,owns,safe,pinned,fun done => last done ▸ ⟨rfl,proj⟩⟩

theorem exit_checked (ok : check w p = some (out,q)) (bs : List Bool)
    (seen : Trace (run p q bs) ops true) :
    ReturnExit.check w.start.frame w.arg w.ret ops = some out := by
  obtain ⟨legal,only,_⟩ := checked ok
  obtain ⟨typed,clean⟩ := unroll ok bs
  obtain ⟨m,advance,last⟩ := typed seen
  simp only [Context.legal,Bool.and_eq_true,Option.isNone_iff_eq_none] at legal
  refine ReturnExit.check_iff.mpr ⟨last rfl ▸ advance,legal.1.1.1.2,?_,only⟩
  intro z mem
  obtain ⟨j,hit,use⟩ := List.mem_flatMap.mp mem
  have allow := List.all_eq_true.mp (permitted clean seen) j hit
  simp only [Context.permit,StackCall.access,Bool.or_eq_true] at allow
  rcases allow with (hidden | read) | write
  · have named : z ∈ Call.names j := by cases j <;> simp [Call.names,touched] at use ⊢ <;> assumption
    simpa [Context.keep] using List.all_eq_true.mp hidden z named
  · cases j <;> simp [SharedCall.accepts,touched] at read use
  · cases j <;> simp [touched] at write use

theorem sound {h : Heap} (wf : NoFuture h) (entry : project h = w.start.frame.table)
    (ok : check w p = some (out,q)) (bs : List Bool) (seen : Trace (run p q bs) ops true) :
    ∃ k s, evalWith Heap.step w.start.frame.env h ops = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧ out.env w.ret = some s ∧
      ReturnExit.Exact w.start.frame w.arg h k (s,k.epoch s) :=
  ReturnExit.sound wf entry (exit_checked ok bs seen)

-- 调用者后段只在唯一出口检查一次，读取各自分支实际交出的值。
theorem resume {h : Heap} {tail : List Instr} {last : Frame []}
    (wf : NoFuture h) (entry : project h = w.start.frame.table)
    (ok : check w p = some (out,q)) (bs : List Bool) (seen : Trace (run p q bs) ops true)
    (after : out.advance tail = some last) :
    ∃ k, evalWith Heap.step w.start.frame.env h (ops ++ tail) = some (last.env,k) ∧
      project k = last.table ∧ OwnOK last.env (project k) ∧ NoFuture k := by
  obtain ⟨m,_,ran,proj,safe,_⟩ := sound wf entry ok bs seen
  have typed := Frame.advance_iff.mp after
  rw [← proj] at typed
  obtain ⟨owns,k,done,final,valid⟩ := Owner.sound safe (proj.symm ▸ out.owns) typed
  refine ⟨k,?_,final,final.symm ▸ owns,valid⟩
  rw [eval_append,ran]
  exact done

end SHITalgebra.Owner.StackReturn
