import SHITalgebra.Derived.L1.L1Control

/-! 允许递归边改变实参和返回实例。每个已特化的入口以直达分支计算出口摘要，
    递归分支只使用下一入口的摘要。比较资源表与分配历史，载荷和世代由实际执行决定。 -/
namespace SHITalgebra.L1.RecChange
open Owner Creation
open Aggregate (Value leaves)
open Unwind (Context Piece Handler)
open Dispatch (Cases Tag)
open E.Capability (Key Trace)

variable {n : Nat}

structure Proc (n : Nat) where
  setup : List Event
  base : Direct.Site
  down : Direct.Site := {}
  target : Fin n
  up : Direct.Site

abbrev Group (n : Nat) := Fin n → Proc n

def Proc.ops (p : Proc n) := p.setup.map Event.instr
def Proc.names (p : Proc n) := bindings p.ops
def Proc.exitNames (p : Proc n) := p.names ++ leaves p.base.into

structure Summary where
  entry : State
  out : State
  direct : List Instr

def summarize (p : Proc n) : Option Summary := do
  let st ← scan {} p.setup
  let (out,ops) ← Direct.lower st p.base
  return ⟨st,out,ops⟩

-- Context 保证两边的所有活名字都在有限名单内。
def same (st : State) (ns : List Name) (out : State) (ms : List Name) :=
  st.history == out.history && (ns ++ ms).all fun x => st.env x == out.env x

variable {st out : State} {ns ms : List Name} {f g : E.State}
  {p : Proc n} {a b : Summary} {defs : Group n} {j : Fin n}

theorem identical (left : Context st ns f) (right : Context out ms g)
    (ok : same st ns out ms = true) : st = out ∧ f = g := by
  obtain ⟨hist,agree⟩ := Bool.and_eq_true_iff.mp ok
  have eq : st.env = out.env := by
    funext x
    by_cases mem : x ∈ ns ++ ms
    · exact beq_iff_eq.mp (List.all_eq_true.mp agree _ mem)
    cases h : st.env x with
    | some slot => exact (mem (List.mem_append_left _ (left.live x slot h))).elim
    | none =>
      cases k : out.env x with
      | some slot => exact (mem (List.mem_append_right _ (right.live x slot k))).elim
      | none => rfl
  have frames : f = g := Frame.same_frame (by rw [left.env,right.env,eq]) (by simp)
  have tables := left.table.symm.trans (frames ▸ right.table : f.table = out.table)
  cases st; cases out
  exact ⟨(State.mk.injEq ..).mpr ⟨eq,tables,beq_iff_eq.mp hist⟩,frames⟩

-- 上层保留的每个名字，在子调用中也必须受保护。共享权限最多向下转交。
def within (p : Proc n) (a : Summary) (mid : State) (site : Direct.Site) :=
  p.names.all fun x =>
    match Direct.keep a.entry p.base x with
    | none => true
    | some slot => Direct.keep mid site x == some slot &&
        (!site.shared.contains x || p.base.shared.contains x)

structure Link where
  down : List Instr
  up : List Instr

def link (p child : Proc n) (a b : Summary) : Option Link := do
  let (mid,down) ← Direct.lower a.entry p.down
  let (out,up) ← Direct.lower b.out p.up
  if same mid (p.names ++ leaves p.down.into) b.entry child.names &&
      same out (child.exitNames ++ leaves p.up.into) a.out p.exitNames &&
      within p a a.entry p.down && within p a b.entry child.base && within p a b.out p.up
    then return ⟨down,up⟩
    else none

def build (defs : Group n) (j : Fin n) : Option (Summary × Link) := do
  let p := defs j
  let child := defs p.target
  let a ← summarize p
  let b ← summarize child
  return (a,← link p child a b)

def checkGroup (defs : Group n) := (List.finRange n).all fun j => (build defs j).isSome

theorem summary (ok : summarize p = some a) :
    scan {} p.setup = some a.entry ∧ Direct.lower a.entry p.base = some (a.out,a.direct) := by
  obtain ⟨_,h,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,step,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨h,step⟩

theorem contexts (ok : summarize p = some a) :
    ∃ f g, Context a.entry p.names f ∧ Context a.out p.exitNames g ∧
      Frame.start.advance p.ops = some f ∧ f.advance a.direct = some g := by
  obtain ⟨setup,base⟩ := summary ok
  obtain ⟨f,entry,start⟩ := Unwind.enter Unwind.start setup
  obtain ⟨g,last,step⟩ := Direct.advance entry base
  exact ⟨f,g,entry,last,start,step⟩

theorem available (ok : checkGroup defs = true) (j : Fin n) :
    ∃ a edge, build defs j = some (a,edge) := by
  simp [checkGroup] at ok
  obtain ⟨⟨a,edge⟩,hit⟩ := Option.isSome_iff_exists.mp (ok j)
  exact ⟨a,edge,hit⟩

variable {edge : Link} {child : Proc n}

theorem built (ok : build defs j = some (a,edge)) :
    let p := defs j
    summarize p = some a ∧ ∃ b, summarize (defs p.target) = some b ∧
      link p (defs p.target) a b = some edge := by
  obtain ⟨_,src,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,dst,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,linked,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨src,_,dst,linked⟩

theorem linked (src : summarize p = some a) (dst : summarize child = some b)
    (ok : link p child a b = some edge) :
    Direct.lower a.entry p.down = some (b.entry,edge.down) ∧
    Direct.lower b.out p.up = some (a.out,edge.up) ∧
    within p a a.entry p.down = true ∧ within p a b.entry child.base = true ∧
    within p a b.out p.up = true := by
  obtain ⟨⟨mid,_⟩,down,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨last,_⟩,up,eq⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i gate
  cases eq
  simp only [Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨left,right⟩,one⟩,two⟩,three⟩ := gate
  obtain ⟨_,_,entry,exit,_⟩ := contexts src
  obtain ⟨_,_,childEntry,childExit,_⟩ := contexts dst
  obtain ⟨_,first,_⟩ := Direct.advance entry down
  obtain ⟨_,second,_⟩ := Direct.advance childExit up
  rw [(identical first childEntry left).1] at down
  rw [(identical second exit right).1] at up
  exact ⟨down,up,one,two,three⟩

def Protects (st : State) (site : Direct.Site) (ops : List Instr) : Prop :=
  ∀ x slot, Direct.keep st site x = some slot → ∀ i ∈ ops,
    Borrow.Protect x true i ∧ (x ∈ Call.names i → i = .read x ∧ x ∈ site.shared)

variable {site : Direct.Site} {xs ys : List Instr}

theorem direct (step : Direct.lower st site = some (out,xs)) : Protects st site xs :=
  fun _ _ kept i mem =>
    Direct.protected_access kept (List.all_eq_true.mp (Direct.lowered step).2.2.2.1 i mem)

theorem Protects.cat (left : Protects st site xs) (right : Protects st site ys) :
    Protects st site (xs ++ ys) := by
  intro x slot keep i mem
  exact (List.mem_append.mp mem).elim (left x slot keep i) (right x slot keep i)

theorem Protects.lift (safe : Protects st site xs)
    (ctx : Context a.entry p.names f) (gate : within p a st site = true) :
    Protects a.entry p.base xs := by
  intro x slot keep i mem
  have bound : a.entry.env x = some slot := by
    unfold Direct.keep at keep
    split at keep
    · contradiction
    · exact keep
  have pass := List.all_eq_true.mp gate x (ctx.live x slot bound)
  simp [keep] at pass
  obtain ⟨protect,reads⟩ := safe x slot pass.1 i mem
  refine ⟨protect,fun use => ?_⟩
  obtain ⟨rfl,shared⟩ := reads use
  exact ⟨rfl,by simpa [shared] using pass.2⟩

-- 每个自然数指定一条有限路径的递归边数。直达分支不会插入递归分支内执行。
def trace (defs : Group n) (j : Fin n) : Nat → Option (List Instr)
  | 0 => do return (← build defs j).1.direct
  | d+1 => do
    let (_,e) ← build defs j
    return e.down ++ (← trace defs (defs j).target d) ++ e.up

theorem advance {mid : State} {ns' : List Name}
    (left : Context st ns f) (right : Context mid ns' g)
    (step : Direct.lower st site = some (mid,xs)) : f.advance xs = some g := by
  obtain ⟨k,ctx,ran⟩ := Direct.advance left step
  have eq : k = g := Frame.same_frame (ctx.env.trans right.env.symm) (by simp)
  exact eq ▸ ran

theorem projected (ok : checkGroup defs = true) (src : summarize (defs j) = some a)
    (first : Context a.entry (defs j).names f) (last : Context a.out (defs j).exitNames g)
    (d : Nat) :
    ∃ ops, trace defs j d = some ops ∧ f.advance ops = some g ∧
      Protects a.entry (defs j).base ops := by
  induction d generalizing j a f g with
  | zero =>
    obtain ⟨_,_,hit⟩ := available ok j
    have eq := (built hit).1
    rw [src] at eq
    cases eq
    have step := (summary src).2
    exact ⟨_,by simp [trace,hit],advance first last step,direct step⟩
  | succ d ih =>
    obtain ⟨_,_,hit⟩ := available ok j
    obtain ⟨eq,b,dst,linkOK⟩ := built hit
    rw [src] at eq
    cases eq
    obtain ⟨down,up,one,two,three⟩ := linked src dst linkOK
    obtain ⟨_,_,entry,exit,_⟩ := contexts dst
    obtain ⟨inner,ran,step,safe⟩ := ih dst entry exit
    have front := advance first entry down
    have back := advance exit last up
    exact ⟨_,by simp [trace,hit,ran],Target.cat (Target.cat front step) back,
      (((direct down).lift first one).cat (safe.lift first two)).cat ((direct up).lift first three)⟩

-- 暂停只走下降段，不执行任何一层的返回代码。用直达分支给出有限扩展，
-- 即使实际选择永远向下，也能验证已经走过的每一段。
def descend (defs : Group n) (j : Fin n) : Nat → Option (List Instr)
  | 0 => some []
  | d+1 => do
    let (_,e) ← build defs j
    return e.down ++ (← descend defs (defs j).target d)

theorem descent (ok : checkGroup defs = true) (j : Fin n) (d : Nat) :
    ∃ front rest, descend defs j d = some front ∧ trace defs j d = some (front ++ rest) := by
  induction d generalizing j with
  | zero =>
    obtain ⟨a,_,hit⟩ := available ok j
    exact ⟨[],a.direct,rfl,by simp [trace,hit]⟩
  | succ d ih =>
    obtain ⟨_,e,hit⟩ := available ok j
    obtain ⟨front,rest,down,full⟩ := ih (defs j).target
    exact ⟨e.down ++ front,rest ++ e.up,by simp [descend,hit,down],
      by simp [trace,hit,full,List.append_assoc]⟩

theorem prefix_safe {part : List Instr} {h : Heap} {d : Nat}
    (ok : checkGroup defs = true) (src : summarize (defs j) = some a)
    (ran : trace defs j d = some xs) (pre : List.IsPrefix part xs)
    (wf : NoFuture h) (proj : project h = a.entry.table) :
    ∃ env k, evalWith Heap.step a.entry.env h part = some (env,k) ∧
      OwnOK env (project k) ∧ NoFuture k ∧
      ∀ x slot, Direct.keep a.entry (defs j).base x = some slot →
        env x = some slot ∧ k.epoch slot = h.epoch slot ∧ k.data slot = h.data slot := by
  obtain ⟨f,_,entry,exit,_⟩ := contexts src
  obtain ⟨_,hit,advance,safe⟩ := projected ok src entry exit d
  rw [ran] at hit
  cases hit
  obtain ⟨rest,rfl⟩ := pre
  have typed := Frame.advance_iff.mp advance
  rw [eval_append] at typed
  obtain ⟨⟨_,_⟩,head,_⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨k,replay,_,owns,valid,intact⟩ := Call.stable_protected
    (d := (defs j).base.boundary a.entry) wf (proj.trans entry.table.symm) head (by
      intro x slot bound outside i mem
      change x ∉ leaves (defs j).base.owned at outside
      have kept : Direct.keep a.entry (defs j).base x = some slot := by
        simp [Direct.keep,outside,← entry.env,bound]
      exact (safe x slot kept i (List.mem_append_left rest mem)).1)
  rw [entry.env] at replay
  refine ⟨_,k,replay,owns,valid,?_⟩
  intro x slot keep
  by_cases owned : x ∈ leaves (defs j).base.owned
  · simp [Direct.keep,owned] at keep
  have bound : f.env x = some slot := by simpa [entry.env,Direct.keep,owned] using keep
  exact intact x slot bound ((Call.reserved_iff bound).mpr owned)

theorem paused {h : Heap} (ok : checkGroup defs = true) (src : summarize (defs j) = some a)
    (wf : NoFuture h) (proj : project h = a.entry.table) (d : Nat) :
    ∃ ops env k, descend defs j d = some ops ∧
      evalWith Heap.step a.entry.env h ops = some (env,k) ∧
      OwnOK env (project k) ∧ NoFuture k ∧
      ∀ x slot, Direct.keep a.entry (defs j).base x = some slot →
        env x = some slot ∧ k.epoch slot = h.epoch slot ∧ k.data slot = h.data slot := by
  obtain ⟨front,rest,down,full⟩ := descent ok j d
  obtain ⟨_,_,safe⟩ := prefix_safe ok src full (show List.IsPrefix front (front ++ rest)
    from ⟨rest,rfl⟩) wf proj
  exact ⟨_,_,_,down,safe⟩

-- 进入下一层时使用实际的堆。入口样本只约束资源表，不得用样本的初值覆盖它。
theorem returned {h : Heap} (ok : checkGroup defs = true) (src : summarize (defs j) = some a)
    (wf : NoFuture h) (proj : project h = a.entry.table) (d : Nat) :
    ∃ ops k, trace defs j d = some ops ∧
      evalWith Heap.step a.entry.env h ops = some (a.out.env,k) ∧
      project k = a.out.table ∧ NoFuture k ∧
      (∀ x ∈ leaves (defs j).base.owned, a.out.env x = none) ∧
      (∀ x slot, Direct.keep a.entry (defs j).base x = some slot →
        a.out.env x = some slot ∧ k.epoch slot = h.epoch slot ∧ k.data slot = h.data slot) ∧
      ∀ slot gen, ReturnBalance.created h k slot gen + ReturnBalance.live h slot gen =
        ReturnBalance.freed h k slot gen + ReturnBalance.live k slot gen := by
  obtain ⟨_,_,entry,exit,_⟩ := contexts src
  obtain ⟨ops,ran,step,_⟩ := projected ok src entry exit d
  have typed := Frame.advance_iff.mp step
  rw [entry.env,entry.table,exit.env,exit.table,← proj] at typed
  have owns := entry.good.owns
  rw [← proj] at owns
  obtain ⟨_,k,replay,same,safe⟩ := Owner.sound wf owns typed
  obtain ⟨_,_,full,_,_,intact⟩ := prefix_safe ok src ran
    (show List.IsPrefix ops ops from ⟨[],List.append_nil _⟩) wf proj
  rw [replay] at full
  cases full
  refine ⟨ops,k,ran,replay,same,safe,(Direct.names entry (summary src).2).1,intact,?_⟩
  intro slot gen
  have adv := ReturnBalance.segment replay
  have old := adv.epoch slot
  have new := adv.birth slot
  have hle : h.epoch slot ≤ ReturnBalance.births h slot := Nat.le_add_right _ _
  have kle : k.epoch slot ≤ ReturnBalance.births k slot := Nat.le_add_right _ _
  unfold ReturnBalance.live ReturnBalance.created ReturnBalance.freed ReturnBalance.mark
  repeat' split
  all_goals omega

structure Program (n : Nat) where
  defs : Group n
  target : Fin n
  after : Loop.Body

def Program.root (u : Program n) := u.defs u.target

structure Plan where
  summary : Summary
  tail : Piece

def compile (host : List Key) (hs : Cases Handler) (u : Program n) : Option Plan := do
  guard (checkGroup u.defs)
  let s ← summarize u.root
  let exits ← Loop.emit s.out u.root.exitNames (Control.finish host hs) u.after
  return ⟨s,← exits ()⟩

def instantiate (u : Program n) (plan : Plan) (ops : List Instr) :=
  (Piece.block (u.root.ops ++ ops)).seq plan.tail

variable {host : List Key} {hs : Cases Handler} {u : Program n} {plan : Plan}

theorem accepted (pass : compile host hs u = some plan) :
    checkGroup u.defs = true ∧ summarize u.root = some plan.summary ∧
      ∃ edges, Loop.emit plan.summary.out u.root.exitNames (Control.finish host hs)
        u.after = some edges ∧ edges () = some plan.tail := by
  obtain ⟨_,group,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,src,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,body,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,edge,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  unfold guard at group
  split at group
  · exact ⟨by assumption,src,_,body,edge⟩
  · contradiction

theorem checked (pass : compile host hs u = some plan) (d : Nat) :
    ∃ ops, trace u.defs u.target d = some ops ∧
      (let piece := instantiate u plan ops
       E.Capability.check host piece.code = some piece.plan) ∧
      ∃ g, Context plan.summary.out u.root.exitNames g ∧
        Frame.start.advance (u.root.ops ++ ops) = some g := by
  obtain ⟨ok,src,_,body,edge⟩ := accepted pass
  obtain ⟨_,_,entry,exit,setup,_⟩ := contexts src
  obtain ⟨ops,ran,step,_⟩ := projected ok (j := u.target) src entry exit d
  have head := Target.cat setup step
  have tail := Loop.emitted exit Control.finish_ok body () _ edge
  have valid := (Unwind.block_checked head).seq tail
  exact ⟨ops,ran,E.Capability.checked.mpr ⟨E.Program.check_iff.mpr valid.resource,valid.grants⟩,
    _,exit,head⟩

-- 容器的具体指令可以细化抽象调用。只需复原同一出口并通过 E 检查，
-- 后段的结果交接和最终清理即可共用。
theorem execution_from {t : Tag} {v : Value} {ks : List Key} {ops : List Instr}
    (pass : compile host hs u = some plan)
    (check : E.Capability.check host (instantiate u plan ops).code =
      some (instantiate u plan ops).plan)
    (ctx : Context plan.summary.out u.root.exitNames g)
    (step : Frame.start.advance (u.root.ops ++ ops) = some g)
    (path : Loop.Route u.after xs (.ret t v)) (use : Run (hs.get t).body ys ks) :
    ∃ tail names, Resume.source tail = xs ∧
      Unwind.Complete host (instantiate u plan ops) (hs.get t) v names
        ((u.root.ops ++ ops) ++ tail) ys ks := by
  obtain ⟨_,_,_,body,edge⟩ := accepted pass
  obtain ⟨_,_,_,tail,_,last,source,advance,done,extend⟩ := Loop.selected ctx body path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  refine ⟨tail,_,source,Unwind.complete_from check (Resume.dedup last)
    (Target.cat step advance) closed ?_ use⟩
  intro work keys seen
  obtain ⟨_,hit,traceOK⟩ := extend () work keys ⟨exit,rfl,seen⟩
  rw [edge] at hit
  cases hit
  rw [List.append_assoc]
  exact Trace.next (ks := []) (.resource .done) traceOK

theorem execution {t : Tag} {v : Value} {ks : List Key}
    (pass : compile host hs u = some plan) (d : Nat)
    (path : Loop.Route u.after xs (.ret t v)) (use : Run (hs.get t).body ys ks) :
    ∃ ops tail names, trace u.defs u.target d = some ops ∧ Resume.source tail = xs ∧
      Unwind.Complete host (instantiate u plan ops) (hs.get t) v names
        ((u.root.ops ++ ops) ++ tail) ys ks := by
  obtain ⟨ops,ran,check,_,ctx,step⟩ := checked pass d
  obtain ⟨tail,names,done⟩ := execution_from pass check ctx step path use
  exact ⟨ops,tail,names,ran,done⟩

end SHITalgebra.L1.RecChange
