import SHITalgebra.Derived.L1.L1Calls

/-! 调用点可出现在任意控制流位置。静态投影按调用点检查，有限路径按每次
    实际调用的结果回放。同一循环中的两次调用可以选择不同的递归深度。 -/
namespace SHITalgebra.L1.CallFlow
open Owner Creation
open Calls (Request Proc allowed)
open Unwind (Context Handler Piece)
open Loop (Exit)
open Owner.Dispatch (Cases)
open E.Capability (Key)

inductive Body (n : Nat) where
  | leave (dest : Exit)
  | step (events : List Event) (rest : Body n)
  | direct (site : Direct.Site) (rest : Body n)
  | call (r : Request n) (rest : Body n)
  | branch (x : Name) (yes no : Body n)
  | scope (inner next : Body n)
  | loop (x : Name) (inner next : Body n)

variable {n : Nat}

def Body.projected : Body n → Loop.Body
  | .leave d => .leave d
  | .step es rest => .step es rest.projected
  | .direct site rest => .direct site rest.projected
  | .call r rest => .step [.write r.arg 0] rest.projected
  | .branch x a b => .branch x a.projected b.projected
  | .scope a b => .scope a.projected b.projected
  | .loop x a b => .loop x a.projected b.projected

structure Point where
  st : State
  names : List Name
  frame : E.State

def start : Point := ⟨{},[],Frame.start⟩
def Point.OK (p : Point) := Context p.st p.names p.frame

def Point.advance (p : Point) (es : List Event) : Option Point := do
  let st ← scan p.st es
  let ops := es.map Event.instr
  return ⟨st,p.names ++ bindings ops,← p.frame.advance ops⟩

def Point.invoke (p : Point) (site : Direct.Site) : Option (Point × List Instr) := do
  let (mid,ops) ← Direct.lower p.st site
  let g ← p.frame.advance ops
  return (⟨mid,p.names ++ Aggregate.leaves site.into,g⟩,ops)

-- 局部返回和循环回边的恢复由 Loop.emit 检查。后段沿用入口状态。
def sites (p : Point) : Body n → Bool
  | .leave _ => true
  | .step es rest => ((p.advance es).map fun q => sites q rest).getD false
  | .direct site rest => ((p.invoke site).map fun q => sites q.1 rest).getD false
  | .call r rest => allowed p.frame p.st r && sites p rest
  | .branch _ a b | .scope a b | .loop _ a b => sites p a && sites p b

structure Program (n : Nat) where
  defs : Fin n → Proc n
  body : Body n

def Program.group (u : Program n) : Recursion.Group n := fun i => (u.defs i).lower

def compile (host : List Key) (hs : Cases Handler) (u : Program n) : Option Piece :=
  if RecursiveArg.checkGroup u.group && sites start u.body then
    Control.compile host hs u.body.projected
  else none

variable {host : List Key} {hs : Cases Handler} {u : Program n} {piece : Piece}

theorem accepted (pass : compile host hs u = some piece) :
    RecursiveArg.checkGroup u.group = true ∧ sites start u.body = true ∧
    Control.compile host hs u.body.projected = some piece := by
  unfold compile at pass
  split at pass
  · rename_i ok
    exact ⟨(Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2,pass⟩
  · contradiction

theorem checked (pass : compile host hs u = some piece) :
    E.Capability.check host piece.code = some piece.plan :=
  Control.checked (accepted pass).2.2

-- Line 只记录一条有限源路径，尚未插入清理。close 标出应当恢复入口的边。
inductive Line (n : Nat) where
  | block (es : List Event)
  | direct (site : Direct.Site)
  | read (x : Name)
  | call (r : Request n) (bits : List Bool)
  | seq (front rest : Line n)
  | close (inner : Line n)

inductive Route : Body n → Line n → Exit → Prop where
  | leave : Route (.leave d) (.block []) d
  | step : Route rest b d → Route (.step es rest) (.seq (.block es) b) d
  | direct : Route rest b d → Route (.direct site rest) (.seq (.direct site) b) d
  | call : Route rest b d → Route (.call r rest) (.seq (.call r bits) b) d
  | left : Route l a d → Route (.branch x l r) (.seq (.read x) a) d
  | right : Route r b d → Route (.branch x l r) (.seq (.read x) b) d
  | jump : Route inner a d → d ≠ .jump .fallthrough → Route (.scope inner next) a d
  | resume : Route inner a (.jump .fallthrough) → Route next b d →
      Route (.scope inner next) (.seq (.close a) b) d
  | loopStop : Route next b d → Route (.loop x inner next) (.seq (.read x) b) d
  | loopBreak : Route inner a (.jump .breakLoop) → Route next b d →
      Route (.loop x inner next) (.seq (.read x) (.seq (.close a) b)) d
  | loopReturn : Route inner a (.ret t v) →
      Route (.loop x inner next) (.seq (.read x) a) (.ret t v)
  | loopAgain : Route inner a (.jump flow) → flow ≠ .breakLoop →
      Route (.loop x inner next) b d →
      Route (.loop x inner next) (.seq (.read x) (.seq (.close a) b)) d

inductive Chunk (n : Nat) where
  | block (ops : List Instr)
  | call (p : Point) (r : Request n) (bits : List Bool)

def prepare (p : Point) : Line n → Option (Point × List (Chunk n))
  | .block es => return (← p.advance es,[.block (es.map Event.instr)])
  | .direct site => do
    let (q,ops) ← p.invoke site
    return (q,[.block ops])
  | .read x => some (p,[.block [.read x]])
  | .call r bits => some (p,[.call p r bits])
  | .seq a b => do
    let (q,xs) ← prepare p a
    let (z,ys) ← prepare q b
    return (z,xs ++ ys)
  | .close a => do
    let (q,xs) ← prepare p a
    let clean ← Resume.restore p.st p.names q.st q.names
    return (p,xs ++ [.block clean])

inductive Chain : E.State → List (Chunk n) → E.State → Prop where
  | nil : Chain f [] f
  | block : f.advance ops = some g → Chain g cs z → Chain f (.block ops :: cs) z
  | call {p : Point} : p.OK → allowed p.frame p.st r = true → Chain p.frame cs z →
      Chain p.frame (.call p r bits :: cs) z

variable {f g z : E.State} {cs ds : List (Chunk n)} {p q : Point} {a b : Line n}

theorem Chain.cat (l : Chain f cs g) (r : Chain g ds z) : Chain f (cs ++ ds) z := by
  induction l with
  | nil => exact r
  | block ok _ ih => exact .block ok (ih r)
  | call ctx ok _ ih => exact .call ctx ok (ih r)

def Built (p : Point) (a : Line n) (q : Point) :=
  q.OK ∧ ∃ cs, prepare p a = some (q,cs) ∧ Chain p.frame cs q.frame

theorem Built.seq {m : Point} (l : Built p a m) (r : Built m b q) : Built p (.seq a b) q := by
  obtain ⟨_,_,lhs,xs⟩ := l
  obtain ⟨ctx,_,rhs,ys⟩ := r
  exact ⟨ctx,_,by simp [prepare,lhs,rhs],xs.cat ys⟩

theorem Built.close (ctx : p.OK) (hit : Built p a q)
    (ok : Resume.restore p.st p.names q.st q.names = some ops) : Built p (.close a) p := by
  obtain ⟨inner,_,left,xs⟩ := hit
  exact ⟨ctx,_,by simp [prepare,left,ok],xs.cat (.block (Resume.restored ctx inner ok).2 .nil)⟩

theorem test (ctx : p.OK) (ok : (p.st.env x).isSome = true) :
    Built p (.read x : Line n) p :=
  ⟨ctx,_,rfl,.block (Unwind.read_step ctx ok) .nil⟩

theorem events {es : List Event} (ctx : p.OK) (scanOK : scan p.st es = some out) :
    ∃ q, q.st = out ∧ q.names = p.names ++ bindings (es.map Event.instr) ∧
      p.advance es = some q ∧ Built p (.block es : Line n) q := by
  obtain ⟨g,inner,step⟩ := Unwind.enter ctx scanOK
  have h : p.advance es = some ⟨out,p.names ++ bindings (es.map Event.instr),g⟩ := by
    simp [Point.advance,scanOK,step]
  exact ⟨_,rfl,rfl,h,inner,_,by simp [prepare,h],.block step .nil⟩

variable {α : Type} {k : Loop.KontAt α} {edges : Loop.EdgesAt α}
  {d : Exit} {body : Body n}

-- 逐条路径恢复每个调用点的真实资源环境。循环体只需静态通过一次。
theorem located (route : Route body a d) (ctx : p.OK) (ok : sites p body = true)
    (pass : Loop.emit p.st p.names k body.projected = some edges) :
    ∃ q, Built p a q ∧ ∃ edge, k d q.st q.names = some edge := by
  induction route generalizing α p with
  | leave =>
    have same : p.advance [] = some p := by
      have empty : p.frame.advance [] = some p.frame := Frame.advance_iff.mpr rfl
      simp [Point.advance,scan,bindings,empty]
    exact ⟨p,⟨ctx,[.block []],by simp [prepare,same],.block (Frame.advance_iff.mpr rfl) .nil⟩,
      edges,pass⟩
  | step _ ih =>
    rw [Body.projected,Loop.emit] at pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨m,st,ns,next,front⟩ := events (n := n) ctx scanOK
    simp only [sites,next,Option.map_some,Option.getD_some] at ok
    rw [← st,← ns] at tail
    obtain ⟨_,rest,last⟩ := ih front.1 ok tail
    exact ⟨_,front.seq rest,last⟩
  | @direct _ _ _ site _ ih =>
    rw [Body.projected,Loop.emit] at pass
    obtain ⟨⟨m,xs⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨g,inner,step⟩ := Direct.advance ctx call
    let next : Point := ⟨m,p.names ++ Aggregate.leaves site.into,g⟩
    have hit : p.invoke site = some (next,xs) := by simp [Point.invoke,call,step,next]
    have front : Built p (.direct site : Line n) next :=
      ⟨inner,[.block xs],by simp [prepare,hit],.block step .nil⟩
    simp only [sites,hit,Option.map_some,Option.getD_some] at ok
    obtain ⟨_,rest,last⟩ := ih front.1 ok tail
    exact ⟨_,front.seq rest,last⟩
  | @call _ _ _ r bits _ ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    have one : Calls.Writes [r] [.write r.arg 0] := .cons .nil
    have good := one.stable ctx (by simp [show allowed p.frame p.st r = true from yes])
    rw [Body.projected,Loop.emit,good.1] at pass
    obtain ⟨_,eq,pass⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    simp only [good.2,List.append_nil] at pass
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,rest,last⟩ := ih ctx more tail
    have front : Built p (.call r bits) p := ⟨ctx,_,rfl,.call ctx yes .nil⟩
    exact ⟨_,front.seq rest,last⟩
  | left _ ih | right _ ih =>
    rw [Body.projected,Loop.emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,r,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    first | have found := ih ctx yes l | have found := ih ctx no r
    obtain ⟨_,rest,last⟩ := found
    exact ⟨_,(test ctx live).seq rest,last⟩
  | @jump _ _ d _ _ ne ih =>
    rw [Body.projected,Loop.emit] at pass
    obtain ⟨_,front,edge,hit⟩ := ih ctx (Bool.and_eq_true_iff.mp ok).1 pass
    refine ⟨_,front,edge,?_⟩
    cases d with
    | ret => exact hit
    | jump flow => cases flow <;> first | contradiction | exact hit
  | resume _ _ ih jh =>
    rw [Body.projected,Loop.emit] at pass
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,front,_,hit⟩ := ih ctx yes pass
    obtain ⟨_,done,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,rest,last⟩ := jh ctx no tail
    exact ⟨_,(front.close ctx done).seq rest,last⟩
  | loopStop _ ih =>
    rw [Body.projected,Loop.emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,rest,last⟩ := ih ctx (Bool.and_eq_true_iff.mp ok).2 tail
    exact ⟨_,(test ctx live).seq rest,last⟩
  | loopReturn _ ih =>
    rw [Body.projected,Loop.emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,inner,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,rest,_,hit⟩ := ih ctx (Bool.and_eq_true_iff.mp ok).1 inner
    obtain ⟨_,fin,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨_,(test ctx live).seq rest,_,fin⟩
  | loopBreak _ _ ih jh | loopAgain _ _ _ ih jh =>
    have orig := pass
    rw [Body.projected,Loop.emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,inner,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,front,_,hit⟩ := ih ctx yes inner
    obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp hit
    first | have found := jh ctx no tail | have found := jh ctx ok orig
    obtain ⟨_,rest,last⟩ := found
    exact ⟨_,(test ctx live).seq ((front.close ctx done).seq rest),last⟩

inductive Outcome (n : Nat) where
  | done (heap : Heap) (ops : List Instr)
  | paused (caller : RecursiveArg.Arg) (active : RecursiveArg.State n)

def prepend (ops : List Instr) : Outcome n → Outcome n
  | .done h ys => .done h (ops ++ ys)
  | .paused caller active => .paused caller active

-- 参考执行只在调用返回后继续。每次调用都从当时的堆读取参数。
def run (group : Recursion.Group n) (env : Env) (h : Heap) : List (Chunk n) → Option (Outcome n)
  | [] => some (.done h [])
  | .block ops :: rest => do
    let (next,k) ← evalWith Heap.step env h ops
    return prepend ops (← run group next k rest)
  | .call atSite r bits :: rest => do
    match ← Calls.run group atSite.frame atSite.st h [bits] [r] with
    | .paused caller active => return .paused caller active
    | .done k es => return prepend (es.map Event.instr) (← run group env k rest)

def Safe (f : E.State) (h : Heap) (g : E.State) : Outcome n → Prop
  | .paused caller active =>
    ∃ (front : List Instr) (site : Point) (heap : Heap) (r : Request n),
      f.advance front = some site.frame ∧
      evalWith Heap.step f.env h front = some (site.frame.env,heap) ∧
      site.OK ∧ allowed site.frame site.st r = true ∧
      NoFuture heap ∧ project heap = site.frame.table ∧
      Calls.Safe site.frame heap [r] (.paused caller active)
  | .done last ops =>
    f.advance ops = some g ∧ evalWith Heap.step f.env h ops = some (g.env,last) ∧
    NoFuture last ∧ project last = g.table

variable {h last : Heap} {ops : List Instr} {out : Outcome n} {group : Recursion.Group n}

theorem before (step : f.advance ops = some g)
    (ran : evalWith Heap.step f.env h ops = some (g.env,last))
    (tail : Safe g last z out) : Safe f h z (prepend ops out) := by
  cases out with
  | paused =>
    obtain ⟨xs,site,k,r,next,exec,ok⟩ := tail
    exact ⟨ops ++ xs,site,k,r,Target.cat step next,by rw [eval_append,ran]; exact exec,ok⟩
  | done =>
    obtain ⟨next,exec,wf,same⟩ := tail
    exact ⟨Target.cat step next,by rw [eval_append,ran]; exact exec,wf,same⟩

theorem run_safe (good : RecursiveArg.checkGroup group = true) (path : Chain f cs g)
    (wf : NoFuture h) (entry : project h = f.table) :
    ∃ out, run group f.env h cs = some out ∧ Safe f h g out := by
  induction path generalizing h with
  | nil => exact ⟨_,rfl,Frame.advance_iff.mpr rfl,rfl,wf,entry⟩
  | @block m rest z f xs step _ ih =>
    have typed := Frame.advance_iff.mp step
    have owns := f.owns
    rw [← entry] at typed owns
    obtain ⟨_,k,ran,same,safe⟩ := Owner.sound wf owns typed
    obtain ⟨_,tail,ok⟩ := ih safe same
    exact ⟨_,by simp [run,ran,tail],before step ran ok⟩
  | @call r rest z bits p ctx yes _ ih =>
    have valid : [r].all (allowed p.frame p.st) = true := by simp [yes]
    obtain ⟨reply,hit,post⟩ := Calls.run_safe good valid wf entry [bits]
    cases reply with
    | paused caller active =>
      exact ⟨.paused caller active,by simp [run,hit],[],p,h,r,Frame.advance_iff.mpr rfl,
        rfl,ctx,yes,wf,entry,post⟩
    | done k es =>
      obtain ⟨writes,exec,same,safe,_⟩ := post
      obtain ⟨scanOK,_⟩ := writes.stable ctx valid
      obtain ⟨m,inner,step⟩ := Unwind.enter ctx scanOK
      have eq : m = p.frame := Frame.same_frame (inner.env.trans (Context.env ctx).symm) (by simp)
      subst m
      obtain ⟨_,tail,ok⟩ := ih safe same
      exact ⟨_,by simp [run,hit,tail],before step exec ok⟩

def observe (u : Program n) (a : Line n) : Option (Point × Outcome n) := do
  let (q,cs) ← prepare start a
  return (q,← run u.group empty {} cs)

theorem prefix_safe (pass : compile host hs u = some piece) (path : Route u.body a d) :
    ∃ q out, observe u a = some (q,out) ∧ q.OK ∧ Safe Frame.start {} q.frame out ∧
      ∃ edge, Control.finish host hs d q.st q.names = some edge := by
  obtain ⟨good,sitesOK,built⟩ := accepted pass
  obtain ⟨_,ready,_⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨q,⟨ctx,cs,prepared,chain⟩,edge⟩ := located (p := start) path Unwind.start sitesOK ready
  have wf : NoFuture {} := by intro x s gen hit; cases hit
  obtain ⟨out,ran,safe⟩ := run_safe good chain wf (by rfl)
  change run u.group empty {} cs = some out at ran
  exact ⟨q,out,by simp [observe,prepared,ran],ctx,safe,edge⟩

-- 具体写回可能逐轮不同。把所选路径和函数出口拼成一条独立可验的 E 计划。
def finish (host : List Key) (hs : Cases Handler) (q : Point)
    (t : Dispatch.Tag) (v : Aggregate.Value) (ops : List Instr) : Option Piece := do
  return (Piece.block ops).seq (← Unwind.close host q.st q.names.eraseDups v (hs.get t))

theorem execution {t : Dispatch.Tag} {v : Aggregate.Value} {ys : List Instr} {ks : List Key}
    (pass : compile host hs u = some piece) (path : Route u.body a (.ret t v))
    (ran : observe u a = some (q,.done h ops)) (use : Run (hs.get t).body ys ks) :
    Owner.run ops = some (q.frame.env,h) ∧
    ∃ actual, finish host hs q t v ops = some actual ∧
      E.Capability.check host actual.code = some actual.plan ∧
      Unwind.Complete host actual (hs.get t) v q.names.eraseDups ops ys ks := by
  obtain ⟨_,_,eq,ctx,safe,_,edge⟩ := prefix_safe pass path
  rw [ran] at eq
  cases eq
  obtain ⟨step,exec,_⟩ := safe
  obtain ⟨exit,closed,_⟩ := Option.bind_eq_some_iff.mp edge
  have dedup := Resume.dedup ctx
  have ok := (Unwind.block_checked step).seq (Unwind.closed_exit dedup closed)
  let actual := (Piece.block ops).seq exit
  have check : E.Capability.check host actual.code = some actual.plan :=
    E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩
  refine ⟨exec,actual,by simp [finish,closed,actual],check,?_⟩
  apply Unwind.complete_from check dedup step closed _ use
  exact fun _ _ trace => E.Capability.Trace.next (ks := []) (.resource .done) trace

-- 对照静态源路径与具体执行。去掉生成的清理并隐藏写入数值后，
-- 每次读写的名字、次数、位置及其余指令必须完全一致。
def Line.source : Line n → List Instr
  | .block es => es.map Event.instr
  | .direct site => site.source
  | .read x => [.read x]
  | .call r _ => [.write r.arg 0]
  | .seq l r => l.source ++ r.source
  | .close l => l.source

theorem Route.projected (path : Route body a d) : Loop.Route body.projected a.source d := by
  induction path with
  | leave => exact .leave
  | step _ ih => exact .step ih
  | direct _ ih => exact .direct ih
  | call _ ih => exact .step ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | jump _ ne ih => exact .jump ih ne
  | resume _ _ ih jh => exact .resume ih jh
  | loopStop _ ih => exact .loopStop ih
  | @loopBreak _ a _ _ _ _ _ _ ih jh =>
    exact Loop.Route.loopBreak (front := a.source) ih jh
  | loopReturn _ ih => exact .loopReturn ih
  | loopAgain _ ne _ ih jh =>
    have found := Loop.Route.loopAgain ih ne jh
    exact found

def Chunk.template : Chunk n → List Instr
  | .block xs => xs
  | .call _ r _ => [.write r.arg 0]

theorem source_prepared (ready : prepare p a = some (q,cs)) :
    Resume.source (cs.flatMap Chunk.template) = a.source := by
  induction a generalizing p q cs with
  | block es =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ready
    cases eq
    simpa [Chunk.template,Line.source] using Resume.source_events es
  | direct site =>
    obtain ⟨⟨_,_⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp ready
    cases eq
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simpa [Chunk.template,Line.source] using Direct.source call
  | read | call => cases ready; rfl
  | seq _ _ ih jh =>
    obtain ⟨⟨_,_⟩,l,more⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨⟨_,_⟩,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [List.flatMap_append,Resume.source_append,ih l,jh r]
    rfl
  | close _ ih =>
    obtain ⟨⟨_,_⟩,l,more⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_,clean,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp [Resume.source_append,ih l,Chunk.template,Resume.source_restore clean,Line.source]

def mask : Instr → Instr
  | .write x _ => .write x 0
  | i => i

theorem source_run (good : RecursiveArg.checkGroup group = true) (path : Chain f cs g)
    (wf : NoFuture h) (entry : project h = f.table)
    (ran : run group f.env h cs = some (.done last ops)) :
    (Resume.source ops).map mask = (Resume.source (cs.flatMap Chunk.template)).map mask := by
  induction path generalizing h ops with
  | nil => cases ran; rfl
  | @block m rest z f xs step _ ih =>
    have typed := Frame.advance_iff.mp step
    have owns := f.owns
    rw [← entry] at typed owns
    obtain ⟨_,_,exec,same,safe⟩ := Owner.sound wf owns typed
    rw [run,exec] at ran
    obtain ⟨_,eq,more⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    obtain ⟨out,hit,eq⟩ := Option.bind_eq_some_iff.mp more
    cases out <;> cases eq
    rw [Resume.source_append,List.map_append,ih safe same hit,List.flatMap_cons,
      Resume.source_append,List.map_append]
    rfl
  | @call r rest z bits p ctx yes _ ih =>
    have valid : [r].all (allowed p.frame p.st) = true := by simp [yes]
    obtain ⟨reply,hit,post⟩ := Calls.run_safe good valid wf entry [bits]
    rw [run,hit] at ran
    obtain ⟨_,eq,more⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    cases reply with
    | paused => cases more
    | done k es =>
      obtain ⟨writes,_,same,safe,_⟩ := post
      obtain ⟨out,ret,eq⟩ := Option.bind_eq_some_iff.mp more
      cases out <;> cases eq
      cases writes with
      | cons rest =>
        cases rest
        rw [Resume.source_append,List.map_append,ih safe same ret,List.flatMap_cons,
          Resume.source_append,List.map_append]
        rfl

theorem correspondence (pass : compile host hs u = some piece) (path : Route u.body a d)
    (ran : observe u a = some (q,.done h ops)) :
    Loop.Route u.body.projected a.source d ∧ (Resume.source ops).map mask = a.source.map mask := by
  obtain ⟨good,sitesOK,built⟩ := accepted pass
  obtain ⟨_,ready,_⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,⟨_,cs,prepared,chain⟩,_⟩ := located (p := start) path Unwind.start sitesOK ready
  rw [observe,prepared] at ran
  obtain ⟨_,eq,more⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have wf : NoFuture {} := by intro x s gen bad; cases bad
  exact ⟨path.projected,by rw [source_run good chain wf (by rfl) hit,source_prepared prepared]⟩

-- 同一条源路径在原静态计划和实例化路径上均能完整交接、清理。
theorem paired {t : Dispatch.Tag} {v : Aggregate.Value} {ys : List Instr} {ks : List Key}
    (pass : compile host hs u = some piece) (path : Route u.body a (.ret t v))
    (ran : observe u a = some (q,.done h ops)) (use : Run (hs.get t).body ys ks) :
    ∃ actual projected names,
      finish host hs q t v ops = some actual ∧
      Unwind.Complete host actual (hs.get t) v q.names.eraseDups ops ys ks ∧
      Unwind.Complete host piece (hs.get t) v names projected ys ks ∧
      (Resume.source ops).map mask = (Resume.source projected).map mask := by
  obtain ⟨_,actual,hit,_,done⟩ := execution pass path ran use
  obtain ⟨route,same⟩ := correspondence pass path ran
  obtain ⟨xs,ns,src,full⟩ := Control.execution (accepted pass).2.2 route use
  exact ⟨actual,xs,ns,hit,done,full,by rw [src]; exact same⟩

end SHITalgebra.L1.CallFlow
