import SHITalgebra.Derived.L1.L1Result
import SHITalgebra.Derived.Data.ResultExit
import SHITalgebra.Core.Storage.Split

/-! 退出任意多层仍活动的词法作用域。一次交接整个返回包，随后按实例创建
    逆序清理。这里的整槽只有普通释放，处理器可以使用 L1 的带授权语句。 -/
namespace SHITalgebra.L1.Unwind
open Owner Creation Bundle
open Owner.Dispatch (Tag Cases)
open E.Capability (Key Code Trace)

-- 资源投影仍保留 Move 和名字。ResultExit 的槽级代码擦除了 Move。
def unwind (st : State) (ns : List Name) (fs : Fields) : Option (State × List Instr) := do
  let (out,_) ← ResultExit.emit st ns {fields := fs}
  let order := owners st.env ns st.history.created.reverse
  let env ← moveAll st.env order fs
  return (out,moves fs ++ cleanup env order)

variable {st out : State} {ns : List Name} {fs : Fields} {xs : List Instr} {h : Heap}

-- 具名指令降到槽级后，恰好等于依赖检查器核准的操作序列。
theorem bridge (ok : OK st) (pass : unwind st ns fs = some (out,xs)) :
    evalWith Table.step st.env st.table xs = some (out.env,out.table) ∧
    ∃ ops, ResultExit.emit st ns {fields := fs} = some (out,ops) ∧
      Owner.lower st.env xs = some (out.env,ops) ∧ finish st ns fs = some (out,ops) := by
  obtain ⟨⟨last,ops⟩,emit,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨env,moved,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have copy := emit
  simp [ResultExit.emit,ResultExit.Branch.locals,scan,Owner.lower,bindings] at copy
  obtain ⟨⟨_,_⟩,closed,eq⟩ := Option.bind_eq_some_iff.mp copy
  cases eq
  have finished := (Aggregate.checked closed).2.2
  obtain ⟨⟨e,code⟩,gen,tail⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨u,ran,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have movedCode := (moveAll_sound ok.owns moved).1
  simp only [generate] at gen
  split at gen
  case isFalse => contradiction
  obtain ⟨env',also,more⟩ := Option.bind_eq_some_iff.mp gen
  rw [moved] at also
  cases also
  obtain ⟨⟨_,_⟩,clean,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,gate⟩ := Option.bind_eq_some_iff.mp more
  split at gate
  case isFalse => contradiction
  cases gate
  exact ⟨by simp [evalWith,lower_append,movedCode,clean,ran],
    _,emit,by simp [lower_append,movedCode,clean],finished⟩

theorem delivered (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : unwind st ns fs = some (out,xs)) :
    OK out ∧ ∃ k, evalWith Heap.step st.env h xs = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧ ResultExit.Delivered st h ns fs out k := by
  obtain ⟨_,ops,emit,lo,_⟩ := bridge ok pass
  obtain ⟨good,mid,before,k,scanned,body,ran,same,safe,done⟩ :=
    ResultExit.emit_sound ok wf proj emit
  change some st = some mid at scanned
  cases scanned
  change some (st.env,h) = some (st.env,before) at body
  cases body
  exact ⟨good,k,by simp [evalWith,lo,ran],same,safe,
    by simpa [ResultExit.Branch.locals,bindings] using done⟩

-- 字段交接只允许使用局部拥有的资源。遗漏任意层局部分配器都会违反这一结论。
theorem ancestor {x y z : Name} {s parent : Slot}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : unwind st ns fs = some (out,xs)) (field : (x,y) ∈ fs)
    (child : st.env x = some s) (needs : Needs st.history.links s parent)
    (owner : st.env z = some parent) (inside : z ∈ ns) :
    z ∈ fs.map Prod.fst := by
  obtain ⟨_,_,_,_,_,done⟩ := delivered ok wf proj pass
  exact ResultExit.exports_ancestor done field child needs owner inside

-- 每个检查点把带分配历史的表与 E 的所有者帧对应起来。ns 覆盖所有活名字。
structure Context (st : State) (ns : List Name) (f : E.State) : Prop where
  good : OK st
  env : f.env = st.env
  table : f.table = st.table
  live : ∀ x s, st.env x = some s → x ∈ ns
  heap : ∃ h, NoFuture h ∧ project h = st.table

variable {f : E.State} {host : List Key} {events : List Event}

def cursor (st : Creation.State) (f : E.State) : E.Dep.Renew.Cursor :=
  ⟨f,st.history.links,st.history.allocators⟩

theorem Context.cursor_ok (ctx : Context st ns f) : E.Dep.Renew.OK (cursor st f) := by
  have book := ctx.good.recorded
  constructor
  · intro c p h
    change f.table.live c = true
    rw [ctx.table]
    exact book.child h
  · change Bundle.Valid st.history.links f.table
    rw [ctx.table]
    exact book.valid
  · intro p h
    change f.table.live p = true
    rw [ctx.table]
    exact book.current p h

theorem start : Context {} [] Frame.start := by
  refine ⟨start_ok,rfl,rfl,by simp [empty],{},?_,rfl⟩
  intro a s g h
  cases h

theorem advance {more : List Name} (ctx : Context st ns f)
    (good : OK out) (typed : evalWith Table.step st.env st.table xs = some (out.env,out.table))
    (covers : ∀ x s, out.env x = some s → x ∈ more) :
    ∃ g, Context out more g ∧ f.advance xs = some g := by
  obtain ⟨heap,wf,proj⟩ := ctx.heap
  have owns := ctx.good.owns
  have concrete := typed
  rw [← proj] at concrete owns
  obtain ⟨_,k,_,same,safe⟩ := Owner.sound wf owns concrete
  let g : E.State := ⟨out.env,out.table,good.owns,fun a absent =>
    (frame_effect typed).2 a (by rw [← ctx.table]; exact f.covers a absent)⟩
  rw [← ctx.env,← ctx.table] at typed
  exact ⟨g,⟨good,rfl,rfl,covers,k,safe,same⟩,Frame.advance_iff.mpr typed⟩

theorem enter (ctx : Context st ns f) (pass : scan st events = some out) :
    ∃ g, Context out (ns ++ bindings (events.map Event.instr)) g ∧
      f.advance (events.map Event.instr) = some g := by
  obtain ⟨good,typed⟩ := scan_sound ctx.good pass
  apply advance ctx good typed
  intro x s bound
  obtain ⟨⟨_,_⟩,lo,tail⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact List.mem_append.mpr ((binding_origin lo bound).elim
    (fun h => .inr h) (fun h => .inl (ctx.live _ _ h)))

theorem leave (ctx : Context st ns f) (pass : unwind st ns fs = some (out,xs)) :
    ∃ g, Context out (fs.map Prod.snd) g ∧ f.advance xs = some g := by
  obtain ⟨typed,_,_,_,done⟩ := bridge ctx.good pass
  obtain ⟨k,wf,proj⟩ := ctx.heap
  obtain ⟨good,origin,_⟩ := finish_sound ctx.good wf proj done
  exact advance ctx good typed fun x s hit =>
    (origin x s hit).resolve_right (fun h => h.1 (ctx.live _ _ h.2))

theorem cleared (ctx : Context st [] f) : f = Frame.start := by
  apply Frame.same_frame _ (by simp)
  funext x
  rw [ctx.env]
  cases h : st.env x with
  | none => rfl
  | some s => exact (List.not_mem_nil (ctx.live x s h)).elim

-- 返回值和接收模式按相同树形逐字段配对，不能靠截短 zip 丢掉字段。
open Aggregate (Value)

def connect : Value → Value → Option Fields
  | .plain, .plain => some []
  | .owned x, .owned y => some [(x,y)]
  | .pair a b, .pair l r => return (← connect a l) ++ (← connect b r)
  | .variant t a, .variant u b => if t = u then connect a b else none
  | _, _ => none

theorem connected {src dst : Value} (pass : connect src dst = some fs) :
    fs.map Prod.fst = Aggregate.leaves src ∧ fs.map Prod.snd = Aggregate.leaves dst := by
  induction src generalizing dst fs with
  | plain | owned =>
    cases dst <;> simp [connect] at pass <;> subst fs <;> exact ⟨rfl,rfl⟩
  | pair a b left right =>
    cases dst <;> rw [connect] at pass <;> try contradiction
    obtain ⟨l,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨r,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [Aggregate.leaves,(left one).1,(left one).2,(right two).1,(right two).2]
  | variant t a ih =>
    cases dst <;> rw [connect] at pass <;> try contradiction
    split at pass
    · simpa only [Aggregate.leaves] using ih pass
    · contradiction

structure Handler where
  pattern : Value
  body : Stmt

-- scope 的尾部必然返回。前缀没有显式 free，进入哪个作用域才登记哪一层。
inductive Body where
  | scope (events : List Event) (rest : Body)
  | branch (test : Name) (yes no : Body)
  | ret (tag : Tag) (payload : Value)

-- 整槽计划看不见字节操作。按相同的组合顺序保留各窗口，分支和回边不能摊平。
inductive ByteTree where
  | empty
  -- 容器代码块的静态来源。仅供清理契约解析，不能从槽号猜测。
  | elements (box : Name) (base : Nat)
  | window (slot : Slot) (block : Storage.Block) (events : List Split.Event)
      (live : List (Slot × Storage.Block))
  | seq (first rest : ByteTree)
  | branch (left right : ByteTree)
  | loop (body : ByteTree)

structure Piece where
  code : Code
  plan : E.Plan
  bytes : ByteTree

def Piece.block (ops : List Instr) : Piece := ⟨.resource (.block ops),.block ops,.empty⟩
def Piece.stmt (p : Stmt) : Piece := ⟨lower p,layout p,.empty⟩
def Piece.seq (a b : Piece) : Piece := ⟨.seq a.code b.code,.seq a.plan b.plan,.seq a.bytes b.bytes⟩
def Piece.branch (a b : Piece) : Piece :=
  ⟨.branch a.code b.code,.branch a.plan b.plan,.branch a.bytes b.bytes⟩
def Piece.repeatBody (a : Piece) : Piece := ⟨.loop a.code,.loop a.plan,.loop a.bytes⟩

-- 先移交返回包并退出函数，再执行所选处理器。处理器结束后清理返回包。
def close (host : List Key) (st : State) (ns : List Name) (v : Value)
    (use : Handler) : Option Piece := do
  let fields ← connect v use.pattern
  let (handoff,first) ← unwind st ns fields
  if L1.valid handoff.env handoff.table.live host use.body then
    let (_,last) ← unwind handoff (fields.map Prod.snd) []
    return (Piece.block first).seq ((Piece.stmt use.body).seq (.block last))
  else none

def emit (host : List Key) (handlers : Cases Handler) (st : State) (ns : List Name) :
    Body → Option Piece
  | .ret t v => close host st ns v (handlers.get t)
  | .scope es rest => do
    let next ← scan st es
    let ops := es.map Event.instr
    let tail ← emit host handlers next (ns ++ bindings ops) rest
    return (Piece.block ops).seq tail
  | .branch x yes no => do
    if (st.env x).isSome then
      let a ← emit host handlers st ns yes
      let b ← emit host handlers st ns no
      return (Piece.stmt (.read x)).seq (a.branch b)
    else none

def compile (host : List Key) (handlers : Cases Handler) := emit host handlers {} []

variable {handlers : Cases Handler} {piece : Piece} {p : Body}

theorem block_checked {g : E.State} (step : f.advance xs = some g) :
    Result.Checked host f g (Piece.block xs).code (Piece.block xs).plan :=
  ⟨by simp [Piece.block,Code.resources,E.build,step],by simp [Piece.block,Code.needs]⟩

theorem statement {s : Stmt} (ctx : Context st ns f)
    (ok : L1.valid st.env st.table.live host s = true) :
    Result.Checked host f f (Piece.stmt s).code (Piece.stmt s).plan := by
  rw [← ctx.env,← ctx.table] at ok
  exact ⟨L1.balanced ok,L1.authorized ok⟩

theorem closed_exit {v : Value} {use : Handler} (ctx : Context st ns f)
    (pass : close host st ns v use = some piece) :
    Result.Checked host f Frame.start piece.code piece.plan := by
  obtain ⟨fields,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨mid,first⟩,handoff,more⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at more
  split at more
  case isFalse => contradiction
  rename_i ok
  obtain ⟨⟨_,_⟩,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨g,inside,one⟩ := leave ctx handoff
  obtain ⟨k,done,two⟩ := leave inside last
  have emptyEnd : k = Frame.start := cleared done
  subst k
  exact (block_checked one).seq ((statement inside ok).seq (block_checked two))

theorem emitted (ctx : Context st ns f) (pass : emit host handlers st ns p = some piece) :
    Result.Checked host f Frame.start piece.code piece.plan := by
  induction p generalizing st ns f piece with
  | ret => exact closed_exit ctx pass
  | scope es rest ih =>
    rw [emit] at pass
    obtain ⟨next,scanOK,tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,recursive,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanOK
    exact (block_checked step).seq (ih inner recursive)
  | branch x yes no ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i test
    obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨b,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact (statement (s := .read x) ctx (host := host) test).seq
      ((ih ctx left).branch (jh ctx right))

theorem checked (pass : compile host handlers p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  have c := emitted start pass
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr c.resource,c.grants⟩

-- 由源码选择一条到达 return 的路径。未进入的兄弟作用域没有局部名。
inductive Path : Body → List Instr → Tag → Value → Prop where
  | ret : Path (.ret t v) [] t v
  | scope {es : List Event} {b ops t v} : Path b ops t v →
      Path (.scope es b) (es.map Event.instr ++ ops) t v
  | left : Path a ops t v → Path (.branch x a b) (.read x :: ops) t v
  | right : Path b ops t v → Path (.branch x a b) (.read x :: ops) t v

variable {tag : Tag} {v : Value}

theorem read_step {x : Name} (ctx : Context st ns f) (hit : (st.env x).isSome = true) :
    f.advance [.read x] = some f := by
  have accepted := statement (host := []) (s := .read x) ctx hit
  obtain ⟨_,step,eq⟩ := (E.verified accepted.resource).2 (L1.coverage (Run.read (x := x))).observe
  exact eq rfl ▸ step

-- 保留 return 前的帧和实际出口。任一该出口的执行都可接回同一份 E 计划。
theorem selected (ctx : Context st ns f) (pass : emit host handlers st ns p = some piece)
    (path : Path p xs tag v) :
    ∃ mid g exit, Context mid (ns ++ bindings xs) g ∧ f.advance xs = some g ∧
      close host mid (ns ++ bindings xs) v (handlers.get tag) = some exit ∧
      ∀ ys ks, Trace exit.code exit.plan ys ks true →
        Trace piece.code piece.plan (xs ++ ys) ks true := by
  induction path generalizing st ns f piece with
  | ret =>
    simp only [bindings,List.filterMap_nil,List.append_nil]
    exact ⟨st,f,piece,ctx,Frame.advance_iff.mpr rfl,pass,fun _ _ h => h⟩
  | scope _ ih =>
    rw [emit] at pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanOK
    obtain ⟨mid,g,exit,final,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,g,exit,?_,Target.cat step ran,?_,?_⟩
    · simpa [bindings,List.append_assoc] using final
    · simpa [bindings,List.append_assoc] using atExit
    · intro ys ks seen
      rw [List.append_assoc]
      exact Trace.next (ks := []) (.resource .done) (extend _ _ seen)
  | left _ ih | right _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i test
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    first | have found := ih ctx l | have found := ih ctx r
    obtain ⟨mid,g,exit,final,ran,atExit,extend⟩ := found
    refine ⟨mid,g,exit,final,Target.cat (read_step ctx test) ran,atExit,?_⟩
    intro ys ks seen
    refine Trace.next (xs := [.read _]) (ks := []) (L1.coverage .read) ?_
    first | exact .left (extend _ _ seen) | exact .right (extend _ _ seen)

-- 返回瞬间与使用结束使用同一条指令序列。外层按已生成的结果名清理。
def Complete (host : List Key) (piece : Piece) (handler : Handler) (v : Value)
    (ns : List Name) (xs ys : List Instr) (ks : List Key) : Prop :=
    ∃ mid before fields received after first last,
      connect v handler.pattern = some fields ∧
      Owner.run xs = some (mid.env,before) ∧
      Owner.run (xs ++ first) = some (received.env,after) ∧
      ResultExit.Delivered mid before ns fields received after ∧
      Trace piece.code piece.plan (xs ++ (first ++ (ys ++ last))) ks true ∧
      (∀ k ∈ ks, k ∈ host) ∧
      Owner.ClosedRun (xs ++ (first ++ (ys ++ last)))

-- 函数体先发出的能力请求保留在处理器请求之前，包括各轮清理的请求。
theorem complete_with {mid : State} {g : E.State} {exit : Piece} {handler : Handler}
    {prior : List Key}
    (certificate : E.Capability.check host piece.code = some piece.plan)
    (ctx : Context mid ns g) (step : Frame.start.advance xs = some g)
    (atExit : close host mid ns v handler = some exit)
    (extend : ∀ ys ks, Trace exit.code exit.plan ys ks true →
      Trace piece.code piece.plan (xs ++ ys) (prior ++ ks) true)
    {ys : List Instr} {ks : List Key} (use : Run handler.body ys ks) :
    Complete host piece handler v ns xs ys (prior ++ ks) := by
  obtain ⟨fields,shape,rest⟩ := Option.bind_eq_some_iff.mp atExit
  obtain ⟨⟨received,first⟩,moved,more⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at more
  split at more
  case isFalse => contradiction
  obtain ⟨⟨_,last⟩,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have wf : NoFuture {} := by intro a s gen hit; cases hit
  obtain ⟨_,before,ran,proj,safe⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp step)
  rw [ctx.env] at ran
  obtain ⟨_,after,handoff,_,_,deliveredOK⟩ := delivered ctx.good safe (proj.trans ctx.table) moved
  have seen : Trace piece.code piece.plan (xs ++ (first ++ (ys ++ last))) (prior ++ ks) true := by
    apply extend
    refine Trace.next (xs := first) (ks := []) (.resource .done) ?_
    simpa only [List.append_nil,Piece.seq,Piece.stmt,Piece.block] using Trace.next (L1.coverage use)
      (Trace.resource (p := E.Program.block last) (E.Observe.done (xs := last)))
  refine ⟨mid,before,fields,received,after,first,last,shape,ran,?_,deliveredOK,seen,
    E.Capability.closed certificate seen⟩
  unfold Owner.run
  rw [eval_append,ran]
  exact handoff

theorem complete_from {mid : State} {g : E.State} {exit : Piece} {handler : Handler}
    (certificate : E.Capability.check host piece.code = some piece.plan)
    (ctx : Context mid ns g) (step : Frame.start.advance xs = some g)
    (atExit : close host mid ns v handler = some exit)
    (extend : ∀ ys ks, Trace exit.code exit.plan ys ks true →
      Trace piece.code piece.plan (xs ++ ys) ks true)
    {ys : List Instr} {ks : List Key} (use : Run handler.body ys ks) :
    Complete host piece handler v ns xs ys ks :=
  complete_with (prior := []) certificate ctx step atExit extend use

theorem execution (pass : compile host handlers p = some piece) (path : Path p xs tag v)
    {ys : List Instr} {ks : List Key} (use : Run (handlers.get tag).body ys ks) :
    Complete host piece (handlers.get tag) v (bindings xs) xs ys ks := by
  obtain ⟨_,_,_,ctx,step,atExit,extend⟩ := selected start pass path
  exact complete_from (checked pass) ctx step atExit extend use

end SHITalgebra.L1.Unwind
