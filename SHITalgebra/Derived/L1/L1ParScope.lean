import SHITalgebra.Derived.L1.L1ParLoop

/-! 两臂各执行一个带局部创建前缀的 while。交错单位是一轮封闭的作用域。
    每轮恢复名字和分配依赖，堆内容和世代沿实际执行传递。 -/
namespace SHITalgebra.L1.ParScope
open Owner Creation
open Aggregate (Value leaves)
open ParFlow (Tree Path)
open Unwind (Piece Handler Context)
open E.Capability (Key Trace)

structure Round where
  test : Name
  init : List Event := []
  body : ParFlow.Stmt
  exit : Value

abbrev Arm := ParFlow.ArmF Round
abbrev Program := ParFlow.ProgramF Round

-- 条件为假只读一次条件。条件为真才创建本轮的临时资源。
def access (e : Split.Event) : Event :=
  match e.action with
  | .read => .read e.addr
  | .write v => .write e.addr v

abbrev Block := List Event

def Round.step (a : Round) (q : Path) : Block :=
  .read a.test :: (a.init ++ q.events.map access)

def Round.blocks (a : Round) : Tree Block :=
  .fork (.leaf [.read a.test]) (a.body.paths.bind fun q => .leaf (a.step q))

def Round.results (a : Round) : Tree Value :=
  .fork (.leaf a.exit) (a.body.paths.bind fun q => .leaf (q.result.getD a.exit))

-- 回边和提前返回都会先结束本轮。返回值只能来自本臂的常驻资源。
inductive Runs (a : Round) : List Block → Value → Prop where
  | stop : Runs a [[.read a.test]] a.exit
  | leave : ParFlow.Runs a.body p → p.result = some v → Runs a [a.step p] v
  | again : ParFlow.Runs a.body p → p.result = none → Runs a rest v →
      Runs a (a.step p :: rest) v

variable {a : Round} {x y : Value} {l r bs : List Block} {p : Program}

theorem summarized (run : Runs a bs x) :
    a.results.has x ∧ ∀ b ∈ bs, a.blocks.has b := by
  have step {q : Path} (h : ParFlow.Runs a.body q) : a.blocks.has (a.step q) :=
    Or.inr ((Tree.has_bind ..).mpr ⟨_,ParFlow.paths_iff.mpr h,rfl⟩)
  induction run with
  | stop => exact ⟨Or.inl rfl,by simp only [List.mem_singleton]; rintro _ rfl; exact Or.inl rfl⟩
  | leave h eq =>
    refine ⟨Or.inr ((Tree.has_bind ..).mpr ⟨_,ParFlow.paths_iff.mpr h,?_⟩),?_⟩
    · simp [Tree.has,eq]
    · simp only [List.mem_singleton]; rintro _ rfl; exact step h
  | again h _ _ ih =>
    exact ⟨ih.1,fun b m => (List.mem_cons.mp m).elim
      (fun eq => eq.symm ▸ step h) (ih.2 b)⟩

-- 对外只报告入口条件和访问常驻名字的事件。局部名字由 scan 检查其实际绑定。
def collect (t : Tree Path) : List Split.Event :=
  match t with
  | .leaf q => q.events
  | .fork u v => collect u ++ collect v

def Round.outer (a : Round) : List Split.Event :=
  let locals := bindings (a.init.map Event.instr)
  ⟨a.test,.read⟩ :: (collect a.body.paths).filter fun e => !locals.contains e.addr

def slots (a : Round) := a.init.filterMap fun
  | .root _ s _ _ | .alloc _ s _ _ _ => some s
  | _ => none

def allowed (arm : Arm) : Bool :=
  let site := arm.site .plain
  UnifiedJoin.localOK {site with body := arm.setup ++ arm.body.init} []

def separate (p : Program) : Bool :=
  allowed p.left && allowed p.right &&
    (slots p.left.body).all (fun s => !(slots p.right.body).contains s)

def spec (p : Program) (x y : Value) : UnifiedJoin.Spec :=
  ⟨p.left.site x,p.right.site y,⟨p.left.body.outer,p.right.body.outer⟩⟩

def blocks (p : Program) := Tree.fork p.left.body.blocks p.right.body.blocks

def results (p : Program) : Tree (Value × Value) :=
  p.left.body.results.bind fun u => p.right.body.results.bind fun v => .leaf (u,v)

-- 静态检查本轮的局部作用域，自动补入实际的清理指令。
def head (b : Block) := b.map Event.instr

def close (st : State) (ns : List Name) (b : Block) : Option Piece := do
  let mid ← scan st b
  let tail ← Resume.restore st ns mid (ns ++ bindings (head b))
  return .block (head b ++ tail)

variable {st : State} {ns : List Name} {f : E.State} {b : Block} {piece : Piece}
  {host : List Key} {hs : Dispatch.Cases Handler}

theorem closed (ctx : Context st ns f) (pass : close st ns b = some piece) :
    ∃ mid tail, scan st b = some mid ∧
      Resume.restore st ns mid (ns ++ bindings (head b)) = some tail ∧
      piece = Piece.block (head b ++ tail) ∧
      f.advance (head b ++ tail) = some f ∧ Resume.source (head b ++ tail) = head b := by
  obtain ⟨mid,ran,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨tail,clean,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,inner,step⟩ := Unwind.enter ctx ran
  exact ⟨_,_,ran,clean,rfl,Target.cat step (Resume.restored ctx inner clean).2,by
    rw [Resume.source_append,Resume.source_restore clean,List.append_nil]
    exact Resume.source_events b⟩

-- 每次回放都从当前堆出发。清理仅结清本轮的局部实例，不能回滚外层写入。
theorem reclaimed (ctx : Context st ns f) (pass : close st ns b = some piece)
    {h : Heap} (wf : NoFuture h) (entry : project h = st.table) :
    ∃ (mid : State) (before : Heap) (tail : List Instr) (k : Heap),
      piece = Piece.block (head b ++ tail) ∧
      evalWith Heap.step st.env h (head b) = some (mid.env,before) ∧
      evalWith Heap.step mid.env before tail = some (st.env,k) ∧
      project k = st.table ∧ NoFuture k ∧
      (∀ x ∈ Resume.locals st (ns ++ bindings (head b)), ∀ s, mid.env x = some s →
        k.data s = none ∧ k.epoch s = before.epoch s + 1) ∧
      (∀ s, st.table.live s = true → k.data s = before.data s ∧ k.epoch s = before.epoch s) := by
  obtain ⟨mid,tail,ran,clean,rfl,_⟩ := closed ctx pass
  obtain ⟨_,inner,_⟩ := Unwind.enter ctx ran
  obtain ⟨_,typed⟩ := scan_sound ctx.good ran
  have owns := ctx.good.owns
  rw [← entry] at owns typed
  obtain ⟨_,before,exec,proj,safe⟩ := Owner.sound wf owns typed
  obtain ⟨k,finish,table,ok,delivered,kept⟩ := Resume.cleaned ctx inner clean safe proj
  exact ⟨mid,before,tail,k,rfl,exec,finish,table,ok,
    fun x m => delivered.2.2 x m (by simp),kept⟩

private theorem balanced {t : Tree Block} (ctx : Context st ns f)
    (pass : t.compile (close st ns) = some piece) : Loop.Valid host f f piece := by
  induction t generalizing piece with
  | leaf a =>
    obtain ⟨_,_,_,_,rfl,same,_⟩ := closed ctx (b := a) pass
    exact Unwind.block_checked same
  | fork u v ih jh =>
    rw [Tree.compile] at pass
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,second,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact (ih first).branch (jh second)

inductive Shuffle : List Block → List Block → List Block → Prop where
  | nil : Shuffle [] [] []
  | left {l r bs : List Block} {b : Block} : Shuffle l r bs → Shuffle (b :: l) r (b :: bs)
  | right {l r bs : List Block} {b : Block} : Shuffle l r bs → Shuffle l (b :: r) (b :: bs)

private theorem scheduled (left : Runs p.left.body l x) (right : Runs p.right.body r y)
    (order : Shuffle l r bs) : ∀ b ∈ bs, (blocks p).has b := by
  have u := (summarized left).2
  have v := (summarized right).2
  clear left right
  induction order with
  | nil => simp
  | left _ ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|h
    · exact Or.inl (u _ List.mem_cons_self)
    · exact ih (fun _ h => u _ (List.mem_cons_of_mem _ h)) v i h
  | right _ ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|h
    · exact Or.inr (v _ List.mem_cons_self)
    · exact ih u (fun _ h => v _ (List.mem_cons_of_mem _ h)) i h

private theorem replay {t : Tree Block} (ctx : Context st ns f)
    (pass : t.compile (close st ns) = some piece) (seen : ∀ b ∈ bs, t.has b) :
    ∃ ops, f.advance ops = some f ∧ Resume.source ops = bs.flatMap head ∧
      Trace piece.repeatBody.code piece.repeatBody.plan ops [] true := by
  induction bs with
  | nil => exact ⟨[],Frame.advance_iff.mpr rfl,rfl,.stop⟩
  | cons b rest ih =>
    obtain ⟨_,one,lift⟩ := Tree.includes pass (seen b List.mem_cons_self)
    obtain ⟨_,_,_,_,rfl,same,vis⟩ := closed ctx one
    obtain ⟨_,more,src,trace⟩ := ih fun _ h => seen _ (List.mem_cons_of_mem _ h)
    exact ⟨_,Target.cat same more,by rw [Resume.source_append,vis,src,List.flatMap_cons],
      Trace.again (lift _ [] true (.resource .done)) trace⟩

def front (p : Program) := head p.setup

def assemble (p : Program) (s : UnifiedJoin.Spec) (loop : Piece) (tail : List Instr)
    (rest : Piece) :=
  (Piece.block (front p ++ s.pair.head)).seq
    (loop.repeatBody.seq ((Piece.block tail).seq rest))

def compile (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (s : UnifiedJoin.Spec) : Option Piece := do
  let base ← scan {} p.setup
  let (out,tail) ← UnifiedJoin.prepare base Unified.unrestricted.permit Unified.unrestricted.owned s
  let start ← scan base s.pair.body
  let names := bindings (front p)
  let loop ← (blocks p).compile (close start (names ++ bindings s.pair.head))
  let edges ← Unified.emit host Unified.unrestricted out (names ++ leaves s.pair.into)
    (Control.finish host hs) p.rest
  return assemble p s loop tail (← edges ())

def lower (host : List Key) (hs : Dispatch.Cases Handler) (p : Program) : Option Piece := do
  guard (separate p)
  (results p).compile fun v => compile host hs p (spec p v.1 v.2)

variable {s : UnifiedJoin.Spec}

theorem parts (pass : compile host hs p s = some piece) :
    ∃ f g start out loop tail edges rest,
      Context start (bindings (front p) ++ bindings s.pair.head) f ∧
      Context out (bindings (front p) ++ leaves s.pair.into) g ∧
      Storage.Interleave.Cross s.work.parent s.work.child ∧
      Frame.start.advance (front p ++ s.pair.head) = some f ∧
      (blocks p).compile (close start (bindings (front p) ++ bindings s.pair.head)) = some loop ∧
      f.advance tail = some g ∧
      Resume.source tail = Bundle.moves (s.left.fields ++ s.right.fields) ∧
      Unified.emit host Unified.unrestricted out (bindings (front p) ++ leaves s.pair.into)
        (Control.finish host hs) p.rest = some edges ∧ edges () = some rest ∧
      piece = assemble p s loop tail rest ∧
      (scan {} p.setup >>= fun base => scan base s.pair.body) = some start := by
  obtain ⟨_,init,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨out,tail⟩,prep,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,scanned,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨loop,built,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨edges,ran,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rest,hit,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨h,entry,beginStep⟩ := Unwind.enter Unwind.start init
  obtain ⟨_,call,_,mid,again,valid,clean⟩ := UnifiedJoin.prepared prep
  rw [again] at scanned
  cases scanned
  obtain ⟨f,inner,step⟩ := Unwind.enter entry again
  obtain ⟨g,after,done⟩ := Direct.advance entry call
  have first := Frame.advance_iff.mp step
  change evalWith Table.step h.env h.table s.pair.head = some (f.env,f.table) at first
  have last := Frame.advance_iff.mp done
  rw [eval_append,first] at last
  exact ⟨f,g,_,out,loop,tail,edges,rest,inner,after,
    (E.Dep.Flow.Parallel.allow_iff.mp (UnifiedParallel.checked inner valid)).2,
    Target.cat beginStep step,built,Frame.advance_iff.mpr last,
    by rw [Direct.source_unwind clean,UnifiedJoin.fields prep],ran,hit,rfl,by rw [init]; exact again⟩

theorem checked (pass : lower host hs p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp pass
  have ok := Tree.verified (host := host) built (by
    intro _ _ ran
    obtain ⟨f,_,_,_,loop,_,_,_,inner,after,_,start,body,last,_,go,hit,rfl,_⟩ := parts ran
    have stable := balanced (host := host) inner body
    have cycle : Loop.Valid host f f loop.repeatBody :=
      ⟨by simp [Piece.repeatBody,E.Capability.Code.resources,E.build,stable.resource,E.same],
        stable.grants⟩
    exact (Unwind.block_checked start).seq (cycle.seq
      ((Unwind.block_checked last).seq (Unified.emitted after Control.finish_ok go () _ hit))))
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

theorem selected (pass : lower host hs p = some piece)
    (left : Runs p.left.body l x) (right : Runs p.right.body r y) :
    ∃ q, compile host hs p (spec p x y) = some q ∧
      ∀ ops ks full, Trace q.code q.plan ops ks full →
        Trace piece.code piece.plan ops ks full := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp pass
  have hit : (results p).has (x,y) :=
    (Tree.has_bind ..).mpr ⟨_,(summarized left).1,(Tree.has_bind ..).mpr
      ⟨_,(summarized right).1,rfl⟩⟩
  obtain ⟨q,ran,lift⟩ := Tree.includes built hit
  exact ⟨q,ran,lift⟩

theorem independent (pass : lower host hs p = some piece)
    (left : Runs p.left.body l x) (right : Runs p.right.body r y) :
    Storage.Interleave.Cross p.left.body.outer p.right.body.outer ∧
      ∀ s ∈ slots p.left.body, s ∉ slots p.right.body := by
  obtain ⟨_,gate,_⟩ := Option.bind_eq_some_iff.mp pass
  have ok : separate p = true := by simpa [guard] using gate
  obtain ⟨_,done,_⟩ := selected pass left right
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cross,_⟩ := parts done
  exact ⟨cross,by simpa using (Bool.and_eq_true_iff.mp ok).2⟩

-- 选中任意执行中的一轮，编译器都生成了可应用于当前堆的清理。
theorem each_round (pass : lower host hs p = some piece)
    (left : Runs p.left.body l x) (right : Runs p.right.body r y)
    (order : Shuffle l r bs) (mem : b ∈ bs) :
    ∃ start names frame q, Context start names frame ∧
      Frame.start.advance (front p ++ (spec p x y).pair.head) = some frame ∧
      close start names b = some q := by
  obtain ⟨_,done,_⟩ := selected pass left right
  obtain ⟨_,_,_,_,_,_,_,_,inner,_,_,step,built,_⟩ := parts done
  obtain ⟨q,hit,_⟩ := Tree.includes built (scheduled left right order b mem)
  exact ⟨_,_,_,q,inner,step,hit⟩

def source (p : Program) (x y : Value) (bs : List Block) :=
  let s := spec p x y
  (front p ++ s.pair.head) ++ (bs.flatMap head ++ Bundle.moves (s.left.fields ++ s.right.fields))

theorem coverage {v : Value} {tag : Dispatch.Tag} {ks js : List Key} {xs ys : List Instr}
    (pass : lower host hs p = some piece)
    (left : Runs p.left.body l x) (right : Runs p.right.body r y)
    (order : Shuffle l r bs)
    (path : Unified.Route p.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    ∃ ops names, Resume.source ops = source p x y bs ++ xs ∧
      Unwind.Complete host piece (hs.get tag) v names ops ys (ks ++ js) := by
  obtain ⟨_,done,lift⟩ := selected pass left right
  obtain ⟨_,_,_,_,loop,tail,_,_,inner,after,_,start,built,last,vis,go,hit,rfl,_⟩ := parts done
  obtain ⟨work,fixed,src,seen⟩ := replay inner built (scheduled left right order)
  obtain ⟨_,_,_,ops,_,final,rest,step,atExit,extend⟩ := Unified.selected after go path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp atExit
  cases eq
  have ran := Target.cat start (Target.cat fixed (Target.cat last step))
  refine ⟨_,_,?_,Unwind.complete_with (checked pass)
    (Resume.dedup final) ran closed ?_ use⟩
  · have init : Resume.source (front p) = front p := Resume.source_events p.setup
    have setup : Resume.source (spec p x y).pair.head = (spec p x y).pair.head :=
      Resume.source_events _
    simp only [Resume.source_append,init,setup,src,vis,rest,source,List.append_assoc]
  · intro suffix keys trace
    obtain ⟨q,h,tr⟩ := extend () suffix keys ⟨exit,rfl,trace⟩
    rw [hit] at h
    cases h
    apply lift
    rw [List.append_assoc _ _ suffix,List.append_assoc work _ suffix,List.append_assoc tail _ suffix]
    exact Trace.next (ks := []) (.resource .done)
      (Trace.next (ks := []) seen (Trace.next (ks := []) (xs := tail) (.resource .done) tr))

end SHITalgebra.L1.ParScope
