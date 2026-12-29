import SHITalgebra.Derived.L1.L1Direct

/-! 一个 while 的资源投影。只有回到判断点的路径进入 E.loop。
    分支按目的地分别组合，break 与条件为假共用后段，return 直接交接。 -/
namespace SHITalgebra.L1.Loop
open Owner Creation
open Owner.Dispatch (Tag Cases)
open Owner.Aggregate (Value)
open E.Capability (Key Trace)
open SHITalgebra.L1.Unwind
open Resume (restore restored source source_append source_events source_restore dedup)

inductive Exit where
  | jump (flow : Jump.Flow)
  | ret (tag : Tag) (payload : Value)

inductive Body where
  | leave (dest : Exit)
  | step (events : List Event) (rest : Body)
  | direct (site : Direct.Site) (rest : Body)
  | branch (test : Name) (yes no : Body)
  | scope (body next : Body)
  | loop (test : Name) (body next : Body)

structure Program where
  before : List Event
  test : Name
  body : Body
  after : Resume.Block

inductive Dest where
  | back
  | out
  deriving DecidableEq

-- none 只表示没有通往这个目的地的边。检查失败由外层 Option 表示。
abbrev EdgesAt (α : Type) := α → Option Piece
abbrev KontAt (α : Type) := Exit → State → List Name → Option (EdgesAt α)
abbrev Edges := EdgesAt Dest
abbrev Kont := KontAt Dest

variable {α : Type}

def only (d : Dest) (p : Piece) : Edges := fun i => if i = d then some p else none
def prepend (ops : List Instr) (a : EdgesAt α) : EdgesAt α := fun i =>
  (a i).map (Piece.block ops |>.seq ·)

def choose : Option Piece → Option Piece → Option Piece
  | some a, some b => some (a.branch b)
  | some a, none => some a
  | none, b => b

def onLeave (base : State) (outer : List Name) (k : KontAt α) (next : Option (EdgesAt α)) : KontAt α
  | .jump .fallthrough, st, ns => do
    let ops ← restore base outer st ns
    return prepend ops (← next)
  | dest, st, ns => k dest st ns

def test (x : Name) := Piece.block [.read x]

def cycle (x : Name) : Option Piece → Piece
  | none => .block []
  | some a =>
    let b := a.seq (test x)
    b.repeatBody

-- 每进入一层循环，只增加一个目的地。none 是本层回边，some i 保留外层目标。
def liftEdges (a : EdgesAt α) : EdgesAt (Option α)
  | none => none
  | some i => a i

def onLoop (base : State) (outer : List Name) (k : KontAt α) (next : EdgesAt α) :
    KontAt (Option α)
  | .ret t v, st, ns => return liftEdges (← k (.ret t v) st ns)
  | .jump flow, st, ns => do
    let ops ← restore base outer st ns
    return match flow with
      | .breakLoop => liftEdges (prepend ops next)
      | .continueLoop | .fallthrough => fun i => if i.isNone then some (.block ops) else none

def nested (x : Name) (inner : EdgesAt (Option α)) (next : EdgesAt α) : EdgesAt α := fun i =>
  (choose (next i) (inner (some i))).map fun tail =>
    (test x).seq ((cycle x (inner none)).seq tail)

def emit {α : Type} (st : State) (ns : List Name) (k : KontAt α) : Body → Option (EdgesAt α)
  | .leave d => k d st ns
  | .step es rest => do
    let mid ← scan st es
    let ops := es.map Event.instr
    return prepend ops (← emit mid (ns ++ bindings ops) k rest)
  | .direct site rest => do
    let (mid,ops) ← Direct.lower st site
    return prepend ops (← emit mid (ns ++ Aggregate.leaves site.into) k rest)
  | .branch x a b => do
    if (st.env x).isSome then
      let l ← emit st ns k a
      let r ← emit st ns k b
      return prepend [.read x] (fun i => choose (l i) (r i))
    else none
  | .scope body next => emit st ns (onLeave st ns k (emit st ns k next)) body
  | .loop x body next => do
    if (st.env x).isSome then
      let tail ← emit st ns k next
      let inner ← emit st ns (onLoop st ns k tail) body
      return nested x inner tail
    else none

def finish (host : List Key) (hs : Cases Handler) (base : State) (outer : List Name)
    (post : Piece) : Kont
  | .ret t v, st, ns => do
    return only .out (← close host st ns.eraseDups v (hs.get t))
  | .jump flow, st, ns => do
    let ops ← restore base outer st ns
    return match flow with
      | .breakLoop => only .out ((Piece.block ops).seq post)
      | .continueLoop | .fallthrough => only .back (.block ops)

def exits (post : Piece) : Option Piece → Piece
  | none => post
  | some b => post.branch b

def core (x : Name) (a : Edges) (post : Piece) : Piece :=
  (cycle x (a .back)).seq (exits post (a .out))

def compile (host : List Key) (hs : Cases Handler) (p : Program) : Option Piece := do
  let base ← scan {} p.before
  let ops := p.before.map Event.instr
  let outer := bindings ops
  if (base.env p.test).isSome then
    let post ← Resume.emit host hs base outer (fun _ _ => none) p.after
    let a ← emit base outer (finish host hs base outer post) p.body
    return (Piece.block ops).seq ((test p.test).seq (core p.test a post))
  else none

variable {host : List Key} {hs : Cases Handler} {base st : State} {outer ns : List Name}
  {f g head : E.State} {xs ys : List Instr} {a : Edges}
  {p : Program} {body : Body} {post piece : Piece} {x : Name}

abbrev Valid (host : List Key) (f g : E.State) (p : Piece) :=
  Result.Checked host f g p.code p.plan

def goal (head : E.State) : Dest → E.State
  | .back => head
  | .out => Frame.start

def ReadyAt (host : List Key) (target : α → E.State) (f : E.State) (a : EdgesAt α) : Prop :=
  ∀ i r, a i = some r → Valid host f (target i) r

def GoodAt (host : List Key) (target : α → E.State) (k : KontAt α) : Prop :=
  ∀ {s names frame r d}, Context s names frame → k d s names = some r → ReadyAt host target frame r

abbrev Ready (host : List Key) (head : E.State) := ReadyAt host (goal head)
abbrev Good (host : List Key) (head : E.State) := GoodAt host (goal head)

theorem single {i : Dest} (ok : Valid host f (goal head i) piece) :
    Ready host head f (only i piece) := by
  intro j r pass
  simp [only] at pass
  obtain ⟨rfl,rfl⟩ := pass
  exact ok

section
variable {target : α → E.State} {a b : EdgesAt α} {k : KontAt α}

theorem prefixed (step : f.advance xs = some g) (ok : ReadyAt host target g a) :
    ReadyAt host target f (prepend xs a) := by
  intro i r pass
  obtain ⟨q,found,eq⟩ := Option.map_eq_some_iff.mp pass
  subst r
  exact (block_checked step).seq (ok i q found)

theorem merged (l : ReadyAt host target f a) (r : ReadyAt host target f b) :
    ReadyAt host target f (fun i => choose (a i) (b i)) := by
  intro i v pass
  change choose (a i) (b i) = some v at pass
  cases left : a i <;> cases right : b i <;> simp [left,right,choose] at pass
  · subst v; exact r i _ right
  · subst v; exact l i _ left
  · subst v; exact (l i _ left).branch (r i _ right)

def push (f : E.State) (target : α → E.State) : Option α → E.State
  | none => f
  | some i => target i

theorem lifted (ok : ReadyAt host target g a) : ReadyAt host (push f target) g (liftEdges a) := by
  intro i q hit
  cases i with
  | none => contradiction
  | some j => exact ok j q hit

theorem inner_ok (ctx : Context st ns f) (safe : GoodAt host target k)
    (tail : ReadyAt host target f b) : GoodAt host (push f target) (onLoop st ns k b) := by
  intro s names frame r d inside pass
  cases d with
  | ret =>
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    exact lifted (safe inside ok)
  | jump flow =>
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    have step := (restored ctx inside done).2
    cases flow with
    | breakLoop => exact lifted (prefixed step tail)
    | continueLoop | fallthrough =>
      intro i q hit
      cases i with
      | none => cases hit; exact block_checked step
      | some => contradiction

theorem cycle_ok {back : Option Piece} (read : f.advance [.read x] = some f)
    (ready : ∀ q, back = some q → Valid host f f q) : Valid host f f (cycle x back) := by
  cases back with
  | none => exact block_checked (Frame.advance_iff.mpr rfl)
  | some q =>
    have ok : Valid host f f (q.seq (test x)) := (ready q rfl).seq (block_checked read)
    exact ⟨by simp [cycle,Piece.repeatBody,E.Capability.Code.resources,E.build,ok.resource,E.same],ok.grants⟩

theorem nested_ok {inner : EdgesAt (Option α)} (read : f.advance [.read x] = some f)
    (ok : ReadyAt host (push f target) f inner) (tail : ReadyAt host target f b) :
    ReadyAt host target f (nested x inner b) := by
  have last : ReadyAt host target f (fun i => inner (some i)) := fun i => ok (some i)
  intro i q hit
  obtain ⟨r,choice,eq⟩ := Option.map_eq_some_iff.mp hit
  subst q
  exact (block_checked read).seq ((cycle_ok read (ok none)).seq (merged tail last i r choice))

theorem emitted (ctx : Context st ns f) (safe : GoodAt host target k)
    (pass : emit st ns k body = some a) : ReadyAt host target f a := by
  induction body generalizing α st ns f with
  | leave => exact safe ctx pass
  | step es rest ih =>
    rw [emit] at pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanOK
    exact prefixed step (ih inner safe tail)
  | direct site rest ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Direct.advance ctx call
    exact prefixed step (ih inner safe tail)
  | branch x l r ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact prefixed (read_step ctx live) (merged (ih ctx safe left) (jh ctx safe right))
  | scope body next ih jh =>
    rw [emit] at pass
    refine ih ctx ?_ pass
    intro s names frame r d inner link
    cases d with
    | ret => exact safe inner link
    | jump flow =>
      cases flow with
      | continueLoop | breakLoop => exact safe inner link
      | fallthrough =>
        obtain ⟨_,done,more⟩ := Option.bind_eq_some_iff.mp link
        obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        exact prefixed (restored ctx inner done).2 (jh ctx safe tail)
  | loop x body next ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,inner,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have after := jh ctx safe tail
    exact nested_ok (read_step ctx live) (ih ctx (inner_ok ctx safe after) inner) after
end

theorem finish_ok (entry : Context base outer head) (after : Valid host head Frame.start post) :
    Good host head (finish host hs base outer post) := by
  intro s names frame r d inner pass
  cases d with
  | ret t v =>
    obtain ⟨_,exit,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    exact single (closed_exit (dedup inner) exit)
  | jump flow =>
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    have clean := block_checked (host := host) (restored entry inner done).2
    cases flow with
    | breakLoop => exact single (clean.seq after)
    | continueLoop | fallthrough => exact single clean

theorem core_ok (read : head.advance [.read x] = some head) (ready : Ready host head head a)
    (after : Valid host head Frame.start post) : Valid host head Frame.start (core x a post) := by
  have runs : Valid host head head (cycle x (a .back)) := cycle_ok read (ready .back)
  have last : Valid host head Frame.start (exits post (a .out)) := by
    cases h : a .out with
    | none => exact after
    | some q => exact after.branch (ready _ _ h)
  exact runs.seq last

theorem checked (pass : compile host hs p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at more
  split at more
  case isFalse => contradiction
  rename_i live
  obtain ⟨_,tail,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,bodyOK,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨head,ctx,step⟩ := enter start scanOK
  have after := Resume.emitted ctx (by intro _ _ _ _ _ h; contradiction) tail
  have ready := emitted ctx (finish_ok ctx after) bodyOK
  have read := read_step ctx live
  have ok := (block_checked step).seq ((block_checked read).seq (core_ok read ready after))
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

-- 源程序中的一轮，独立于生成的计划。普通出块才接上本层后续。
inductive Route : Body → List Instr → Exit → Prop where
  | leave : Route (.leave d) [] d
  | step {es : List Event} : Route rest ops d →
      Route (.step es rest) (es.map Event.instr ++ ops) d
  | direct {site : Direct.Site} : Route rest ops d →
      Route (.direct site rest) (site.source ++ ops) d
  | left : Route l ops d → Route (.branch z l r) (.read z :: ops) d
  | right : Route r ops d → Route (.branch z l r) (.read z :: ops) d
  | jump : Route inner ops d → d ≠ .jump .fallthrough → Route (.scope inner next) ops d
  | resume : Route inner front (.jump .fallthrough) → Route next ops d →
      Route (.scope inner next) (front ++ ops) d
  | loopStop : Route next ops d → Route (.loop z inner next) (.read z :: ops) d
  | loopBreak : Route inner front (.jump .breakLoop) → Route next ops d →
      Route (.loop z inner next) (.read z :: (front ++ ops)) d
  | loopReturn : Route inner ops (.ret t v) →
      Route (.loop z inner next) (.read z :: ops) (.ret t v)
  | loopAgain : Route inner front (.jump flow) → flow ≠ .breakLoop →
      Route (.loop z inner next) ops d →
      Route (.loop z inner next) (.read z :: (front ++ ops)) d

def Seen (a : EdgesAt α) (i : α) (ops : List Instr) (ks : List Key) :=
  ∃ q, a i = some q ∧ Trace q.code q.plan ops ks true

variable {ks : List Key} {d : Exit}

theorem seen_only {i : Dest} (seen : Trace piece.code piece.plan xs ks true) : Seen (only i piece) i xs ks :=
  ⟨piece,by simp [only],seen⟩

section
variable {i : α} {a b : EdgesAt α} {k : KontAt α}
theorem Seen.add (front : List Instr) (seen : Seen a i xs ks) :
    Seen (prepend front a) i (front ++ xs) ks := by
  obtain ⟨q,edge,run⟩ := seen
  exact ⟨(Piece.block front).seq q,by simp [prepend,edge],
    Trace.next (ks := []) (.resource .done) run⟩

theorem Seen.left (seen : Seen a i xs ks) : Seen (fun j => choose (a j) (b j)) i xs ks := by
  obtain ⟨q,edge,run⟩ := seen
  cases h : b i with
  | none => exact ⟨q,by simp [edge,h,choose],run⟩
  | some r => exact ⟨q.branch r,by simp [edge,h,choose],.left run⟩

theorem Seen.right (seen : Seen b i xs ks) : Seen (fun j => choose (a j) (b j)) i xs ks := by
  obtain ⟨q,edge,run⟩ := seen
  cases h : a i with
  | none => exact ⟨q,by simp [edge,h,choose],run⟩
  | some l => exact ⟨l.branch q,by simp [edge,h,choose],.right run⟩

variable {inner : EdgesAt (Option α)}

-- 无论走零轮还是直接跳出，先读一次本层条件。
theorem seen_exit (seen : Seen (fun j => choose (b j) (inner (some j))) i xs ks) :
    Seen (nested x inner b) i (.read x :: xs) ks := by
  obtain ⟨q,edge,run⟩ := seen
  have empty : Trace (cycle x (inner none)).code (cycle x (inner none)).plan [] [] true := by
    cases inner none with
    | none => exact .resource .done
    | some => exact .stop
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨q,edge,rfl⟩,
    Trace.next (xs := [.read x]) (ks := []) (.resource .done) (Trace.next empty run)⟩

-- 在已经覆盖的循环路径前加一轮。本轮清理后才重读条件。
theorem seen_again_with {prior : List Key} (back : Seen inner none ys prior)
    (rest : Seen (nested x inner b) i xs ks) :
    Seen (nested x inner b) i (.read x :: (ys ++ xs)) (prior ++ ks) := by
  obtain ⟨r,hit,one⟩ := back
  obtain ⟨q,edge,run⟩ := rest
  refine ⟨q,edge,?_⟩
  obtain ⟨tail,_,eq⟩ := Option.map_eq_some_iff.mp edge
  subst q
  rw [hit] at run ⊢
  cases run with
  | next first last =>
    cases first with
    | resource obs =>
      cases obs
      cases last with
      | next steps rest =>
        have again := Trace.again (Trace.next (js := []) one
          (Trace.resource (p := E.Program.block [.read x]) (E.Observe.done (xs := [.read x])))) steps
        simpa only [List.append_assoc,List.append_nil,List.nil_append,List.cons_append,cycle,Piece.repeatBody,Piece.seq,test,Piece.block] using
          Trace.next (a := (test x).code) (l := (test x).plan) (xs := [.read x]) (ks := [])
            (.resource .done) (Trace.next again rest)

theorem seen_again (back : Seen inner none ys [])
    (rest : Seen (nested x inner b) i xs ks) :
    Seen (nested x inner b) i (.read x :: (ys ++ xs)) ks :=
  seen_again_with back rest

theorem bypass {next : Option (EdgesAt α)} (ne : d ≠ .jump .fallthrough) :
    onLeave base outer k next d = k d := by
  cases d with
  | ret => rfl
  | jump flow => cases flow <;> first | contradiction | rfl

-- 在目标边中找到对应的源路径，允许插入离开作用域所需的清理。
theorem selected (ctx : Context st ns f) (pass : emit st ns k body = some a)
    (route : Route body xs d) :
    ∃ mid names frame ops edge, Context mid names frame ∧ source ops = xs ∧
      f.advance ops = some frame ∧ k d mid names = some edge ∧
      ∀ i ys ks, Seen edge i ys ks → Seen a i (ops ++ ys) ks := by
  induction route generalizing α st ns f with
  | leave => exact ⟨st,ns,f,[],a,ctx,rfl,Frame.advance_iff.mpr rfl,pass,fun _ _ _ h => h⟩
  | step _ ih =>
    rw [emit] at pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanOK
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,source_events,src]
    · intro i ys ks seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | direct _ ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Direct.advance ctx call
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,Direct.source call,src]
    · intro i ys ks seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | left _ ih | right _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    first | have found := ih ctx l | have found := ih ctx r
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := found
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat (read_step ctx live) ran,atExit,?_⟩
    · rw [source_append,src]; rfl
    · intro i ys ks seen
      rw [List.append_assoc]
      first | exact ((extend i _ _ seen).left).add _ | exact ((extend i _ _ seen).right).add _
  | jump _ ne ih =>
    rw [emit] at pass
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih ctx pass
    refine ⟨mid,names,g,ops,edge,final,src,ran,?_,extend⟩
    rwa [bypass ne] at atExit
  | resume _ _ ih jh =>
    rw [emit] at pass
    obtain ⟨_,_,_,front,_,inner,src,ran,atExit,extend⟩ := ih ctx pass
    obtain ⟨clean,done,more⟩ := Option.bind_eq_some_iff.mp atExit
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have back := Target.cat ran (restored ctx inner done).2
    obtain ⟨mid,names,g,ops,edge,final,src',ran',atExit',extend'⟩ := jh ctx tail
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat back ran',atExit',?_⟩
    · rw [source_append,source_append,src,source_restore done,List.append_nil,src']
    · intro i ys ks seen
      simp only [List.append_assoc]
      exact extend _ _ _ ((extend' _ _ _ seen).add _)
  | loopStop _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih ctx tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat (read_step ctx live) ran,atExit,?_⟩
    · rw [source_append,src]; rfl
    · exact fun _ _ _ seen => seen_exit (extend _ _ _ seen).left
  | loopBreak _ _ ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,loopOK,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := ih ctx loopOK
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    have back := Target.cat ran (restored ctx inner done).2
    obtain ⟨_,_,_,_,_,final,src',ran',atExit',extend'⟩ := jh ctx tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat (read_step ctx live) (Target.cat back ran'),atExit',?_⟩
    · rw [source_append,source_append,source_append,src,source_restore done,List.append_nil,src']; rfl
    · intro i ys ks seen
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      apply seen_exit
      apply Seen.right
      exact extend (some i) _ _ ((extend' _ _ _ seen).add _)
  | loopReturn _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,loopOK,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := ih ctx loopOK
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    refine ⟨_,_,_,_,_,inner,?_,Target.cat (read_step ctx live) ran,done,?_⟩
    · rw [source_append,src]; rfl
    · intro i ys ks seen
      exact seen_exit (Seen.right (extend (some i) _ _ seen))
  | @loopAgain _ _ flow _ _ _ _ _ ne _ ih jh =>
    obtain ⟨_,_,_,_,_,final,src',ran',atExit',extend'⟩ := jh ctx pass
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,loopOK,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,ops,_,inner,src,ran,atExit,extend⟩ := ih ctx loopOK
    obtain ⟨clean,done,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    have back := Target.cat ran (restored ctx inner done).2
    refine ⟨_,_,_,_,_,final,?_,Target.cat (read_step ctx live) (Target.cat back ran'),atExit',?_⟩
    · rw [source_append,source_append,source_append,src,source_restore done,List.append_nil,src']; rfl
    · intro i ys ks seen
      rw [List.append_assoc,List.append_assoc]
      apply seen_again _ (extend' _ _ _ seen)
      apply extend
      cases flow with
      | breakLoop => contradiction
      | fallthrough | continueLoop => exact ⟨.block clean,rfl,.resource .done⟩
end

-- 已读过第一次条件。归纳任意有限次回边，每次结束只重读一次条件。
inductive Rounds (prog : Program) : List Instr → Prop where
  | zero : Rounds prog []
  | more : Route prog.body front (.jump flow) → flow ≠ .breakLoop → Rounds prog rest →
      Rounds prog (front ++ (.read prog.test :: rest))

inductive Last (prog : Program) : List Instr → Tag → Value → Prop where
  | stop : Resume.Route prog.after ops (some (t,v)) → Last prog ops t v
  | breakLoop : Route prog.body front (.jump .breakLoop) →
      Resume.Route prog.after rest (some (t,v)) → Last prog (front ++ rest) t v
  | ret : Route prog.body ops (.ret t v) → Last prog ops t v

inductive Path (prog : Program) : List Instr → Tag → Value → Prop where
  | run : Rounds prog rounds → Last prog last t v →
      Path prog (prog.before.map Event.instr ++ (.read prog.test :: (rounds ++ last))) t v

variable {t : Tag} {v : Value}

theorem rounds (ctx : Context base outer head) (read : head.advance [.read p.test] = some head)
    (pass : emit base outer (finish host hs base outer post) p.body = some a)
    (path : Rounds p xs) :
    ∃ ops, source ops = xs ∧ head.advance ops = some head ∧
      Trace (cycle p.test (a .back)).code (cycle p.test (a .back)).plan ops [] true := by
  induction path with
  | zero =>
    refine ⟨[],rfl,Frame.advance_iff.mpr rfl,?_⟩
    cases a .back with
    | none => exact .resource .done
    | some => exact .stop
  | @more front flow rest route ne _ ih =>
    obtain ⟨_,_,_,ops,_,inner,src,ran,atExit,extend⟩ := selected ctx pass route
    obtain ⟨clean,done,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    have edge : Seen a .back (ops ++ clean) [] := by
      apply extend
      cases flow with
      | breakLoop => contradiction
      | fallthrough | continueLoop => exact seen_only (.resource .done)
    obtain ⟨q,back,seen⟩ := edge
    obtain ⟨tail,src',ran',trace⟩ := ih
    have step := Target.cat ran (restored ctx inner done).2
    refine ⟨_,?_,Target.cat (Target.cat step read) ran',?_⟩
    · rw [source_append,source_append,source_append,src,source_restore done,List.append_nil,
        src',List.append_assoc]
      rfl
    · rw [back] at trace ⊢
      exact Trace.again (ks := []) (js := [])
        (Trace.next (ks := []) (js := []) seen (.resource .done)) trace

-- 找到返回之前的实际帧。循环退出后这份证据可接到多字段交接定理。
def Located (host : List Key) (hs : Cases Handler) (f : E.State) (q : Piece)
    (src : List Instr) (t : Tag) (v : Value) : Prop :=
  ∃ mid names g ops exit, Context mid names g ∧ source ops = src ∧
    f.advance ops = some g ∧ close host mid names v (hs.get t) = some exit ∧
    ∀ ys ks, Trace exit.code exit.plan ys ks true →
      Trace q.code q.plan (ops ++ ys) ks true

theorem post_path (ctx : Context base outer head)
    (tail : Resume.emit host hs base outer (fun _ _ => none) p.after = some post)
    (route : Resume.Route p.after xs (some (t,v))) :
    Located host hs head post xs t v := by
  obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := Resume.selected ctx tail route
  exact ⟨_,_,_,_,_,dedup inner,src,ran,atExit,extend⟩

theorem outside (seen : Seen a .out xs ks) :
    Trace (exits post (a .out)).code (exits post (a .out)).plan xs ks true := by
  obtain ⟨_,eq,run⟩ := seen
  rw [eq]
  exact .right run

theorem last_path (ctx : Context base outer head)
    (pass : emit base outer (finish host hs base outer post) p.body = some a)
    (tail : Resume.emit host hs base outer (fun _ _ => none) p.after = some post)
    (path : Last p xs t v) :
    Located host hs head (exits post (a .out)) xs t v := by
  cases path with
  | stop route =>
    obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := post_path ctx tail route
    refine ⟨_,_,_,_,_,inner,src,ran,atExit,?_⟩
    intro ys ks seen
    cases a .out with
    | none => exact extend _ _ seen
    | some => exact .left (extend _ _ seen)
  | breakLoop route rest =>
    obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := selected ctx pass route
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    have back := Target.cat ran (restored ctx inner done).2
    obtain ⟨_,_,_,_,_,final,src',ran',atExit',extend'⟩ := post_path ctx tail rest
    refine ⟨_,_,_,_,_,final,?_,Target.cat back ran',atExit',?_⟩
    · rw [source_append,source_append,src,source_restore done,List.append_nil,src']
    · intro ys ks seen
      simp only [List.append_assoc]
      exact outside (extend _ _ _ (seen_only
        (Trace.next (ks := []) (.resource .done) (extend' _ _ seen))))
  | ret route =>
    obtain ⟨_,_,_,_,_,inner,src,ran,atExit,extend⟩ := selected ctx pass route
    obtain ⟨_,closed,eq⟩ := Option.bind_eq_some_iff.mp atExit
    cases eq
    exact ⟨_,_,_,_,_,dedup inner,src,ran,closed,fun _ _ seen =>
      outside (extend _ _ _ (seen_only seen))⟩

theorem located (pass : compile host hs p = some piece) (path : Path p xs t v) :
    Located host hs Frame.start piece xs t v := by
  obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at more
  split at more
  case isFalse => contradiction
  rename_i live
  obtain ⟨_,tail,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,bodyOK,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨head,ctx,step⟩ := enter start scanOK
  have read := read_step ctx live
  cases path with
  | run repeatPath finalPath =>
    obtain ⟨_,src,back,trace⟩ := rounds ctx read bodyOK repeatPath
    obtain ⟨_,_,_,_,_,inner,src',ran,atExit,extend⟩ := last_path ctx bodyOK tail finalPath
    refine ⟨_,_,_,_,_,inner,?_,Target.cat step (Target.cat read (Target.cat back ran)),atExit,?_⟩
    · rw [source_append,source_events,source_append,source_append,src,src']; rfl
    · intro ys ks seen
      simp only [List.append_assoc]
      exact Trace.next (ks := []) (.resource .done) (Trace.next (ks := []) (.resource .done)
        (Trace.next (ks := []) trace (extend _ _ seen)))

theorem execution (pass : compile host hs p = some piece) (path : Path p xs t v)
    (use : Run (hs.get t).body ys ks) :
    ∃ ops names, source ops = xs ∧ Complete host piece (hs.get t) v names ops ys ks := by
  obtain ⟨_,_,_,ops,_,ctx,src,step,atExit,extend⟩ := located pass path
  exact ⟨ops,_,src,complete_from (checked pass) ctx step atExit extend use⟩

-- 停在任意一次条件读取之后，无需假设循环将来退出。也可截在已走过的清理中间。
theorem safe_rounds (pass : compile host hs p = some piece) (path : Rounds p xs) :
    ∃ ops, source ops = p.before.map Event.instr ++ (.read p.test :: xs) ∧
      ∀ cut, List.IsPrefix cut ops →
        Owner.SafeRun cut := by
  obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at more
  split at more
  case isFalse => contradiction
  rename_i live
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,bodyOK,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨head,ctx,step⟩ := enter start scanOK
  have read := read_step ctx live
  obtain ⟨ops,src,back,_⟩ := rounds ctx read bodyOK path
  have typed := (block_checked (host := host) (Target.cat step (Target.cat read back))).resource
  refine ⟨p.before.map Event.instr ++ ([.read p.test] ++ ops),?_,?_⟩
  · rw [source_append,source_events,source_append,src]; rfl
  · intro cut pre
    have wf : NoFuture {} := by intro a s gen hit; cases hit
    exact E.prefix_sound typed wf rfl .done pre

-- 即使循环体每次进入都 return，零轮也可能直接抵达后段。
theorem must_return (pass : compile host hs p = some piece)
    (missing : Resume.Route p.after xs none) : False := by
  obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at more
  split at more
  case isFalse => contradiction
  obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,ctx,_⟩ := enter start scanOK
  obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := Resume.selected ctx tail missing
  contradiction

end SHITalgebra.L1.Loop
