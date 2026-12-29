import SHITalgebra.Derived.L1.L1Unified

/-! 统一顺序片段的有限源路径。资源指令和能力请求分别保序。
    路径由语句树、返回标签和抽象条件选择给出，不依赖 lower 的执行计划。 -/
namespace SHITalgebra.L1.Unified
open Owner Creation
open Owner.Aggregate (Value)
open Owner.Dispatch (Tag Cases)
open E.Capability (Key Trace)
open Unwind (Context Handler Piece)
open Loop (Exit Seen EdgesAt KontAt)
open Resume (source source_append source_events source_restore restored)

private theorem seenElements {α : Type} {a : EdgesAt α} {i : α} {xs : List Instr} {ks : List Key}
    (l : RecGrow.Layout) (front : List Instr) (seen : Seen a i xs ks) :
    Seen (before (elements l front) a) i (front ++ xs) ks := by
  obtain ⟨q,edge,run⟩ := seen
  exact ⟨(elements l front).seq q,by simp [before,edge],
    Trace.next (ks := []) (.resource .done) run⟩

def returnedMoves (sig : Signature) (t : Tag) (v : Value) :=
  Bundle.moves ((Unwind.connect v (sig.into.get t)).getD [])

-- 路径记录交接的 move。自动清理由目标计划补入，释放引起的能力请求仍然可见。
inductive Route : Body → List Instr → List Key → Exit → Prop where
  | leave : Route (.leave d) [] [] d
  | step {es : List Event} : Route rest ops ks d →
      Route (.step es rest) (es.map Event.instr ++ ops) ks d
  | direct {site : Direct.Site} : Route rest ops ks d →
      Route (.direct site rest) (site.source ++ ops) ks d
  | recursive {site : UnifiedRec.Site} {events : List Event} :
      site.Returns events → Route rest ops ks d →
      Route (.recursive site rest) (events.map Event.instr ++ ops) ks d
  | changeArgs {site : UnifiedChange.Site} (depth : Nat) : Route rest ops ks d →
      Route (.changeArgs site rest) (UnifiedChange.source site.defs site.target depth ++ ops) ks d
  | container : Route rest ops ks d → Route (.container l vs b rest)
      ((RecUse.events l vs b).map Event.instr ++ ops) ks d
  | takeLast : Route (Cases.get ⟨yes,no⟩ input.tag) ops ks d →
      Route (.takeLast l s input yes no)
        ((TakeLast.events (UnifiedContainer.take l s) input).map Event.instr ++ ops) ks d
  | parReturn {site : UnifiedJoin.Site} : Route rest ops ks d →
      Route (.parReturn site rest) (UnifiedJoin.source site.spec site.trace ++ ops) ks d
  | channel {site : UnifiedChannel.Site} : Route rest ops ks d →
      Route (.channel site rest) (UnifiedChannel.source site.spec.queue site.actions ++ ops) ks d
  | parallel {site : UnifiedParallel.Site} : Route rest ops ks d →
      Route (.parallel site rest) (UnifiedParallel.ops site.trace ++ ops) ks d
  -- Route 投影整槽和能力。窗口自己的字节事件由 view_exit 保留。
  | view : Route rest ops ks d → Route (.view site rest) ops ks d
  | lexical : Run stmt front js → Route rest ops ks d →
      Route (.lexical stmt rest) (source front ++ ops) (js ++ ks) d
  | left : Route l ops ks d → Route (.branch z l r) (.read z :: ops) ks d
  | right : Route r ops ks d → Route (.branch z l r) (.read z :: ops) ks d
  | jump : Route inner ops ks d → d ≠ .jump .fallthrough → Route (.scope inner next) ops ks d
  | resume : Route inner front js (.jump .fallthrough) → Route next ops ks d →
      Route (.scope inner next) (front ++ ops) (js ++ ks) d
  | loopStop : Route next ops ks d → Route (.loop z inner next) (.read z :: ops) ks d
  | loopBreak : Route inner front js (.jump .breakLoop) → Route next ops ks d →
      Route (.loop z inner next) (.read z :: (front ++ ops)) (js ++ ks) d
  | loopReturn : Route inner ops ks (.ret t v) →
      Route (.loop z inner next) (.read z :: ops) ks (.ret t v)
  | loopAgain : Route inner front js (.jump flow) → flow ≠ .breakLoop →
      Route (.loop z inner next) ops ks d →
      Route (.loop z inner next) (.read z :: (front ++ ops)) (js ++ ks) d
  | call : Route callee front js (.ret t v) → Route (Cases.get ⟨yes,no⟩ t) ops ks d →
      Route (.call sig callee yes no) (front ++ returnedMoves sig t v ++ ops) (js ++ ks) d

variable {α : Type} {st : State} {ns : List Name} {f : E.State} {host : List Key}
  {a : Access} {k : KontAt α} {edges : EdgesAt α} {body : Body}
  {xs ys : List Instr} {ks js : List Key} {d : Exit} {t : Tag} {v : Value}
  {hs : Cases Handler} {piece : Piece}

private theorem lexical_step {s : Stmt} (ctx : Context st ns f)
    (pass : L1.valid st.env st.table.live host s = true) (run : Run s xs ks) :
    f.advance xs = some f := by
  obtain ⟨_,typed,same⟩ := (E.verified (Unwind.statement ctx pass).resource).2
    (L1.coverage run).observe
  exact (same rfl) ▸ typed

private theorem seen_before {s : Stmt} {i : α} (run : Run s xs ks)
    (seen : Seen edges i ys js) :
    Seen (before (.stmt s) edges) i (xs ++ ys) (ks ++ js) := by
  obtain ⟨q,hit,trace⟩ := seen
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨q,hit,rfl⟩,Trace.next (L1.coverage run) trace⟩

private theorem moves_match {sig : Signature} {callee yes no : Body}
    {mid out : State} {names : List Name}
    (pass : Callee.handoff st ns (sig.site callee yes no) t v mid names = some (out,xs)) :
    source xs = returnedMoves sig t v := by
  obtain ⟨⟨fields,shape,clean⟩,_⟩ := Callee.handed pass
  have eq : Unwind.connect v (sig.into.get t) = some fields := by cases t <;> exact shape
  rw [Direct.source_unwind clean,returnedMoves,eq]
  rfl

theorem selected (ctx : Context st ns f) (pass : emit host a st ns k body = some edges)
    (route : Route body xs ks d) :
    ∃ mid names frame ops edge, Context mid names frame ∧ source ops = xs ∧
      f.advance ops = some frame ∧ k d mid names = some edge ∧
      ∀ i ys js, Seen edge i ys js → Seen edges i (ops ++ ys) (ks ++ js) := by
  induction route generalizing α a st ns f with
  | leave => exact ⟨st,ns,f,[],edges,ctx,rfl,Frame.advance_iff.mpr rfl,pass,fun _ _ _ h => h⟩
  | step _ ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Unwind.enter ctx scanOK
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,source_events,src]
    · intro i ys ks seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | direct _ ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Direct.advance ctx call
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,Direct.source call,src]
    · intro i ys ks seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | recursive returned _ ih =>
    obtain ⟨bits,ran⟩ := returned
    obtain ⟨_,_,observed,_,step,_⟩ := recursive_prefix ctx pass bits
    rw [ran] at observed
    cases observed
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨_,_,_,_,_,final,src,ran',atExit,extend⟩ := ih ctx tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat step ran',atExit,?_⟩
    · rw [source_append,source_events,src]
    · intro i ys keys seen
      obtain ⟨q,hit,trace⟩ := extend i _ _ seen
      rw [List.append_assoc]
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨q,hit,rfl⟩,
        Trace.next (ks := []) (UnifiedRec.covered ran) trace⟩
  | changeArgs depth _ ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,inner,front,step,seen,_⟩ := UnifiedChange.selected ctx call depth
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,front,src]
    · intro i ys keys after
      obtain ⟨q,hit,trace⟩ := extend i _ _ after
      rw [List.append_assoc]
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨q,hit,rfl⟩,Trace.next (ks := []) seen trace⟩
  | @container _ _ _ _ _ vs _ _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨_,inner,step⟩ := UnifiedContainer.session ctx gate.2 vs
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,UnifiedContainer.session_source,src]
    · intro i ys keys seen
      rw [List.append_assoc]
      exact seenElements _ _ (extend i _ _ seen)
  | takeLast _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,root,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,yes,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,no,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := UnifiedContainer.taken ctx gate.2 root ‹TakeLast.Input›
    cases ‹TakeLast.Input›
    all_goals
      first | have found := ih inner no | have found := ih inner yes
      obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := found
      refine ⟨_,_,_,_,_,final,?_,Target.cat step ran,atExit,?_⟩
      · rw [source_append,UnifiedContainer.take_source,src]
      · intro i ys keys seen
        rw [List.append_assoc]
        first | exact (seenElements _ _ (extend i _ _ seen)).right
              | exact (seenElements _ _ (extend i _ _ seen)).left
  | @parReturn _ _ _ _ site _ ih =>
    obtain ⟨_,_,_,_,prep,after,next,rfl,all⟩ := par_return_exit ctx pass
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih after next
    refine ⟨_,_,_,_,_,final,?_,Target.cat (all _ site.order).1 ran,atExit,?_⟩
    · rw [source_append,UnifiedJoin.visible prep,src]
    · intro i ys keys seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | channel _ ih =>
    obtain ⟨_,_,_,_,_,_,after,step,visible,next,rfl,_⟩ := channel_exit ctx pass
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih after next
    refine ⟨_,_,_,_,_,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,visible,src]
    · intro i ys keys seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | @parallel _ _ _ _ site _ ih =>
    obtain ⟨_,tail,next,rfl,all⟩ := parallel_exit ctx pass
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih ctx next
    refine ⟨_,_,_,_,_,final,?_,Target.cat (all _ site.order).1 ran,atExit,?_⟩
    · rw [source_append,UnifiedParallel.visible,src]
    · intro i ys keys seen
      rw [List.append_assoc]
      exact (extend i _ _ seen).add _
  | view _ ih =>
    rw [emit] at pass
    obtain ⟨q,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih ctx tail
    refine ⟨_,_,_,_,_,final,src,ran,atExit,?_⟩
    intro i ys keys seen
    obtain ⟨piece,hit,trace⟩ := extend i _ _ seen
    exact ⟨q.piece.seq piece,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,
      Trace.next (xs := []) (ks := []) (.resource .done) trace⟩
  | lexical run _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i valid
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨_,_,_,_,_,final,src,ran,atExit,extend⟩ := ih ctx tail
    refine ⟨_,_,_,_,_,final,?_,Target.cat (lexical_step ctx (Bool.and_eq_true_iff.mp valid).1 run) ran,
      atExit,?_⟩
    · rw [source_append,src]
    · intro i ys keys seen
      simp only [List.append_assoc]
      exact seen_before run (extend i _ _ seen)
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
    refine ⟨mid,names,g,_,edge,final,?_,Target.cat (Unwind.read_step ctx (Bool.and_eq_true_iff.mp live).1) ran,atExit,?_⟩
    · rw [source_append,src]; rfl
    · intro i ys ks seen
      rw [List.append_assoc]
      first | exact ((extend i _ _ seen).left).add _ | exact ((extend i _ _ seen).right).add _
  | jump _ ne ih =>
    rw [emit] at pass
    obtain ⟨mid,names,g,ops,edge,final,src,ran,atExit,extend⟩ := ih ctx pass
    refine ⟨mid,names,g,ops,edge,final,src,ran,?_,extend⟩
    rwa [Loop.bypass ne] at atExit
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
    refine ⟨_,_,_,_,_,final,?_,Target.cat (Unwind.read_step ctx (Bool.and_eq_true_iff.mp live).1) ran,atExit,?_⟩
    · rw [source_append,src]; rfl
    · exact fun _ _ _ seen => Loop.seen_exit (extend _ _ _ seen).left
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
    refine ⟨_,_,_,_,_,final,?_,Target.cat (Unwind.read_step ctx (Bool.and_eq_true_iff.mp live).1) (Target.cat back ran'),atExit',?_⟩
    · rw [source_append,source_append,source_append,src,source_restore done,List.append_nil,src']; rfl
    · intro i ys ks seen
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      apply Loop.seen_exit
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
    refine ⟨_,_,_,_,_,inner,?_,Target.cat (Unwind.read_step ctx (Bool.and_eq_true_iff.mp live).1) ran,done,?_⟩
    · rw [source_append,src]; rfl
    · intro i ys ks seen
      exact Loop.seen_exit (Seen.right (extend (some i) _ _ seen))
  | @loopAgain _ _ _ flow _ _ _ _ _ _ ne _ ih jh =>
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
    refine ⟨_,_,_,_,_,final,?_,Target.cat (Unwind.read_step ctx (Bool.and_eq_true_iff.mp live).1) (Target.cat back ran'),atExit',?_⟩
    · rw [source_append,source_append,source_append,src,source_restore done,List.append_nil,src']; rfl
    · intro i ys ks seen
      have turn := extend none clean [] (by
        cases flow with
        | breakLoop => contradiction
        | fallthrough | continueLoop => exact ⟨.block clean,rfl,.resource .done⟩)
      simpa only [List.append_assoc,List.append_nil,List.cons_append,List.nil_append] using
        Loop.seen_again_with turn (extend' i _ _ seen)
  | call _ _ ih jh =>
    simp only [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,_,_,front,_,mid,src,ran,atExit,extend⟩ := ih ctx pass
    obtain ⟨⟨_,_⟩,hand,more⟩ := Option.bind_eq_some_iff.mp atExit
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,out,step⟩ := Callee.advance mid hand
    obtain ⟨_,_,_,_,_,final,src',ran',last,extend'⟩ := jh out (by cases ‹Tag› <;> exact tail)
    refine ⟨_,_,_,_,_,final,?_,Target.cat (Target.cat ran step) ran',last,?_⟩
    · rw [source_append,source_append,src,moves_match hand,src']
    · intro i ys keys seen
      simp only [List.append_assoc]
      exact extend i _ _ ((extend' i _ _ seen).add _)

-- 无基例的递归也能通过资源检查。仅在要求存在完整源路径时使用这个充分条件。
def Body.Returnable : Body → Prop
  | .leave _ => True
  | .step _ b | .direct _ b | .lexical _ b | .changeArgs _ b | .view _ b
  | .parallel _ b | .channel _ b | .parReturn _ b => b.Returnable
  | .recursive site b => (∃ es, site.Returns es) ∧ b.Returnable
  | .container _ _ _ b => b.Returnable
  | .takeLast _ _ _ yes no => yes.Returnable ∧ no.Returnable
  | .branch _ l r | .scope l r => l.Returnable ∧ r.Returnable
  | .loop _ _ next => next.Returnable
  | .call _ callee yes no => callee.Returnable ∧ yes.Returnable ∧ no.Returnable

theorem route_exists (ctx : Context st ns f)
    (pass : emit host a st ns k body = some edges) (can : body.Returnable) :
    ∃ ops keys dest, Route body ops keys dest := by
  induction body generalizing α st ns f a with
  | leave => exact ⟨_,_,_,.leave⟩
  | step _ _ ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,inner,_⟩ := Unwind.enter ctx scanOK
    obtain ⟨_,_,_,route⟩ := ih inner tail can
    exact ⟨_,_,_,.step route⟩
  | direct _ _ ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,inner,_⟩ := Direct.advance ctx call
    obtain ⟨_,_,_,route⟩ := ih inner tail can
    exact ⟨_,_,_,.direct route⟩
  | recursive site _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,done⟩,after⟩ := can
    obtain ⟨_,_,_,route⟩ := ih ctx tail after
    exact ⟨_,_,_,.recursive done route⟩
  | changeArgs site _ ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,inner,_⟩ := UnifiedChange.checked (host := host) ctx call
    obtain ⟨_,_,_,route⟩ := ih inner tail can
    exact ⟨_,_,_,.changeArgs 0 route⟩
  | container l vs b _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,inner,_⟩ := UnifiedContainer.session ctx gate.2 vs
    obtain ⟨_,_,_,route⟩ := ih inner tail can
    exact ⟨_,_,_,.container route⟩
  | takeLast l s input yes no ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,root,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,inner,_⟩ := UnifiedContainer.taken ctx gate.2 root input
    cases input with
    | empty =>
      obtain ⟨_,_,_,route⟩ := jh inner right can.2
      exact ⟨_,_,_,.takeLast route⟩
    | last =>
      obtain ⟨_,_,_,route⟩ := ih inner left can.1
      exact ⟨_,_,_,.takeLast route⟩
  | parReturn _ _ ih =>
    obtain ⟨_,_,_,_,_,after,next,_⟩ := par_return_exit ctx pass
    obtain ⟨_,_,_,route⟩ := ih after next can
    exact ⟨_,_,_,.parReturn route⟩
  | channel _ _ ih =>
    obtain ⟨_,_,_,_,_,_,after,_,_,next,_⟩ := channel_exit ctx pass
    obtain ⟨_,_,_,route⟩ := ih after next can
    exact ⟨_,_,_,.channel route⟩
  | parallel _ _ ih =>
    obtain ⟨_,_,next,_⟩ := parallel_exit ctx pass
    obtain ⟨_,_,_,route⟩ := ih ctx next can
    exact ⟨_,_,_,.parallel route⟩
  | view _ _ ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,_,route⟩ := ih ctx tail can
    exact ⟨_,_,_,.view route⟩
  | lexical s _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,run⟩ := L1.has_trace s
    obtain ⟨_,_,_,route⟩ := ih ctx tail can
    exact ⟨_,_,_,.lexical run route⟩
  | branch _ _ _ ih _ | loop _ _ _ _ ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,part,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,_,route⟩ := ih ctx part (by first | exact can | exact can.1)
    first | exact ⟨_,_,_,.left route⟩ | exact ⟨_,_,_,.loopStop route⟩
  | scope _ _ ih jh =>
    rw [emit] at pass
    obtain ⟨_,_,d,route⟩ := ih ctx pass can.1
    by_cases normal : d = .jump .fallthrough
    · subst d
      obtain ⟨_,_,_,_,_,_,_,_,atExit,_⟩ := selected ctx pass route
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp atExit
      obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,_,rest⟩ := jh ctx tail can.2
      exact ⟨_,_,_,.resume route rest⟩
    exact ⟨_,_,_,.jump route normal⟩
  | call _ _ _ _ ih left right =>
    simp only [emit] at pass
    split at pass
    case isFalse => contradiction
    obtain ⟨_,_,d,route⟩ := ih ctx pass can.1
    obtain ⟨_,_,_,_,_,mid,_,_,atExit,_⟩ := selected ctx pass route
    cases d with
    | jump => contradiction
    | ret t v =>
      obtain ⟨⟨_,_⟩,hand,more⟩ := Option.bind_eq_some_iff.mp atExit
      obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,out,_⟩ := Callee.advance mid hand
      cases t with
      | ok =>
        obtain ⟨_,_,_,after⟩ := left out tail can.2.1
        exact ⟨_,_,_,.call route after⟩
      | err =>
        obtain ⟨_,_,_,after⟩ := right out tail can.2.2
        exact ⟨_,_,_,.call route after⟩

theorem no_jump {flow : Jump.Flow} (pass : lower host hs body = some piece)
    (path : Route body xs ks (.jump flow)) : False := by
  obtain ⟨_,built,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := selected Unwind.start built path
  contradiction

theorem returns (pass : lower host hs body = some piece) (can : body.Returnable) :
    ∃ ops keys tag value, Route body ops keys (.ret tag value) := by
  obtain ⟨_,built,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,d,route⟩ := route_exists Unwind.start built can
  cases d with
  | jump => exact (no_jump pass route).elim
  | ret => exact ⟨_,_,_,_,route⟩

-- 任意标签与相应处理器的有限源路径都能在同一计划中找到，先请求函数体的
-- 能力，再请求处理器的能力。返回包交接与最终堆清空沿用同一次执行。
theorem execution (pass : lower host hs body = some piece)
    (path : Route body xs ks (.ret t v)) (use : Run (hs.get t).body ys js) :
    ∃ ops names, source ops = xs ∧
      Unwind.Complete host piece (hs.get t) v names ops ys (ks ++ js) := by
  obtain ⟨_,built,edge⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,_,ops,_,ctx,src,step,done,extend⟩ := selected Unwind.start built path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  refine ⟨ops,_,src,Unwind.complete_with (checked pass) (Resume.dedup ctx) step closed ?_ use⟩
  intro tail keys seen
  obtain ⟨q,hit,trace⟩ := extend () tail keys ⟨exit,rfl,seen⟩
  rw [edge] at hit
  cases hit
  exact trace

-- 同一份见证同时支持完整回放与任意位置截断，包括结果交接和最终清理。
theorem coverage (pass : lower host hs body = some piece)
    (path : Route body xs ks (.ret t v)) (use : Run (hs.get t).body ys js) :
    ∃ ops handoff cleanup,
      source ops = xs ∧
      let all := ops ++ (handoff ++ (ys ++ cleanup))
      Trace piece.code piece.plan all (ks ++ js) true ∧
      (∀ key ∈ ks ++ js, key ∈ host) ∧
      (∀ cut, List.IsPrefix cut all →
        Owner.SafeRun cut) ∧
      Owner.ClosedRun all := by
  obtain ⟨ops,_,src,_,_,_,_,_,first,last,_,_,_,_,seen,grants,done⟩ := execution pass path use
  exact ⟨ops,first,last,src,seen,grants,fun _ pre => (safe_prefix pass seen pre).2,done⟩

theorem has_execution (pass : lower host hs body = some piece) (can : body.Returnable) :
    ∃ ops keys, Trace piece.code piece.plan ops keys true := by
  obtain ⟨_,_,t,_,route⟩ := returns pass can
  obtain ⟨_,_,use⟩ := L1.has_trace (hs.get t).body
  obtain ⟨_,_,_,_,seen,_⟩ := coverage pass route use
  exact ⟨_,_,seen⟩

end SHITalgebra.L1.Unified
