import SHITalgebra.Derived.L1.L1Unwind

/-! 正常出块只清理本层，提前返回则直接移交整个返回包。
    入口保存的是资源表和分配依赖。外层数据的写入在出块后仍然可见。 -/
namespace SHITalgebra.L1.Resume
open Owner Creation
open Owner.Dispatch (Tag Cases)
open Owner.Aggregate (Value)
open E.Capability (Key Trace)
open SHITalgebra.L1.Unwind

def locals (base : State) (ns : List Name) :=
  (ns.filter fun x => (base.env x).isNone).eraseDups

-- 只比较两端有限的名字集合。退出时还要恢复父边、分配器和创建顺序。
def restore (base : State) (outer : List Name) (st : State) (ns : List Name) :
    Option (List Instr) := do
  let (out,ops) ← unwind st (locals base ns) []
  if out.history = base.history ∧
      (outer ++ ns).all (fun x => out.env x == base.env x) = true then
    some ops
  else none

variable {base st : State} {outer ns : List Name} {f g : E.State} {xs : List Instr}

theorem restored (entry : Context base outer f) (inner : Context st ns g)
    (pass : restore base outer st ns = some xs) :
    unwind st (locals base ns) [] = some (base,xs) ∧ g.advance xs = some f := by
  obtain ⟨⟨out,ops⟩,clean,gate⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at gate
  split at gate
  case isFalse => contradiction
  rename_i agree
  cases gate
  obtain ⟨typed,_,_,_,finished⟩ := bridge inner.good clean
  obtain ⟨h,wf,proj⟩ := inner.heap
  obtain ⟨ok,origin,_⟩ := finish_sound inner.good wf proj finished
  have cover : ∀ x s, out.env x = some s → x ∈ ns := by
    intro x s hit
    exact inner.live x s ((origin x s hit).resolve_left (by simp)).2
  obtain ⟨last,ctx,step⟩ := advance inner ok typed cover
  have names : out.env = base.env := by
    funext x
    by_cases mem : x ∈ outer ++ ns
    · exact beq_iff_eq.mp (List.all_eq_true.mp agree.2 x mem)
    have a : out.env x = none := by
      cases hit : out.env x with
      | none => rfl
      | some s => exact (mem (List.mem_append_right _ (cover x s hit))).elim
    have b : base.env x = none := by
      cases hit : base.env x with
      | none => rfl
      | some s => exact (mem (List.mem_append_left _ (entry.live x s hit))).elim
    exact a.trans b.symm
  have eq : last = f := Frame.same_frame (by rw [ctx.env,entry.env,names]) (by simp)
  subst last
  have tables := ctx.table.symm.trans entry.table
  have identical : out = base := by
    cases out; cases base
    exact (State.mk.injEq ..).mpr ⟨names,tables,agree.1⟩
  exact ⟨identical ▸ clean,step⟩

theorem restore_code (pass : restore base outer st ns = some xs) :
    xs = cleanup st.env (Bundle.owners st.env (locals base ns) st.history.created.reverse) := by
  obtain ⟨⟨_,_⟩,clean,gate⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at gate
  split at gate
  case isFalse => contradiction
  cases gate
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp clean
  obtain ⟨_,moved,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  cases moved
  rfl

theorem cleaned {h : Heap} (entry : Context base outer f) (inner : Context st ns g)
    (pass : restore base outer st ns = some xs) (wf : NoFuture h) (proj : project h = st.table) :
    ∃ k, evalWith Heap.step st.env h xs = some (base.env,k) ∧
      project k = base.table ∧ NoFuture k ∧
      ResultExit.Delivered st h (locals base ns) [] base k ∧
      ∀ s, base.table.live s = true → k.data s = h.data s ∧ k.epoch s = h.epoch s := by
  obtain ⟨k,ran,same,safe,done⟩ :=
    (delivered inner.good wf proj (restored entry inner pass).1).2
  refine ⟨k,ran,same,safe,done,?_⟩
  have owns := inner.good.owns
  rw [← proj] at owns
  rw [restore_code pass] at ran
  obtain ⟨_,_,_,exec,spec,_⟩ := cleanup_spec
    (Bundle.owners st.env (locals base ns) st.history.created.reverse) wf owns
  rw [ran] at exec
  cases exec
  intro s live
  apply spec.kept
  intro hit
  rw [← same] at live
  simp [project,(spec.freed s hit).1] at live

-- done 只表示走到本层末尾。函数最外层必须返回一个有标签的值。
inductive Block where
  | done
  | ret (tag : Tag) (payload : Value)
  | step (events : List Event) (rest : Block)
  | branch (test : Name) (yes no : Block)
  | scope (body next : Block)

abbrev Kont := State → List Name → Option Piece

def attach (base : State) (outer : List Name) (next : Option Piece) : Kont := fun st ns => do
  let ops ← restore base outer st ns
  return (Piece.block ops).seq (← next)

def emit (host : List Key) (hs : Cases Handler) (st : State) (ns : List Name) (k : Kont) :
    Block → Option Piece
  | .done => k st ns
  | .ret t v => close host st ns.eraseDups v (hs.get t)
  | .step es rest => do
    let mid ← scan st es
    let ops := es.map Event.instr
    let tail ← emit host hs mid (ns ++ bindings ops) k rest
    return (Piece.block ops).seq tail
  | .branch x a b => do
    if (st.env x).isSome then
      let l ← emit host hs st ns k a
      let r ← emit host hs st ns k b
      return (Piece.stmt (.read x)).seq (l.branch r)
    else none
  | .scope body next =>
    emit host hs st ns (attach st ns (emit host hs st ns k next)) body

def compile (host : List Key) (hs : Cases Handler) := emit host hs {} [] (fun _ _ => none)

variable {host : List Key} {hs : Cases Handler} {p : Block} {k : Kont} {piece : Piece}

def Good (host : List Key) (k : Kont) : Prop :=
  ∀ {s names frame r}, Context s names frame → k s names = some r →
    Result.Checked host frame Frame.start r.code r.plan

theorem dedup (ctx : Context st ns f) : Context st ns.eraseDups f :=
  {ctx with live := fun x s hit => List.mem_eraseDups.mpr (ctx.live x s hit)}

theorem emitted (ctx : Context st ns f) (safe : Good host k)
    (pass : emit host hs st ns k p = some piece) :
    Result.Checked host f Frame.start piece.code piece.plan := by
  induction p generalizing st ns f k piece with
  | done => exact safe ctx pass
  | ret => exact closed_exit (dedup ctx) pass
  | step es rest ih =>
    rw [emit] at pass
    obtain ⟨_,scanned,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanned
    exact (block_checked step).seq (ih inner safe tail)
  | branch x a b ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i live
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact (statement (s := .read x) ctx (host := host) live).seq
      ((ih ctx safe l).branch (jh ctx safe r))
  | scope body next ih jh =>
    rw [emit] at pass
    refine ih ctx ?_ pass
    intro s names frame r inner link
    obtain ⟨ops,done,more⟩ := Option.bind_eq_some_iff.mp link
    obtain ⟨tail,ok,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact (block_checked (restored ctx inner done).2).seq (jh ctx safe ok)

theorem checked (pass : compile host hs p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  have c := emitted start (k := fun _ _ => none) (by intro _ _ _ _ _ h; contradiction) pass
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr c.resource,c.grants⟩

-- 源路径不包含清理指令，也不依赖检查器是否通过。只在正常出块时接续 next。
abbrev Exit := Option (Tag × Value)

inductive Route : Block → List Instr → Exit → Prop where
  | done : Route .done [] none
  | ret : Route (.ret t v) [] (some (t,v))
  | step {es : List Event} : Route rest ops result →
      Route (.step es rest) (es.map Event.instr ++ ops) result
  | left : Route a ops result → Route (.branch x a b) (.read x :: ops) result
  | right : Route b ops result → Route (.branch x a b) (.read x :: ops) result
  | early : Route body ops (some tv) → Route (.scope body next) ops (some tv)
  | resume : Route body ops none → Route next ys result →
      Route (.scope body next) (ops ++ ys) result

def source (ops : List Instr) := ops.filter fun
  | .free _ => false
  | _ => true

theorem source_append (a b : List Instr) : source (a ++ b) = source a ++ source b :=
  List.filter_append a b

theorem source_events (es : List Event) : source (es.map Event.instr) = es.map Event.instr := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [source,Event.instr] at ih ⊢ <;> exact ih

theorem source_restore (pass : restore base outer st ns = some xs) : source xs = [] := by
  rw [restore_code pass]
  suffices ∀ e names, source (cleanup e names) = [] from this _ _
  intro e names
  induction names generalizing e with
  | nil => rfl
  | cons x names ih =>
    cases h : e x <;> simp [source,cleanup,h] at ih ⊢ <;> apply ih

def exitAt (host : List Key) (hs : Cases Handler) (st : State) (ns : List Name)
    (k : Kont) : Exit → Option Piece
  | none => k st ns
  | some (t,v) => close host st ns.eraseDups v (hs.get t)

-- 在同一计划中定位出口。执行到该点时只允许在源操作之间插入自动清理。
theorem selected {result : Exit} (ctx : Context st ns f)
    (pass : emit host hs st ns k p = some piece) (route : Route p xs result) :
    ∃ mid names frame ops exit, Context mid names frame ∧ source ops = xs ∧
      f.advance ops = some frame ∧ exitAt host hs mid names k result = some exit ∧
      ∀ ys ks, Trace exit.code exit.plan ys ks true →
        Trace piece.code piece.plan (ops ++ ys) ks true := by
  induction route generalizing st ns f k piece with
  | done | ret =>
    exact ⟨st,ns,f,[],piece,ctx,rfl,Frame.advance_iff.mpr rfl,pass,fun _ _ h => h⟩
  | step _ ih =>
    rw [emit] at pass
    obtain ⟨_,scanOK,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := enter ctx scanOK
    obtain ⟨mid,names,g,ops,exit,final,src,ran,atExit,extend⟩ := ih inner tail
    refine ⟨mid,names,g,_,exit,final,?_,Target.cat step ran,atExit,?_⟩
    · rw [source_append,source_events,src]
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
    obtain ⟨mid,names,g,ops,exit,final,src,ran,atExit,extend⟩ := found
    refine ⟨mid,names,g,_,exit,final,?_,Target.cat (read_step ctx test) ran,atExit,?_⟩
    · rw [source_append,src]; rfl
    · intro ys ks seen
      refine Trace.next (xs := [.read _]) (ks := []) (L1.coverage .read) ?_
      first | exact .left (extend _ _ seen) | exact .right (extend _ _ seen)
  | early _ ih =>
    rw [emit] at pass
    obtain ⟨mid,names,g,ops,exit,final,src,ran,atExit,extend⟩ := ih ctx pass
    exact ⟨mid,names,g,ops,exit,final,src,ran,atExit,extend⟩
  | resume _ _ ih jh =>
    rw [emit] at pass
    obtain ⟨_,_,_,front,_,inner,src,ran,atExit,extend⟩ := ih ctx pass
    rw [exitAt] at atExit
    obtain ⟨clean,done,more⟩ := Option.bind_eq_some_iff.mp atExit
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have back := Target.cat ran (restored ctx inner done).2
    obtain ⟨mid,names,g,ops,exit,final,src',ran',atExit',extend'⟩ := jh ctx tail
    refine ⟨mid,names,g,_,exit,final,?_,Target.cat back ran',atExit',?_⟩
    · rw [source_append,source_append,src,source_restore done,List.append_nil,src']
    · intro ys ks seen
      simp only [List.append_assoc]
      exact extend _ _ (Trace.next (ks := []) (.resource .done) (extend' _ _ seen))

theorem must_return (pass : compile host hs p = some piece) (route : Route p xs none) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,impossible,_⟩ := selected start pass route
  contradiction

theorem execution {t : Tag} {v : Value} {ys : List Instr} {ks : List Key}
    (pass : compile host hs p = some piece) (route : Route p xs (some (t,v)))
    (use : Run (hs.get t).body ys ks) :
    ∃ ops names, source ops = xs ∧ Complete host piece (hs.get t) v names ops ys ks := by
  obtain ⟨_,_,_,ops,_,ctx,src,step,atExit,extend⟩ := selected start pass route
  exact ⟨ops,_,src,complete_from (checked pass) (dedup ctx) step atExit extend use⟩

end SHITalgebra.L1.Resume
