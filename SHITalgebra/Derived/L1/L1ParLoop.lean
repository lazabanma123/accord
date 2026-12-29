import SHITalgebra.Derived.L1.L1ParFlow

/-! 并行臂中的 while。有限摘要收集回边访问，实际路径保留顺序、次数与条件读。
    汇合前只读写已有整槽。所有调度共用一份 E 资源投影。 -/
namespace SHITalgebra.L1.ParLoop
open Owner
open Aggregate (Value leaves)
open ParFlow (Path Tree ArmF ProgramF)
open E.Capability (Key Trace)
open E.Dep
open E.Dep.Flow.Parallel (emit allow allow_iff unchanged cmds)
open Unwind (Piece Handler Context)
open Storage.SplitCommute (Tagged event)
open Storage.Interleave (Shuffle)

inductive Stmt where
  | block (s : ParFlow.Stmt)
  | branch (test : Name) (yes no : Stmt)
  | seq (first rest : Stmt)
  | loop (test : Name) (body : Stmt)

abbrev Arm := ArmF Stmt
abbrev Program := ProgramF Stmt

-- 条件为假时也有一次读。返回时不再判断条件，也不运行本臂的后段。
inductive Runs : Stmt → Path → Prop where
  | block : ParFlow.Runs s p → Runs (.block s) p
  | left : Runs l p → Runs (.branch x l r) (p.pre [⟨x,.read⟩])
  | right : Runs r p → Runs (.branch x l r) (p.pre [⟨x,.read⟩])
  | early : Runs l ⟨es,some v⟩ → Runs (.seq l r) ⟨es,some v⟩
  | next : Runs l ⟨es,none⟩ → Runs r p → Runs (.seq l r) (p.pre es)
  | stop : Runs (.loop x b) ⟨[⟨x,.read⟩],none⟩
  | leave : Runs b ⟨es,some v⟩ → Runs (.loop x b) ⟨⟨x,.read⟩ :: es,some v⟩
  | again : Runs b ⟨es,none⟩ → Runs (.loop x b) p →
      Runs (.loop x b) (p.pre (⟨x,.read⟩ :: es))

-- 只汇集能继续下一轮的访问。返回路径各自保留自己的结果名和权限要求。
def back : Tree Path → List Split.Event
  | .leaf ⟨es,none⟩ => es
  | .leaf ⟨_,some _⟩ => []
  | .fork l r => back l ++ back r

def cycles (x : Name) (body : Tree Path) : Tree Path :=
  let es := ⟨x,.read⟩ :: back body
  (.fork (.leaf ⟨[],none⟩) body : Tree Path).bind fun q => .leaf (q.pre es)

def Stmt.summary : Stmt → Tree Path
  | .block s => s.paths
  | .branch x l r =>
    (Tree.fork l.summary r.summary).bind fun p => .leaf (p.pre [⟨x,.read⟩])
  | .seq l r => l.summary.bind fun p =>
    match p.result with
    | some _ => .leaf p
    | none => r.summary.bind fun q => .leaf (q.pre p.events)
  | .loop x s => cycles x s.summary

private theorem back_has {t : Tree Path} {p : Path}
    (hit : t.has p) (fall : p.result = none) : p.events ⊆ back t := by
  induction t with
  | leaf a =>
    change p = a at hit
    subst a
    cases p with | mk es v => cases fall; exact List.Subset.refl _
  | fork l r ih jh =>
    cases hit with
    | inl h => exact fun _ m => List.mem_append_left _ (ih h m)
    | inr h => exact fun _ m => List.mem_append_right _ (jh h m)

private theorem cycles_has {x : Name} {t : Tree Path} {p : Path}
    (hit : (cycles x t).has p) : (⟨x,.read⟩ :: back t) ⊆ p.events := by
  obtain ⟨_,_,rfl⟩ := (Tree.has_bind ..).mp hit
  exact fun _ m => List.mem_append_left _ m

theorem summarized {s : Stmt} {p : Path} (run : Runs s p) :
    ∃ q, s.summary.has q ∧ q.result = p.result ∧ p.events ⊆ q.events := by
  induction run with
  | block h => exact ⟨_,ParFlow.paths_iff.mpr h,rfl,List.Subset.refl _⟩
  | left _ ih | right _ ih =>
    obtain ⟨q,h,eq,sub⟩ := ih
    refine ⟨_,(Tree.has_bind ..).mpr ⟨q,?_,rfl⟩,eq,List.cons_subset_cons _ sub⟩
    first | exact Or.inl h | exact Or.inr h
  | early _ ih =>
    obtain ⟨⟨es,v⟩,h,eq,sub⟩ := ih
    dsimp at eq
    subst v
    exact ⟨_,(Tree.has_bind ..).mpr ⟨_,h,rfl⟩,rfl,sub⟩
  | next _ _ ih jh =>
    obtain ⟨⟨es,v⟩,h,eq,sub⟩ := ih
    obtain ⟨q,k,same,sub'⟩ := jh
    dsimp at eq
    subst v
    exact ⟨_,(Tree.has_bind ..).mpr ⟨_,h,(Tree.has_bind ..).mpr ⟨_,k,rfl⟩⟩,
      same,List.append_subset.mpr ⟨fun _ m => List.mem_append_left _ (sub m),
        fun _ m => List.mem_append_right _ (sub' m)⟩⟩
  | stop =>
    refine ⟨_,(Tree.has_bind ..).mpr ⟨⟨[],none⟩,Or.inl rfl,rfl⟩,rfl,?_⟩
    simp [ParFlow.Path.pre]
  | leave _ ih =>
    obtain ⟨q,h,eq,sub⟩ := ih
    refine ⟨_,(Tree.has_bind ..).mpr ⟨q,Or.inr h,rfl⟩,eq,?_⟩
    exact List.cons_subset_cons _ (fun _ m => List.mem_append_right _ (sub m))
  | again _ _ ih jh =>
    obtain ⟨q,h,eq,sub⟩ := ih
    obtain ⟨z,k,same,sub'⟩ := jh
    exact ⟨z,k,same,List.append_subset.mpr ⟨
      (List.cons_subset_cons _ (sub.trans (back_has h eq))).trans (cycles_has k),sub'⟩⟩

-- E 的循环体每次选择一个已获准的访问。它是权限上界，实际次序由 Runs 和 Shuffle 约束。
def choices : List Instr → Piece
  | [] => .block []
  | i :: is => (Piece.block [i]).branch (choices is)

def accesses (b : UnifiedParallel.Arms) :=
  (b.parent ++ b.child).map fun e => (emit e).instr

variable {f g : E.State} {st : Creation.State} {ns : List Name} {host : List Key}
  {hs : Dispatch.Cases Handler} {b : UnifiedParallel.Arms} {xs ys : List Instr}
  {p : Program} {l r : Path} {piece : Piece} {t : List Tagged}

private theorem stable (ctx : Context st ns f)
    (valid : UnifiedParallel.valid st.env (fun _ => true) (fun _ => true) b = true)
    (i : Instr) (mem : i ∈ accesses b) : f.advance [i] = some f := by
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
  have atName := (allow_iff.mp (UnifiedParallel.checked ctx valid)).1 e m
  have one : allow (Unwind.cursor st f) [e] [] = true :=
    allow_iff.mpr ⟨by simpa using atName,by simp [Storage.Interleave.Cross]⟩
  have ok := ctx.cursor_ok
  have keep := unchanged ok one (t := [.inl e]) ⟨rfl,rfl⟩
  exact (Renew.advanced (xs := cmds [.inl e]) ok keep).1

private theorem repeat_ok (same : ∀ i ∈ xs, f.advance [i] = some f) :
    Loop.Valid host f f (choices xs).repeatBody := by
  have ok : Loop.Valid host f f (choices xs) := by
    induction xs with
    | nil => exact Unwind.block_checked (Frame.advance_iff.mpr rfl)
    | cons i rest ih =>
      exact (Unwind.block_checked (same i List.mem_cons_self)).branch
        (ih fun j m => same j (List.mem_cons_of_mem _ m))
  exact ⟨by simp [Piece.repeatBody,E.Capability.Code.resources,E.build,ok.resource,E.same],ok.grants⟩

private theorem choose_one {i : Instr} (mem : i ∈ xs) :
    Trace (choices xs).code (choices xs).plan [i] [] true := by
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact .left (.resource .done)
    · exact .right (ih h)

private theorem repeat_trace (sub : ys ⊆ xs) :
    Trace (choices xs).repeatBody.code (choices xs).repeatBody.plan ys [] true := by
  induction ys with
  | nil => exact .stop
  | cons i rest ih =>
    exact Trace.again (choose_one (sub List.mem_cons_self))
      (ih fun _ h => sub (List.mem_cons_of_mem _ h))

theorem interleaved (left : l.events ⊆ b.parent) (right : r.events ⊆ b.child)
    (order : Shuffle l.events r.events t) : UnifiedParallel.ops t ⊆ accesses b := by
  intro i h
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
  refine List.mem_map.mpr ⟨event e,?_,rfl⟩
  rcases List.mem_append.mp (Storage.Interleave.member order m) with a|a
  · exact List.mem_append_left _ (left a)
  · exact List.mem_append_right _ (right a)

open Unified (unrestricted)
open Creation (scan)

def paths (p : Program) : Tree (Path × Path) :=
  p.left.body.summary.bind fun a => p.right.body.summary.bind fun b => .leaf (a,b)

def front (p : Program) := p.setup.map Creation.Event.instr

def assemble (p : Program) (s : UnifiedJoin.Spec) (tail : List Instr) (rest : Piece) :=
  (Piece.block (front p ++ s.pair.head)).seq
    ((choices (accesses s.work)).repeatBody.seq ((Piece.block tail).seq rest))

def compile (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (s : UnifiedJoin.Spec) : Option Piece := do
  let base ← scan {} p.setup
  let (out,tail) ← UnifiedJoin.prepare base unrestricted.permit unrestricted.owned s
  let ns := bindings (front p) ++ leaves s.pair.into
  let edges ← Unified.emit host unrestricted out ns (Control.finish host hs) p.rest
  return assemble p s tail (← edges ())

def one (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (pair : Path × Path) : Option Piece := do
  let x ← pair.1.result
  let y ← pair.2.result
  compile host hs p (p.spec pair.1 pair.2 x y)

def lower (host : List Key) (hs : Dispatch.Cases Handler) (p : Program) :=
  (paths p).compile (one host hs p)

variable {s : UnifiedJoin.Spec}

private theorem parts (pass : compile host hs p s = some piece) :
    ∃ f g out tail edges rest,
      Context out (bindings (front p) ++ leaves s.pair.into) g ∧
      Storage.Interleave.Cross s.work.parent s.work.child ∧
      Frame.start.advance (front p ++ s.pair.head) = some f ∧
      (∀ i ∈ accesses s.work, f.advance [i] = some f) ∧
      f.advance tail = some g ∧
      (∀ u, Resume.source (UnifiedJoin.code s u tail) = UnifiedJoin.source s u) ∧
      Unified.emit host unrestricted out (bindings (front p) ++ leaves s.pair.into)
        (Control.finish host hs) p.rest = some edges ∧ edges () = some rest ∧
      piece = assemble p s tail rest := by
  obtain ⟨_,init,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨out,tail⟩,prep,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨edges,ran,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rest,hit,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨h,entry,start⟩ := Unwind.enter Unwind.start init
  obtain ⟨_,call,_,mid,scanned,valid,_⟩ := UnifiedJoin.prepared prep
  obtain ⟨f,inner,step⟩ := Unwind.enter entry scanned
  obtain ⟨g,after,done⟩ := Direct.advance entry call
  have first := Frame.advance_iff.mp step
  change evalWith Table.step h.env h.table s.pair.head = some (f.env,f.table) at first
  have last := Frame.advance_iff.mp done
  rw [eval_append,first] at last
  exact ⟨f,g,out,tail,edges,rest,after,
    (allow_iff.mp (UnifiedParallel.checked inner valid)).2,Target.cat start step,stable inner valid,
    Frame.advance_iff.mpr last,fun _ => UnifiedJoin.visible prep,ran,hit,rfl⟩

theorem checked (pass : lower host hs p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  have ok := Tree.verified (host := host) pass (by
    intro a q ran
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,_,_,_,_,ctx,_,start,same,last,_,go,hit,rfl⟩ := parts built
    exact (Unwind.block_checked start).seq ((repeat_ok same).seq
      ((Unwind.block_checked last).seq (Unified.emitted ctx Control.finish_ok go () _ hit))))
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

private theorem selected (pass : lower host hs p = some piece)
    (left : Runs p.left.body l) (right : Runs p.right.body r) :
    ∃ a b x y q, l.result = some x ∧ r.result = some y ∧
      l.events ⊆ a.events ∧ r.events ⊆ b.events ∧
      compile host hs p (p.spec a b x y) = some q ∧
      ∀ ops ks full, Trace q.code q.plan ops ks full →
        Trace piece.code piece.plan ops ks full := by
  obtain ⟨a,ha,la,sa⟩ := summarized left
  obtain ⟨b,hb,rb,sb⟩ := summarized right
  have hit : (paths p).has (a,b) :=
    (Tree.has_bind ..).mpr ⟨_,ha,(Tree.has_bind ..).mpr ⟨_,hb,rfl⟩⟩
  obtain ⟨q,built,lift⟩ := Tree.includes pass hit
  obtain ⟨x,hx,more⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨y,hy,done⟩ := Option.bind_eq_some_iff.mp more
  exact ⟨a,b,x,y,q,la.symm.trans hx,rb.symm.trans hy,sa,sb,done,lift⟩

-- 检查跨臂冲突时必须保留事件来自哪一臂。汇入 E 循环后无需再区分。
theorem independent (pass : lower host hs p = some piece)
    (left : Runs p.left.body l) (right : Runs p.right.body r) :
    Storage.Interleave.Cross l.events r.events := by
  obtain ⟨_,_,_,_,_,_,_,sa,sb,done,_⟩ := selected pass left right
  obtain ⟨_,_,_,_,_,_,_,cross,_⟩ := parts done
  exact fun i hi j hj => cross i (sa hi) j (sb hj)

private theorem fixed (same : ∀ i ∈ xs, f.advance [i] = some f) (sub : ys ⊆ xs) :
    f.advance ys = some f := by
  induction ys with
  | nil => exact Frame.advance_iff.mpr rfl
  | cons i rest ih =>
    exact Target.cat (same i (sub List.mem_cons_self)) (ih fun _ m => sub (List.mem_cons_of_mem _ m))

private theorem assembled {tail : List Instr} {rest : Piece} {ks : List Key}
    (sub : UnifiedParallel.ops t ⊆ accesses s.work) (seen : Trace rest.code rest.plan xs ks true) :
    let q := assemble p s tail rest
    Trace q.code q.plan ((front p ++ s.pair.head) ++ (UnifiedParallel.ops t ++ (tail ++ xs))) ks true :=
  Trace.next (.resource .done) (Trace.next (repeat_trace sub) (Trace.next (.resource .done) seen))

-- 同一个 piece 覆盖左右独立的任意有限轮数。实际回放保留每次条件读和写入。
theorem coverage {v : Value} {tag : Dispatch.Tag} {ks js : List Key}
    (pass : lower host hs p = some piece)
    (left : Runs p.left.body l) (right : Runs p.right.body r)
    (order : Shuffle l.events r.events t)
    (path : Unified.Route p.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    ∃ x y ops names, l.result = some x ∧ r.result = some y ∧
      Resume.source ops = front p ++ (UnifiedJoin.source (p.spec l r x y) t ++ xs) ∧
      Unwind.Complete host piece (hs.get tag) v names ops ys (ks ++ js) := by
  obtain ⟨a,b,x,y,q,lx,ry,sa,sb,done,lift⟩ := selected pass left right
  let spec := p.spec a b x y
  have sub : UnifiedParallel.ops t ⊆ accesses spec.work := interleaved sa sb order
  obtain ⟨f,g,out,tail,edges,rest,ctx,_,start,same,last,visible,go,hit,rfl⟩ := parts done
  obtain ⟨_,_,_,ops,_,final,src,step,atExit,extend⟩ := Unified.selected ctx go path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp atExit
  cases eq
  have ran := Target.cat start (Target.cat (fixed same sub) (Target.cat last step))
  refine ⟨x,y,_,_,lx,ry,?_,Unwind.complete_with (checked pass)
    (Resume.dedup final) ran closed ?_ use⟩
  · have vis := visible t
    unfold UnifiedJoin.code at vis
    simp only [Resume.source_append] at vis
    rw [List.append_assoc,Resume.source_append,Resume.source_append,Resume.source_append,
      Resume.source_append,src]
    have init : Resume.source (front p) = front p := Resume.source_events p.setup
    rw [init]
    have eq := congrArg (fun z => front p ++ (z ++ xs)) vis
    simp only [List.append_assoc] at eq
    exact eq
  · intro suffix keys seen
    obtain ⟨q,h,tr⟩ := extend () suffix keys ⟨exit,rfl,seen⟩
    rw [hit] at h
    cases h
    apply lift
    simpa only [List.append_assoc] using
      (assembled (p := p) (s := spec) (tail := tail) sub tr)

end SHITalgebra.L1.ParLoop
