import SHITalgebra.Derived.L1.L1ParScope

/-! 将作用域展开为包括自动清理的指令，再交错两臂。静态检查按一轮的
    访问集合划分权限，实际回放保留各自的次序、重复次数和读数。 -/
namespace SHITalgebra.L1.ParInterleave
open Owner
open ParScope (Block Program Runs)
open ParFlow (Tree)
open Aggregate (Value)
open Unwind (Piece Context Handler)
open E.Capability (Key Trace)

inductive Kind where
  | create (initial : Nat)
  | read
  | write (value : Nat)
  | free
  deriving DecidableEq, Repr

structure Atom where
  name : Name
  slot : Slot
  kind : Kind
  deriving DecidableEq, Repr

def Atom.instr (i : Atom) : Instr :=
  match i.kind with
  | .create n => .create i.name i.slot n
  | .read => .read i.name
  | .write n => .write i.name n
  | .free => .free i.name

abbrev Store := Env × Table

def Atom.ready (i : Atom) (u : Store) : Bool :=
  match i.kind with
  | .create _ => (u.1 i.name).isNone && !u.2.live i.slot
  | _ => u.1 i.name == some i.slot && u.2.live i.slot

def Atom.apply (i : Atom) (u : Store) : Store :=
  match i.kind with
  | .create _ =>
    (put u.1 i.name (some i.slot),{u.2 with live := put u.2.live i.slot true})
  | .free => (put u.1 i.name none,u.2.applyAt i.slot .free)
  | _ => u

def play (u : Store) : List Atom → Option Store
  | [] => some u
  | i :: is => if i.ready u then play (i.apply u) is else none

def resolve (env : Env) : Instr → Option Atom
  | .create x s n => some ⟨x,s,.create n⟩
  | .read x => (env x).map fun s => ⟨x,s,.read⟩
  | .write x n => (env x).map fun s => ⟨x,s,.write n⟩
  | .free x => (env x).map fun s => ⟨x,s,.free⟩
  | .move .. => none

def label (u : Store) : List Instr → Option (List Atom)
  | [] => some []
  | i :: is => do
    let a ← resolve u.1 i
    guard (a.ready u)
    return a :: (← label (a.apply u) is)

def separate (i j : Atom) : Prop :=
  (i.name ≠ j.name ∧ i.slot ≠ j.slot) ∨ (i.kind = .read ∧ j.kind = .read)

instance (i j : Atom) : Decidable (separate i j) := by unfold separate; infer_instance

def Cross (l r : List Atom) := ∀ i ∈ l, ∀ j ∈ r, separate i j
instance (l r : List Atom) : Decidable (Cross l r) := by unfold Cross; infer_instance

variable {u v w : Store} {i j : Atom} {l r t : List Atom} {xs : List Instr}

private theorem preserves (ok : separate i j) : i.ready (j.apply u) = i.ready u := by
  rcases ok with ⟨names,slots⟩|⟨_,read⟩
  · cases h : j.kind <;> simp [Atom.apply,Atom.ready,Table.applyAt,put,names,slots,h]
  · simp [Atom.apply,read]

private theorem commute (ok : separate i j) :
    i.apply (j.apply u) = j.apply (i.apply u) := by
  rcases ok with ⟨names,slots⟩|⟨a,b⟩
  · have put_swap {α : Type} (f : Nat → α) {x y : Nat} (a b : α) (ne : x ≠ y) :
        put (put f y b) x a = put (put f x a) y b := by
      funext z
      unfold put
      grind
    cases a : i.kind <;> cases b : j.kind <;>
      simp [Atom.apply,a,b,Table.applyAt,put_swap _ _ _ names,put_swap _ _ _ slots]
    funext z
    grind
  · simp [Atom.apply,a,b]

theorem play_append (u : Store) (l r : List Atom) :
    play u (l ++ r) = (play u l).bind (fun mid => play mid r) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,play]; split <;> simp [ih]

private theorem swap (ok : separate i j) :
    play u (i :: j :: t) = play u (j :: i :: t) := by
  have rev : separate j i := by unfold separate at *; grind
  simp only [play,preserves ok,preserves rev,commute ok]
  split <;> split <;> rfl

private theorem slide (ok : ∀ i ∈ l, separate i j) :
    play u (l ++ j :: r) = play u (j :: (l ++ r)) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    rw [List.cons_append,List.cons_append,← swap (ok _ List.mem_cons_self)]
    simp only [play]
    split
    · exact ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    · rfl

-- 每位选择一条指令，true 取左臂。缺失、多余或耗尽后继续取都拒绝。
def weave : List Bool → List Atom → List Atom → Option (List Atom)
  | [], [], [] => some []
  | true :: bs, a :: as, rs => (weave bs as rs).map (a :: ·)
  | false :: bs, ls, a :: as => (weave bs ls as).map (a :: ·)
  | _, _, _ => none

theorem serial (cross : Cross l r) {bs : List Bool} (done : weave bs l r = some t) :
    play u t = play u (l ++ r) := by
  induction bs generalizing u t l r with
  | nil => cases l <;> cases r <;> simp [weave] at done; subst t; rfl
  | cons bit bs ih =>
    cases bit with
    | false =>
      cases r with
      | nil => simp [weave] at done
      | cons j r =>
        rw [weave] at done
        obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp done
        rw [slide (fun i m => cross i m j List.mem_cons_self)]
        have ok : Cross l r := fun i m k h => cross i m k (List.mem_cons_of_mem _ h)
        simp only [play,ih ok more]
    | true =>
      cases l with
      | nil => simp [weave] at done
      | cons i l =>
        rw [weave] at done
        obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp done
        have ok : Cross l r := fun j m => cross j (List.mem_cons_of_mem _ m)
        simp only [List.cons_append,play,ih ok more]

theorem one (ready : i.ready u = true) :
    evalWith Table.step u.1 u.2 [i.instr] = some (i.apply u) := by
  cases i with
  | mk x s kind =>
    cases kind <;> simp [Atom.ready] at ready <;>
      simp [Atom.instr,Atom.apply,evalWith,Owner.lower,Owner.resolve,execute,Table.step,
        Table.lookup,Table.applyAt,ready.1,ready.2]

theorem valid (pass : play u t = some v) :
    evalWith Table.step u.1 u.2 (t.map Atom.instr) = some v := by
  induction t generalizing u with
  | nil => exact pass
  | cons a t ih =>
    rw [play] at pass
    split at pass
    case isFalse => contradiction
    rename_i ok
    rw [List.map_cons,← List.singleton_append,eval_append,one ok]
    exact ih pass

theorem labeled (pass : label u xs = some t) :
    t.map Atom.instr = xs ∧ ∃ v, play u t = some v := by
  induction xs generalizing u t with
  | nil => cases pass; exact ⟨rfl,_,rfl⟩
  | cons i xs ih =>
    obtain ⟨a,found,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have ready : a.ready u = true := by simpa [guard] using gate
    have hit : a.instr = i := by
      cases i <;> simp [resolve] at found <;> grind [Atom.instr]
    obtain ⟨same,_,ok⟩ := ih rest
    exact ⟨by rw [List.map_cons,hit,same],_,by rw [play,ite_eq_left ready]; exact ok⟩

open Creation (State scan)
open ParScope (front spec)

def entry (p : Program) :=
  scan {} p.setup >>= fun base => scan base (p.left.setup ++ p.right.setup)

def names (p : Program) :=
  bindings (front p) ++ bindings ((p.left.setup ++ p.right.setup).map Creation.Event.instr)

def store (st : State) : Store := (st.env,st.table)

-- 先使用现有的作用域清理生成器，再解析整段，不能遗漏隐式 free。
def visit (st : State) (ns : List Name) (b : Block) : Option (List Atom) := do
  let q ← ParScope.close st ns b
  let .block ops := q.plan | none
  label (store st) ops

def footprint (st : State) (ns : List Name) : Tree Block → Option (List Atom)
  | .leaf b => visit st ns b
  | .fork a b => do
    let first ← footprint st ns a
    return first ++ (← footprint st ns b)

def expand (st : State) (ns : List Name) : List Block → Option (List Atom)
  | [] => some []
  | b :: more => do
    let first ← visit st ns b
    return first ++ (← expand st ns more)

variable {p : Program} {st : State} {ns : List Name} {f : E.State}
  {x y : Value} {a b : List Block} {piece : Piece} {host : List Key}
  {hs : Dispatch.Cases Handler} {tree : Tree Block}

private theorem member (ok : footprint st ns tree = some l) {block : Block}
    (hit : tree.has block) : ∃ part, visit st ns block = some part ∧ part ⊆ l := by
  induction tree generalizing l with
  | leaf w =>
    change block = w at hit
    subst w
    exact ⟨_,ok,List.Subset.refl _⟩
  | fork a b ih jh =>
    rw [footprint] at ok
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases hit with
    | inl h =>
      obtain ⟨_,ran,sub⟩ := ih first h
      exact ⟨_,ran,fun _ m => List.mem_append_left _ (sub m)⟩
    | inr h =>
      obtain ⟨_,ran,sub⟩ := jh last h
      exact ⟨_,ran,fun _ m => List.mem_append_right _ (sub m)⟩

private theorem rounds (ctx : Context st ns f) (ok : footprint st ns tree = some l)
    (hit : ∀ w ∈ a, tree.has w) :
    ∃ part, expand st ns a = some part ∧ part ⊆ l ∧ play (store st) part = some (store st) ∧
      Resume.source (part.map Atom.instr) = a.flatMap ParScope.head := by
  induction a with
  | nil => exact ⟨[],rfl,by simp,rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨part,ran,sub⟩ := member ok (hit _ List.mem_cons_self)
    obtain ⟨tail,more,subset,same,src⟩ := ih (fun _ h => hit _ (List.mem_cons_of_mem _ h))
    have one := ran
    obtain ⟨q,closed,rest⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,cleanup,_,_,rfl,keep,vis⟩ := ParScope.closed ctx closed
    change label (store st) (ParScope.head w ++ cleanup) = some part at rest
    obtain ⟨eq,v,good⟩ := labeled rest
    have replay := valid good
    rw [eq] at replay
    have held := Frame.advance_iff.mp keep
    rw [ctx.env,ctx.table] at held
    have fixed : v = store st := Option.some.inj (replay.symm.trans held)
    subst v
    refine ⟨part ++ tail,by simp [expand,ran,more],List.append_subset.mpr ⟨sub,subset⟩,?_,?_⟩
    · rw [play_append,good]; exact same
    · rw [List.map_append,eq,Resume.source_append,vis,src,List.flatMap_cons]

-- 只检查有限路径上的指令。即使两臂局部槽号不同，同一个已解析名字也不能并存。
def check (host : List Key) (hs : Dispatch.Cases Handler) (p : Program) : Option State := do
  let _ ← ParScope.lower host hs p
  let start ← entry p
  let left ← footprint start (names p) p.left.body.blocks
  let right ← footprint start (names p) p.right.body.blocks
  guard (Cross left right)
  return start

theorem expanded (pass : check host hs p = some st)
    (left : Runs p.left.body a x) (right : Runs p.right.body b y) :
    ∃ l r, expand st (names p) a = some l ∧ expand st (names p) b = some r ∧
      Resume.source (l.map Atom.instr) = a.flatMap ParScope.head ∧
      Resume.source (r.map Atom.instr) = b.flatMap ParScope.head ∧
      Cross l r ∧ ∀ bits t, weave bits l r = some t → play (store st) t = some (store st) := by
  obtain ⟨_,built,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,start,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,lf,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,rf,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,done,_⟩ := ParScope.selected built left right
  obtain ⟨_,_,_,_,_,_,_,_,inner,_,_,_,_,_,_,_,_,_,init⟩ := ParScope.parts done
  rw [show entry p = _ from init] at start
  cases start
  obtain ⟨l,one,sub,first,src⟩ := rounds inner lf (ParScope.summarized left).2
  obtain ⟨r,two,sub',last,src'⟩ := rounds inner rf (ParScope.summarized right).2
  simp only [guard] at gate
  split at gate
  case isFalse => contradiction
  rename_i cross
  have sep : Cross l r := fun i m j n => cross i (sub m) j (sub' n)
  refine ⟨l,r,one,two,src,src',sep,fun bits t order => ?_⟩
  rw [serial sep order,play_append,first]
  exact last

-- 只更换已选返回路径中的循环部分。入口准备、结果移交和父任务后段沿用原计划。
def splice (q : Piece) (work : List Instr) : Option Piece :=
  match q with
  | ⟨.seq h (.seq _ k), .seq a (.seq _ b), .seq c (.seq _ d)⟩ =>
    some ((Piece.mk h a c).seq ((Piece.block work).seq ⟨k,b,d⟩))
  | _ => none

-- 通信可以改变循环内部的交接和清理，只须证明出口仍是同一个资源表。
abbrev Emit := Creation.State → List Atom → Option (List Instr)

def Balanced (emit : Emit) : Prop :=
  ∀ st t ops, (∀ x, st.table.refs x = none) →
    play (store st) t = some (store st) → emit st t = some ops →
    evalWith Table.step st.env st.table ops = some (store st)

def plain : Emit := fun _ t => some (t.map Atom.instr)

theorem plain_balanced : Balanced plain := by
  intro st t ops _ run hit
  cases hit
  exact valid run

def lowerWith (emit : Emit) (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (_left : Runs p.left.body a x) (_right : Runs p.right.body b y)
    (bits : List Bool) : Option Piece := do
  let start ← check host hs p
  let l ← expand start (names p) a
  let r ← expand start (names p) b
  let t ← weave bits l r
  let q ← ParScope.compile host hs p (spec p x y)
  splice q (← emit start t)

def lower (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (left : Runs p.left.body a x) (right : Runs p.right.body b y) (bits : List Bool) :=
  lowerWith plain host hs p left right bits

variable {bits : List Bool}

-- 通过静态检查后，所有合法调度都能生成计划。
theorem all_orders (pass : check host hs p = some st)
    (left : Runs p.left.body a x) (right : Runs p.right.body b y) :
    ∃ l r, expand st (names p) a = some l ∧ expand st (names p) b = some r ∧
      ∀ bs, (lower host hs p left right bs).isSome = (weave bs l r).isSome := by
  obtain ⟨l,r,one,two,_⟩ := expanded pass left right
  have built := (Option.bind_eq_some_iff.mp pass).choose_spec.1
  obtain ⟨_,done,_⟩ := ParScope.selected built left right
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := ParScope.parts done
  refine ⟨l,r,one,two,fun bs => ?_⟩
  cases h : weave bs l r <;> simp [lower,lowerWith,plain,pass,one,two,done,h,splice,ParScope.assemble,Piece.seq]

def assemble (p : Program) (s : UnifiedJoin.Spec) (work tail : List Instr)
    (rest : Piece) :=
  (Piece.block (front p ++ s.pair.head)).seq
    ((Piece.block work).seq ((Piece.block tail).seq rest))

variable {emit : Emit}

private theorem parts (balance : Balanced emit) {left : Runs p.left.body a x} {right : Runs p.right.body b y}
    (pass : lowerWith emit host hs p left right bits = some piece) :
    let s := spec p x y
    ∃ st l r t work f g out tail edges rest,
      expand st (names p) a = some l ∧ expand st (names p) b = some r ∧
      weave bits l r = some t ∧ emit st t = some work ∧
      Context out (bindings (front p) ++ Aggregate.leaves s.pair.into) g ∧
      Frame.start.advance (front p ++ s.pair.head) = some f ∧
      f.advance work = some f ∧ f.advance tail = some g ∧
      Resume.source tail = Bundle.moves (s.left.fields ++ s.right.fields) ∧
      Unified.emit host Unified.unrestricted out (bindings (front p) ++ Aggregate.leaves s.pair.into)
        (Control.finish host hs) p.rest = some edges ∧ edges () = some rest ∧
      piece = assemble p s work tail rest := by
  obtain ⟨st,cert,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨l,r,one,two,_,_,_,ok⟩ := expanded cert left right
  obtain ⟨_,lh,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,rh,more⟩ := Option.bind_eq_some_iff.mp more
  rw [one] at lh
  rw [two] at rh
  cases lh
  cases rh
  obtain ⟨t,order,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨q,done,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨work,emitted,eq⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨f,g,start,out,_,tail,edges,rest,inner,after,_,init,_,last,vis,go,hit,rfl,fork⟩ :=
    ParScope.parts done
  have entryOK : entry p = some st := by
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp cert
    obtain ⟨_,h,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp more
    cases e
    exact h
  rw [show entry p = _ from fork] at entryOK
  cases entryOK
  have noRefs : ∀ x, st.table.refs x = none := by
    intro x
    rw [← inner.table]
    exact f.covers x (by simp)
  have same := balance st t work noRefs (ok bits t order) emitted
  refine ⟨_,l,r,t,work,f,g,out,tail,edges,rest,one,two,order,emitted,after,init,?_,last,vis,go,hit,?_⟩
  · apply Frame.advance_iff.mpr
    rw [inner.env,inner.table]
    exact same
  · exact (Option.some.inj eq).symm

variable {left : Runs p.left.body a x} {right : Runs p.right.body b y}

theorem checked_with (balance : Balanced emit) (pass : lowerWith emit host hs p left right bits = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,after,init,same,last,_,go,hit,rfl⟩ := parts balance pass
  have ok := (Unwind.block_checked init).seq ((Unwind.block_checked same).seq
    ((Unwind.block_checked last).seq (Unified.emitted after Control.finish_ok go () _ hit)))
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

theorem checked (pass : lower host hs p left right bits = some piece) :
    E.Capability.check host piece.code = some piece.plan :=
  checked_with plain_balanced pass

theorem safe_prefix {full : Bool} {ks : List Key} {ys : List Instr}
    (pass : lower host hs p left right bits = some piece)
    (seen : Trace piece.code piece.plan xs ks full) (pre : ys <+: xs) :
    Owner.SafeRun ys :=
  (E.Capability.safe_prefix (checked pass) seen pre).2

-- 读取的顺序保留在实际轨迹中。静态交换律只用于所有权表，不交换实际堆的 acc。
theorem coverage_with (balance : Balanced emit) {v : Value} {tag : Dispatch.Tag} {ks js : List Key} {ys : List Instr}
    (pass : lowerWith emit host hs p left right bits = some piece)
    (path : Unified.Route p.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    let s := spec p x y
    ∃ st l r t work ops ns,
      expand st (names p) a = some l ∧ expand st (names p) b = some r ∧
      weave bits l r = some t ∧ emit st t = some work ∧
      Resume.source ops = (front p ++ s.pair.head) ++
        (Resume.source work ++ (Bundle.moves (s.left.fields ++ s.right.fields) ++ xs)) ∧
      Unwind.Complete host piece (hs.get tag) v ns ops ys (ks ++ js) := by
  obtain ⟨st,l,r,t,work,_,_,_,tail,_,_,one,two,order,emitted,after,init,same,last,vis,go,hit,rfl⟩ := parts balance pass
  obtain ⟨_,_,_,_,_,final,src,step,atExit,extend⟩ := Unified.selected after go path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp atExit
  cases eq
  have ran := Target.cat init (Target.cat same (Target.cat last step))
  refine ⟨st,l,r,t,work,_,_,one,two,order,emitted,?_,Unwind.complete_with (checked_with balance pass)
    (Resume.dedup final) ran closed ?_ use⟩
  · have start : Resume.source (front p) = front p := Resume.source_events p.setup
    have setup : Resume.source (spec p x y).pair.head = (spec p x y).pair.head :=
      Resume.source_events _
    simp only [Resume.source_append,start,setup,src,vis]
  · intro suffix keys trace
    obtain ⟨q,h,tr⟩ := extend () suffix keys ⟨exit,rfl,trace⟩
    rw [hit] at h
    cases h
    rw [List.append_assoc _ _ suffix,List.append_assoc _ _ suffix,List.append_assoc tail _ suffix]
    exact Trace.next (ks := []) (.resource .done)
      (Trace.next (ks := []) (.resource .done) (Trace.next (ks := []) (.resource .done) tr))

theorem coverage {v : Value} {tag : Dispatch.Tag} {ks js : List Key} {ys : List Instr}
    (pass : lower host hs p left right bits = some piece)
    (path : Unified.Route p.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    let s := spec p x y
    ∃ st l r t ops ns,
      expand st (names p) a = some l ∧ expand st (names p) b = some r ∧
      weave bits l r = some t ∧
      Resume.source ops = (front p ++ s.pair.head) ++
        (Resume.source (t.map Atom.instr) ++ (Bundle.moves (s.left.fields ++ s.right.fields) ++ xs)) ∧
      Unwind.Complete host piece (hs.get tag) v ns ops ys (ks ++ js) := by
  obtain ⟨st,l,r,t,work,ops,ns,one,two,order,hit,src,done⟩ :=
    coverage_with plain_balanced pass path use
  cases hit
  exact ⟨st,l,r,t,ops,ns,one,two,order,src,done⟩

end SHITalgebra.L1.ParInterleave
