import SHITalgebra.Derived.L1.L1StaticWindowPair

/-! 按控制流出口传递物理窗口检查。作用域恢复外表，调用按结果移交，循环区分回边和退出。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context Handler)
open E.Capability (Key)
open Loop (EdgesAt KontAt)
open Dispatch (Cases)

variable {host : List Key} {ds : List Decl} {fs : List Family} {α : Type}
  {f g : E.State} {st : Creation.State} {ns : List Name} {x y : Piece}
  {l r : EdgesAt α} {k q : KontAt α} {a : Access} {b : Body}

def flow (host : List Key) (fs : List Family) : Body → Bool
  | .leave _ => true
  | .step _ b | .view _ b | .direct _ b | .parallel _ b | .parReturn _ b
  | .lexical (.invoke _) b => flow host fs b
  | .container l _ _ b => allowed host (resolve fs l.box l.base) && flow host fs b
  | .takeLast l _ _ u v => allowed host (resolve fs l.box l.base) &&
      (flow host fs u && flow host fs v)
  | .branch _ u v | .scope u v | .loop _ u v => flow host fs u && flow host fs v
  | .call _ c u v => flow host fs c && flow host fs u && flow host fs v
  | _ => false

theorem flow_same (b : Body) : flow host fs b = flow host fs b.eraseInputs := by
  induction b <;> simp_all [Body.eraseInputs,flow]
  rename_i stmt _ _
  cases stmt <;> simp_all [flow]

private def Edges (host : List Key) (ds : List Decl) (fs : List Family) (f : E.State)
    (l r : EdgesAt α) := ∀ i, Option.Rel (Pair host ds fs f) (l i) (r i)

private def NextOK (host : List Key) (ds : List Decl) (fs : List Family) (k q : KontAt α) :=
  ∀ {st ns f d l r}, Context st ns f → k d st ns = some l → q d st ns = some r →
    Edges host ds fs f l r

private theorem prefixEdges {u v : Piece} (h : Edges host ds fs g l r)
    (pre : ∀ {x y}, Pair host ds fs g x y → Pair host ds fs f (u.seq x) (v.seq y)) :
    Edges host ds fs f (before u l) (before v r) := by
  intro i
  unfold before
  have rel := h i
  generalize l i = x, r i = y at *
  cases rel with
  | none => exact .none
  | some p => exact .some (pre p)

private theorem blockEdges {ops : List Instr} (lic : Licensed host (.families ds fs))
    (step : f.advance ops = some g) (h : Edges host ds fs g l r) :
    Edges host ds fs f (Loop.prepend ops l) (Loop.prepend ops r) :=
  prefixEdges (u := .block ops) (v := .block ops) h (Pair.block lic step)

private theorem chooseEdges {u v t z : Option Piece}
    (l : Option.Rel (Pair host ds fs f) u v) (r : Option.Rel (Pair host ds fs f) t z) :
    Option.Rel (Pair host ds fs f) (Loop.choose u t) (Loop.choose v z) := by
  cases l <;> cases r
  · rename_i left _ _ right
    exact .some (Pair.branch left right)
  · exact .some (by assumption)
  · exact .some (by assumption)
  · exact .none

private theorem pathsFlow (ctx : Context st ns f) (lic : Licensed host (.families ds fs))
    (good : NextOK host ds fs k q) (ok : flow host fs b)
    (one : emit host a st ns k b = some l)
    (two : emit host a st ns q b.eraseInputs = some r) : Edges host ds fs f l r := by
  induction b generalizing α a st ns f with
  | leave d => exact good ctx one two
  | step es b ih =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨_,scan,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,scan',two⟩ := Option.bind_eq_some_iff.mp two
    cases scan.symm.trans scan'
    obtain ⟨_,left,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right,eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨_,after,step⟩ := Unwind.enter ctx scan
    exact blockEdges lic step (ih after good ok left right)
  | direct site b ih =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨⟨_,_⟩,call,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨⟨_,_⟩,call',two⟩ := Option.bind_eq_some_iff.mp two
    cases call.symm.trans call'
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨_,left,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right,eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨_,after,step⟩ := Direct.advance ctx call
    exact blockEdges lic step (ih after good ok left right)
  | branch name yes no ih jh =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    rw [ite_eq_left gate] at two
    obtain ⟨_,left,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,left',two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right',eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact blockEdges lic (Unwind.read_step ctx (Bool.and_eq_true_iff.mp gate).1)
      (fun i => chooseEdges (ih ctx good u left left' i) (jh ctx good v right right' i))
  | view site b ih =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    obtain ⟨plan,hit,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,hit',two⟩ := Option.bind_eq_some_iff.mp two
    cases hit.symm.trans hit'
    obtain ⟨_,left,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right,eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    exact prefixEdges (ih ctx good ok left right) (Pair.view plan)
  | container layout vs use b ih =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    rw [ite_eq_left gate] at two
    obtain ⟨_,left,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right,eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,after,_⟩ := UnifiedContainer.session ctx gate.2 vs
    exact prefixEdges (ih after good v left right) (Pair.session ctx gate.2 u vs after)
  | takeLast layout slot input yes no ih jh =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    rw [ite_eq_left gate] at two
    obtain ⟨_,src,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,src',two⟩ := Option.bind_eq_some_iff.mp two
    cases src.symm.trans src'
    obtain ⟨_,left,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,left',two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right',eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨grant,arms⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp arms
    obtain ⟨_,after,_⟩ := UnifiedContainer.taken ctx gate.2 src (UnifiedContainer.success input)
    obtain ⟨_,empty,_⟩ := UnifiedContainer.taken ctx gate.2 src .empty
    have yesCtx := after
    rw [UnifiedContainer.success_tag] at yesCtx
    intro i
    exact chooseEdges
      (prefixEdges (ih yesCtx good u left left') (Pair.take ctx gate.2 src grant
        (v := UnifiedContainer.success .empty) (UnifiedContainer.success_tag input) after) i)
      (prefixEdges (jh empty good v right right') (Pair.take ctx gate.2 src grant
        (u := .empty) (v := .empty) rfl empty) i)
  | parallel site b ih =>
    rw [Body.eraseInputs] at two
    obtain ⟨_,_,left,rfl,first⟩ := parallel_exit ctx one
    obtain ⟨_,_,right,rfl,second⟩ := parallel_exit ctx two
    have h := (first _ site.order).1
    have j := (second _ site.arms.serial.order).1
    apply prefixEdges (u := .block _) (v := .block _) (ih ctx good ok left right)
    intro x y tail
    refine Pair.before (block_iff.mpr h) (block_iff.mpr j) ?_ tail
    intro rest w i fit aux
    rw [reads_pass h fit aux,reads_pass j fit aux]
    exact rest fit aux
  | parReturn site b ih =>
    rw [Body.eraseInputs] at two
    obtain ⟨_,g,ops,_,prep,after,left,rfl,all⟩ := par_return_exit ctx one
    obtain ⟨_,_,_,_,prep',_,right,rfl,_⟩ := par_return_exit ctx two
    cases prep.symm.trans prep'
    obtain ⟨_,call,_,_,scan,valid,_⟩ := UnifiedJoin.prepared prep
    obtain ⟨_,mid,head⟩ := Unwind.enter ctx scan
    change f.advance site.spec.pair.head = some _ at head
    have h := UnifiedParallel.advance mid valid site.order
    have j := UnifiedParallel.advance mid valid site.spec.serial.order
    have last : _ := Frame.advance_iff.mp (all _ site.order).1
    rw [UnifiedJoin.code,eval_append,Frame.advance_iff.mp head] at last
    simp only [Option.bind_some] at last
    rw [eval_append,Frame.advance_iff.mp h] at last
    apply prefixEdges (u := .block _) (v := .block _) (ih after good ok left right)
    intro x y tail
    exact Pair.before (block_iff.mpr (all _ site.order).1)
      (block_iff.mpr (all _ site.spec.serial.order).1)
      (fun rest => scheduled lic (front := site.spec.pair.head) head h j
        (back := ops) (Frame.advance_iff.mpr last) rest) tail
  | scope inner next ih jh =>
    rw [Body.eraseInputs,emit] at two
    rw [emit] at one
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    refine ih ctx ?_ u one two
    intro mid names frame dest left right inside path path'
    cases dest with
    | ret => exact good inside path path'
    | jump jump =>
      cases jump with
      | continueLoop | breakLoop => exact good inside path path'
      | fallthrough =>
        obtain ⟨_,done,more⟩ := Option.bind_eq_some_iff.mp path
        obtain ⟨_,done',more'⟩ := Option.bind_eq_some_iff.mp path'
        cases done.symm.trans done'
        obtain ⟨_,a,eq⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨_,b,eq'⟩ := Option.bind_eq_some_iff.mp more'
        cases eq; cases eq'
        exact blockEdges lic (Resume.restored ctx inside done).2 (jh ctx good v a b)
  | call sig callee yes no ih jh kh =>
    rw [Body.eraseInputs] at two
    simp only [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    split at two
    case isFalse => contradiction
    obtain ⟨arms,v⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨c,u⟩ := Bool.and_eq_true_iff.mp arms
    refine ih ctx ?_ c one two
    intro mid names frame dest left right inside path path'
    cases dest with
    | jump => contradiction
    | ret t val =>
      obtain ⟨⟨_,_⟩,hand,more⟩ := Option.bind_eq_some_iff.mp path
      obtain ⟨⟨_,_⟩,hand',more'⟩ := Option.bind_eq_some_iff.mp path'
      have hh : Callee.handoff st ns (sig.site callee yes no) t val mid names =
          Callee.handoff st ns (sig.site callee.eraseInputs yes.eraseInputs no.eraseInputs)
            t val mid names := by cases t <;> rfl
      rw [← hh] at hand'
      cases hand.symm.trans hand'
      obtain ⟨_,l,eq⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,r,eq'⟩ := Option.bind_eq_some_iff.mp more'
      cases eq; cases eq'
      obtain ⟨_,after,step⟩ := Callee.advance inside hand
      cases t with
      | ok => exact blockEdges lic step (jh after good u l r)
      | err => exact blockEdges lic step (kh after good v l r)
  | loop test body next ih jh =>
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    rw [ite_eq_left gate] at two
    obtain ⟨t,left,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨t',right,two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨back,hit,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨back',hit',eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    have tail := jh ctx good v left right
    have inner : NextOK host ds fs (Loop.onLoop st ns k t) (Loop.onLoop st ns q t') := by
      intro mid names frame d x y inside path path'
      cases d with
      | ret =>
        obtain ⟨_,l,eq⟩ := Option.bind_eq_some_iff.mp path
        obtain ⟨_,r,eq'⟩ := Option.bind_eq_some_iff.mp path'
        cases eq; cases eq'
        intro i
        cases i with
        | none => exact .none
        | some i => exact good inside l r i
      | jump jump =>
        obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp path
        obtain ⟨_,done',eq'⟩ := Option.bind_eq_some_iff.mp path'
        cases done.symm.trans done'
        cases eq; cases eq'
        cases jump with
        | breakLoop =>
          intro i
          cases i with
          | none => exact .none
          | some i => exact blockEdges lic (Resume.restored ctx inside done).2 tail i
        | fallthrough | continueLoop =>
          intro i
          cases i with
          | none => exact .some (by intro _ _ _ _ _ _ _ _ _; exact Iff.rfl)
          | some => exact .none
    have paired := ih ctx inner u hit hit'
    intro i
    have arm := chooseEdges (tail i) (paired (some i))
    unfold Loop.nested
    generalize Loop.choose (t i) (back (some i)) = a1,
      Loop.choose (t' i) (back' (some i)) = a2 at arm ⊢
    cases arm with
    | none => exact .none
    | some h => exact .some (Pair.block lic (Unwind.read_step ctx (Bool.and_eq_true_iff.mp gate).1)
        (Pair.cycle test (back none) (back' none) h))
  | lexical stmt b ih =>
    cases stmt <;> try contradiction
    rw [Body.eraseInputs] at two
    rw [emit] at one two
    split at one
    case isFalse => contradiction
    rename_i gate
    rw [ite_eq_left gate] at two
    obtain ⟨_,left,eq⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,right,eq'⟩ := Option.bind_eq_some_iff.mp two
    cases eq; cases eq'
    exact prefixEdges (ih ctx good ok left right) (Pair.request (Bool.and_eq_true_iff.mp gate).1)
  | _ => contradiction

def acceptsFlow (host : List Key) (ds : List Decl) (fs : List Family) (b : Body) (x : Piece) :=
  (ds.all fun d => d.info.release.all (host.contains ·)) && flow host fs b && Clear host ds fs x

def readyFor (host : List Key) (ds : List Decl) (fs : List Family) (b : Body) (x : Piece) :=
  ready host ds fs b || acceptsFlow host ds fs b x

theorem readyFor_same (b : Body) (rel : Corresponds x y) :
    readyFor host ds fs b x = readyFor host ds fs b.eraseInputs y := by
  unfold readyFor acceptsFlow
  rw [ready_same b,flow_same b,cycles_same rel]

theorem audit_flow {hs : Cases Handler}
    (ok : readyFor host ds fs b x) (rel : Corresponds x y)
    (one : Unified.lower host hs b = some x)
    (two : Unified.lower host hs b.eraseInputs = some y) :
    audit host (.families ds fs) x = audit host (.families ds fs) y := by
  rcases Bool.or_eq_true_iff.mp ok with simple | ext
  · exact audit_same simple one two
  obtain ⟨premises,clear⟩ := Bool.and_eq_true_iff.mp ext
  obtain ⟨all,path⟩ := Bool.and_eq_true_iff.mp premises
  have lic : Licensed host (.families ds fs) := by
    intro n s d hit
    simp only [Policy.lookup] at hit
    split at hit
    · rename_i eq
      cases hit
      exact List.all_eq_true.mp all _ (List.mem_filter.mp
        (by rw [eq]; exact List.mem_cons_self)).1
    · contradiction
  have finish : NextOK host ds fs (Control.finish host hs) (Control.finish host hs) := by
    intro st ns f d l r _ h j i
    cases h.symm.trans j
    cases l i with
    | none => exact .none
    | some v => exact .some (by intro _ _ _ _ _ _ _ _ _; exact Iff.rfl)
  obtain ⟨_,left,l⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨_,right,r⟩ := Option.bind_eq_some_iff.mp two
  have pair := pathsFlow Unwind.start lic finish path left right ()
  rw [l,r] at pair
  cases pair with
  | some h =>
    have checked {b : Body} {p : Piece} (hit : Unified.lower host hs b = some p) :
        E.Member Frame.start p.code.resources Frame.start :=
      ⟨_,E.Program.check_iff.mp (E.Capability.checked.mp (Unified.checked hit)).1⟩
    apply Bool.eq_iff_iff.mpr
    rw [audited,audited]
    exact h clear ((cycles_same rel) ▸ clear) (checked one) (checked two) (start host) (start host)

end SHITalgebra.L1.Metadata.Static.Physical
