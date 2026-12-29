import SHITalgebra.Derived.L1.L1StaticWindowSchedule

/-! 逐出口比较具体输入与静态样本。出口允许停在循环头，或穿过多层作用域。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context)
open E.Capability (Key)
open Loop (EdgesAt KontAt)

variable {host : List Key} {ds : List Decl} {fs : List Family}
  {a b x y : Piece} {f g : E.State} {w i : World} {ops : List Instr}
  {st : Creation.State} {ns : List Name} {l : RecGrow.Layout}

def Pair (host : List Key) (ds : List Decl) (fs : List Family) (f : E.State) (x y : Piece) :=
  Clear host ds fs x → Clear host ds fs y →
  ∀ {z}, E.Member f x.code.resources z → E.Member f y.code.resources z →
    Related host (.families ds fs) f x y

private theorem suffix_mem {z : E.State} (first : E.Member f a.code.resources g)
    (all : E.Member f (a.seq x).code.resources z) : E.Member g x.code.resources z := by
  obtain ⟨_,⟨_,hit⟩,last⟩ := E.seq_iff.mp all
  obtain ⟨_,eq⟩ := first
  cases hit.symm.trans eq
  exact last

theorem Pair.before (one : E.Member f a.code.resources g) (two : E.Member f b.code.resources g)
    (pre : Related host (.families ds fs) g x y →
      Related host (.families ds fs) f (a.seq x) (b.seq y))
    (tail : Pair host ds fs g x y) : Pair host ds fs f (a.seq x) (b.seq y) := by
  intro l r z h j
  exact pre (tail (Bool.and_eq_true_iff.mp l).2 (Bool.and_eq_true_iff.mp r).2
    (suffix_mem one h) (suffix_mem two j))

theorem Pair.block (lic : Licensed host (.families ds fs)) (step : f.advance ops = some g)
    (tail : Pair host ds fs g x y) :
    Pair host ds fs f ((Piece.block ops).seq x) ((Piece.block ops).seq y) :=
  Pair.before (block_iff.mpr step) (block_iff.mpr step) (fun h => fixed_block lic step h) tail

theorem Pair.view (q : UnifiedViews.Plan) (tail : Pair host ds fs f x y) :
    Pair host ds fs f (q.piece.seq x) (q.piece.seq y) :=
  Pair.before (block_iff.mpr (Frame.advance_iff.mpr rfl))
    (block_iff.mpr (Frame.advance_iff.mpr rfl)) (fun h => Physical.view q h) tail

theorem Pair.request {key : Key} (allowed : host.contains key) (tail : Pair host ds fs f x y) :
    Pair host ds fs f ((Piece.stmt (.invoke key)).seq x) ((Piece.stmt (.invoke key)).seq y) := by
  let req := Piece.stmt (.invoke key)
  have good : Good host f f req :=
    ⟨block_iff.mpr (Frame.advance_iff.mpr rfl),by simpa [req,Piece.stmt,L1.lower,E.Capability.Code.needs]
      using allowed,rfl⟩
  have ran {u : World} {p : Policy} : Tracks p [u] req [u] req :=
    ⟨.atom (.request key),rfl,single (a := .request key) (k := none) rfl⟩
  refine Pair.before good.member good.member ?_ tail
  intro h w i fit aux
  rw [prepend ran good ran,prepend ran good ran]
  exact h fit aux

theorem Pair.branch (left : Pair host ds fs f a b) (right : Pair host ds fs f x y) :
    Pair host ds fs f (a.branch x) (b.branch y) := by
  intro l r z h j w i fit aux
  obtain ⟨la,lx⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨rb,ry⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨ma,mx⟩ := E.branch_iff.mp h
  obtain ⟨mb,my⟩ := E.branch_iff.mp j
  rw [pass_branch,pass_branch,left la rb ma mb fit aux,right lx ry mx my fit aux]

private theorem returned {x : Piece} {test : Name} {back : Option Piece} {z : E.State}
    (ok : Clear host ds fs ((Loop.cycle test back).seq x))
    (all : E.Member f ((Loop.cycle test back).seq x).code.resources z)
    (fit : Fits host f.env w) (aux : Fits host f.env i) :
    E.Member f x.code.resources z ∧
    (Pass host (.families ds fs) f [w] [i] ((Loop.cycle test back).seq x) ↔
      Pass host (.families ds fs) f [w] [i] x) := by
  cases back with
  | none => exact ⟨suffix_mem (block_iff.mpr (Frame.advance_iff.mpr rfl)) all,nil_pass⟩
  | some p =>
    obtain ⟨_,l,r⟩ := E.seq_iff.mp all
    obtain ⟨rfl,h⟩ := E.loop_iff.mp l
    exact ⟨r,cycle_pass (a := p.seq (Loop.test test)) h (Bool.and_eq_true_iff.mp ok).1 fit aux⟩

theorem Pair.cycle (test : Name) (l r : Option Piece) (tail : Pair host ds fs f x y) :
    Pair host ds fs f ((Loop.cycle test l).seq x) ((Loop.cycle test r).seq y) := by
  intro one two z h j w i fit aux
  obtain ⟨m,left⟩ := returned one h fit aux
  obtain ⟨n,right⟩ := returned two j fit aux
  exact left.trans ((tail (Bool.and_eq_true_iff.mp one).2
    (Bool.and_eq_true_iff.mp two).2 m n fit aux).trans right.symm)

theorem Pair.session {use : RecUse.Body} (ctx : Context st ns f)
    (valid : UnifiedContainer.Valid l st ns use)
    (grant : allowed host (resolve fs l.box l.base)) (xs : List Nat)
    (known : Context (TakeLast.moved l st) (ns ++ [l.ret]) g) (rest : Pair host ds fs g x y) :
    Pair host ds fs f ((elements l (RecUse.code l xs use)).seq x)
      ((elements l (RecUse.code l [] use)).seq y) := by
  intro one two z h j
  apply container ctx valid grant xs
  intro g' after w i fit aux
  have sameFrame : g' = g := Frame.same_frame (after.env.trans known.env.symm) (by simp)
  subst g'
  have adv (vs : List Nat) : f.advance (RecUse.code l vs use) = some g := by
    obtain ⟨u,out,step⟩ := UnifiedContainer.session ctx valid vs
    have eq : u = g := Frame.same_frame (out.env.trans after.env.symm) (by simp)
    exact eq ▸ step
  exact rest (Bool.and_eq_true_iff.mp one).2 (Bool.and_eq_true_iff.mp two).2
    (suffix_mem (block_iff.mpr (adv xs)) h) (suffix_mem (block_iff.mpr (adv [])) j) fit aux

theorem Pair.take {s root : Slot} {u v : TakeLast.Input} (ctx : Context st ns f)
    (valid : TakeLast.ReadyIn l s st ns) (src : st.env l.box = some root)
    (grant : allowed host (resolve fs l.box l.base)) (eq : u.tag = v.tag)
    (known : Context (TakeLast.summary (UnifiedContainer.take l s) st root u.tag)
      (TakeLast.exitNames l ns) g) (rest : Pair host ds fs g x y) :
    Pair host ds fs f ((elements l (TakeLast.code (UnifiedContainer.take l s) u)).seq x)
      ((elements l (TakeLast.code (UnifiedContainer.take l s) v)).seq y) := by
  intro one two z h j
  apply taken ctx valid src grant u v eq
  intro g' after w i fit aux
  have sameFrame : g' = g := Frame.same_frame (after.env.trans known.env.symm) (by simp)
  subst g'
  have adv (input : TakeLast.Input) (tag : input.tag = u.tag) :
      f.advance (TakeLast.code (UnifiedContainer.take l s) input) = some g := by
    obtain ⟨m,out,step⟩ := UnifiedContainer.taken ctx valid src input
    rw [tag] at out
    have same : m = g := Frame.same_frame (out.env.trans after.env.symm) (by simp)
    exact same ▸ step
  exact rest (Bool.and_eq_true_iff.mp one).2 (Bool.and_eq_true_iff.mp two).2
    (suffix_mem (block_iff.mpr (adv u rfl)) h) (suffix_mem (block_iff.mpr (adv v eq.symm)) j) fit aux

end SHITalgebra.L1.Metadata.Static.Physical
