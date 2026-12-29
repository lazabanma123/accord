import SHITalgebra.Derived.L1.L1StaticWindowCycle

/-! 把交错读写与两端的所有权交接分开。只有中间的读写可以换序。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context)
open E.Capability (Key)
open Storage.SplitCommute (Tagged)

variable {host : List Key} {p : Policy} {a b x y : Piece} {f g : E.State}
  {w i : World} {xs ys : List Instr}

theorem nil_pass : Pass host p f [w] [i] ((Piece.block []).seq x) ↔
    Pass host p f [w] [i] x := by
  have noop {u : World} {pol : Policy} : Tracks pol [u] (.block []) [u] (.block []) :=
    ⟨.atom .skip,rfl,single (a := .skip) (k := none) rfl⟩
  exact prepend noop ⟨block_iff.mpr (Frame.advance_iff.mpr rfl),by simp [Piece.block,E.Capability.Code.needs],rfl⟩ noop

private theorem cons_pass (op op' : Instr) (ops : List Instr) :
    Pass host p f [w] [i] ((Piece.block (op :: op' :: ops)).seq x) ↔
    Pass host p f [w] [i] ((Piece.block [op]).seq ((Piece.block (op' :: ops)).seq x)) := by
  have same {vs q} : Tracks p [w] (.block (op :: op' :: ops)) vs q ↔
      Tracks p [w] ((Piece.block [op]).seq (.block (op' :: ops))) vs q := by
    change (∃ t, some ((Tree.atom (.op op)).seq (block (op' :: ops))) = some t ∧ _) ↔ _
    simp only [Tracks,Piece.seq,Piece.block,parse,block]
    rfl
  rw [pass_seq,pass_seq]
  constructor
  · rintro ⟨_,_,_,_,_,run,mem,auth,again,h⟩
    obtain ⟨_,_,_,l,r,rfl⟩ := tracks_seq.mp (same.mp run)
    obtain ⟨_,_,_,u,v,rfl⟩ := tracks_seq.mp again
    obtain ⟨_,ma,mb⟩ := E.seq_iff.mp mem
    obtain ⟨ka,kb⟩ := List.append_subset.mp auth
    exact ⟨_,_,_,_,_,l,ma,ka,u,pass_seq.mpr ⟨_,_,_,_,_,r,mb,kb,v,h⟩⟩
  · rintro ⟨_,_,_,_,_,l,ma,ka,u,h⟩
    obtain ⟨_,_,_,_,_,r,mb,kb,v,h⟩ := pass_seq.mp h
    exact ⟨_,_,_,_,_,same.mpr (tracks_seq.mpr ⟨_,_,_,l,r,rfl⟩),E.seq_iff.mpr ⟨_,ma,mb⟩,
      List.append_subset.mpr ⟨ka,kb⟩,tracks_seq.mpr ⟨_,_,_,u,v,rfl⟩,h⟩

private def chain (ops : List Instr) (x : Piece) :=
  ops.foldr (fun op tail => (Piece.block [op]).seq tail) x

private theorem linked (lic : Licensed host p) (adv : f.advance xs = some g) (x : Piece) :
    Related host p f ((Piece.block xs).seq x) (chain xs x) := by
  induction xs generalizing f with
  | nil => exact fun _ _ => nil_pass
  | cons a xs ih =>
    cases xs with
    | nil => exact fun _ _ => Iff.rfl
    | cons b ys =>
      obtain ⟨m,first,rest⟩ := split_ops (xs := [a]) (ys := b :: ys) adv
      intro w i fit aux
      exact (cons_pass ..).trans (fixed_block lic first (ih rest) fit aux)

private theorem along (lic : Licensed host p) (adv : f.advance xs = some g)
    (tail : Related host p g x y) : Related host p f (chain xs x) (chain xs y) := by
  induction xs generalizing f with
  | nil =>
    cases (show f.advance [] = some f from Frame.advance_iff.mpr rfl).symm.trans adv
    exact tail
  | cons a xs ih =>
    obtain ⟨_,first,rest⟩ := split_ops (xs := [a]) (ys := xs) adv
    intro w i fit aux
    exact fixed_block (x := chain xs x) (y := chain xs y) lic first (fun l r => ih rest l r) fit aux

theorem reads_pass {trace : List Tagged} (adv : f.advance (UnifiedParallel.ops trace) = some f)
    (fit : Fits host f.env w) (aux : Fits host f.env i) :
    Pass host p f [w] [i] ((Piece.block (UnifiedParallel.ops trace)).seq x) ↔
    Pass host p f [w] [i] x := by
  have all : ∀ op ∈ UnifiedParallel.ops trace, covered host p (.op op) ∧
      Permit host p (.op op) ∧ actionSpan (.op op) = {} := by
    intro op mem
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    unfold E.Dep.Flow.Parallel.emit
    split <;> exact ⟨rfl,rfl,rfl⟩
  have prop : ∀ ops : List Instr, (∀ op ∈ ops, covered host p (.op op) ∧
      Permit host p (.op op) ∧ actionSpan (.op op) = {}) →
      supports host p (block ops) ∧ Linear host p (block ops) ∧ span (block ops) = {} := by
    intro ops
    induction ops with
    | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
    | cons a ops ih =>
      intro ok
      obtain ⟨l,r,e⟩ := ok a List.mem_cons_self
      obtain ⟨c,d,z⟩ := ih fun x h => ok x (List.mem_cons_of_mem _ h)
      cases ops with
      | nil => exact ⟨l,r,e⟩
      | cons => exact ⟨Bool.and_eq_true_iff.mpr ⟨l,c⟩,⟨r,d⟩,by simp [block,span,e,z]; rfl⟩
  obtain ⟨cov,line,eq⟩ := prop _ all
  have ty := block_typed adv
  obtain ⟨_,_,run,_⟩ := walked fit cov ty (by rw [eq]) (fun _ _ => id)
  obtain ⟨v,j,_,rfl,last,e,good,again,final,d⟩ := straight fit aux line ty run
  cases e.restore (by rw [eq]) fit last
  cases d.restore (by rw [eq]) aux final
  exact prepend ⟨_,rfl,run⟩ good again

theorem scheduled {front back : List Instr} {t u : List Tagged} {m : E.State}
    (lic : Licensed host p) (first : f.advance front = some m)
    (one : m.advance (UnifiedParallel.ops t) = some m)
    (two : m.advance (UnifiedParallel.ops u) = some m)
    (last : m.advance back = some g) (tail : Related host p g x y) :
    Related host p f
      ((Piece.block (front ++ (UnifiedParallel.ops t ++ back))).seq x)
      ((Piece.block (front ++ (UnifiedParallel.ops u ++ back))).seq y) := by
  intro w i fit aux
  rw [linked lic (Target.cat first (Target.cat one last)) x fit aux,
    linked lic (Target.cat first (Target.cat two last)) y fit aux]
  have mid : Related host p m (chain (UnifiedParallel.ops t) (chain back x))
      (chain (UnifiedParallel.ops u) (chain back y)) := by
    intro v j l r
    rw [← linked lic one _ l r,← linked lic two _ l r,reads_pass one l r,reads_pass two l r]
    exact along lic last tail l r
  simpa only [chain,List.foldr_append] using along lic first (@mid) fit aux

end SHITalgebra.L1.Metadata.Static.Physical
