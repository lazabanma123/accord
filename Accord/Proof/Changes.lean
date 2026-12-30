import Accord.IR.Activation
import Accord.Proof.FrameState

/-! 对照实际值表与占位。未写的普通变量保留原值，新出现的占位
    只能落在指定位置。这里只给上界，不要求每个候选位置都为空。 -/
namespace Accord.Run.Entry

structure Changes (f g : Frame) (writes holes : List Nat) : Prop where
  stable : ∀ ⦃x⦄, x ∉ writes → g.vars[x]? = f.vars[x]?
  vacant : ∀ ⦃x⦄, x ∈ g.vacant → x ∈ f.vacant ∨ x ∈ holes

namespace Changes

variable {f g a : Frame} {xs ys us vs : List Nat}

theorem same (vars : g.vars = f.vars) (vac : g.vacant = f.vacant) :
    Changes f g xs us :=
  ⟨by rw [vars]; simp,fun _ h => .inl (vac ▸ h)⟩

theorem insert {x v} (vars : g.vars = f.vars.insert x v) (hit : x ∈ xs)
    (vac : g.vacant = f.vacant) : Changes f g xs us := by
  refine ⟨?_,fun _ h => .inl (vac ▸ h)⟩
  intro i empty
  have ne : x ≠ i := fun eq => empty (eq ▸ hit)
  rw [vars]; simp [Std.HashMap.getElem?_insert,ne]

theorem add {x} (vars : g.vars = f.vars) (hit : x ∈ us)
    (vac : g.vacant = x :: f.vacant) : Changes f g xs us := by
  refine ⟨by rw [vars]; simp,?_⟩
  intro i mem
  rw [vac,List.mem_cons] at mem
  exact mem.elim (fun eq => .inr (eq.symm ▸ hit)) .inl

theorem trans (l : Changes f g xs us) (r : Changes g a ys vs) :
    Changes f a (xs ++ ys) (us ++ vs) := by
  constructor
  · intro i away
    simp at away
    exact (r.stable away.2).trans (l.stable away.1)
  intro i mem
  rw [List.mem_append,← or_assoc]
  exact (r.vacant mem).imp_left (fun h => l.vacant h)

theorem relocate (h : Changes f g xs us) {r t : Frame} (fromVars : r.vars = f.vars)
    (fromVac : r.vacant = f.vacant) (toVars : t.vars = g.vars) (toVac : t.vacant = g.vacant) :
    Changes r t xs us := by
  constructor
  · rw [fromVars,toVars]; exact h.stable
  · rw [fromVac,toVac]; exact h.vacant

end Changes
end Accord.Run.Entry
