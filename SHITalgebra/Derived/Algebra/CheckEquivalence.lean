import SHITalgebra.Derived.Algebra.Loop

/-! 只比较结构化资源检查的判决和出口。未比较实际执行轨迹。 -/
namespace SHITalgebra.E.Dep.Flow
open Renew (Cursor OK)

variable {s t u v : Cursor} {a b c d p q : Code}

theorem Balanced.symm (h : Balanced s t) : Balanced t s :=
  ⟨h.1.symm,fun e => (h.2.1 e).symm,fun x => (h.2.2 x).symm⟩

theorem Balanced.trans (h : Balanced s t) (k : Balanced t u) : Balanced s u :=
  ⟨h.1.trans k.1,fun e => (h.2.1 e).trans (k.2.1 e),fun x => (h.2.2 x).trans (k.2.2 x)⟩

theorem joined_self : Joined s t t ↔ Balanced s t := by
  rw [joined_iff,balanced_iff,sup_idem,and_self_left]

-- 双向使用时，同时保留成功、拒绝和出口的平衡关系。
def Preserves (p q : Code) : Prop :=
  ∀ ⦃s t u : Cursor⦄, OK s → OK t → Balanced s t → build s p = some u →
    ∃ v, build t q = some v ∧ Balanced u v

theorem Preserves.seq (h : Preserves a b) (k : Preserves c d) :
    Preserves (.seq a c) (.seq b d) := by
  intro s t u left right eq pass
  obtain ⟨m,first,last⟩ := seq_iff.mp pass
  obtain ⟨n,one,mid⟩ := h left right eq first
  obtain ⟨v,two,out⟩ := k (verified left first).1 (verified right one).1 mid last
  exact ⟨v,seq_iff.mpr ⟨n,one,two⟩,out⟩

theorem Preserves.branch (h : Preserves a b) (k : Preserves c d) :
    Preserves (.branch a c) (.branch b d) := by
  intro s t u left right eq pass
  obtain ⟨l,r,first,last,frame,rfl⟩ := (branch_iff left).mp pass
  obtain ⟨m,one,x⟩ := h left right eq first
  obtain ⟨n,two,y⟩ := k left right eq last
  have aligned := x.1.symm.trans (frame.trans y.1)
  exact ⟨_,(branch_iff right).mpr ⟨m,n,one,two,aligned,rfl⟩,
    (joined frame).balanced (joined aligned) x y⟩

theorem Preserves.loop (h : Preserves a b) : Preserves (.loop a) (.loop b) := by
  intro s t u left right eq pass
  obtain ⟨rfl,m,first,back⟩ := (loop_iff left).mp pass
  obtain ⟨n,one,out⟩ := h left right eq first
  exact ⟨t,(loop_iff right).mpr ⟨rfl,n,one,eq.symm.trans (back.trans out)⟩,eq⟩

-- 直线块取两份相同的右侧入口，即可复用原有的分支定理。
theorem Preserves.refl (p : Code) : Preserves p p := by
  induction p with
  | block xs =>
    intro s t u _ _ eq pass
    have both := (joined_self.mpr eq).run xs
    change Renew.run s xs = some u at pass
    rw [pass] at both
    cases ran : Renew.run t xs with
    | none => rw [ran] at both; contradiction
    | some v =>
      rw [ran] at both
      exact ⟨v,ran,joined_self.mp both⟩
  | seq _ _ h k => exact h.seq k
  | branch _ _ h k => exact h.branch k
  | loop _ h => exact h.loop

theorem Preserves.of_local
    (h : ∀ ⦃s u⦄, OK s → build s p = some u → ∃ v, build s q = some v ∧ Balanced u v) :
    Preserves p q := by
  intro s t u left right eq pass
  obtain ⟨m,one,mid⟩ := h left pass
  obtain ⟨v,two,out⟩ := Preserves.refl q left right eq one
  exact ⟨v,two,mid.trans out⟩

def SameCheck (p q : Code) := Preserves p q ∧ Preserves q p

def summary (z : Cursor) := (z.frame,obligations z)

theorem SameCheck.result (h : SameCheck p q) (left : OK s) (right : OK t) (eq : Balanced s t) :
    (build s p).map summary =
    (build t q).map summary := by
  cases pass : build s p with
  | some u =>
    obtain ⟨v,ran,out⟩ := h.1 left right eq pass
    obtain ⟨frame,book⟩ := balanced_iff.mp out
    simp [summary,ran,frame,book]
  | none =>
    cases ran : build t q with
    | none => rfl
    | some v =>
      obtain ⟨u,one,_⟩ := h.2 right left eq.symm ran
      rw [pass] at one
      contradiction

-- 证明者只需比较同一个入口；放入上下文后，两边可以使用不同的等价表示。
theorem SameCheck.iff_at :
    SameCheck p q ↔ ∀ s, OK s →
      (build s p).map summary =
      (build s q).map summary := by
  constructor
  · exact fun h s ok => h.result ok ok (.refl s)
  · intro h
    have lift (a b : Code) (eq : ∀ s, OK s →
        (build s a).map summary =
        (build s b).map summary) : Preserves a b := by
      apply Preserves.of_local
      intro s u ok pass
      have same := eq s ok
      rw [pass] at same
      cases ran : build s b with
      | none => rw [ran] at same; contradiction
      | some v =>
        rw [ran] at same
        exact ⟨v,rfl,balanced_iff.mpr (Prod.mk.inj (Option.some.inj same))⟩
    exact ⟨lift p q h,lift q p fun s ok => (h s ok).symm⟩

theorem SameCheck.equivalence : Equivalence SameCheck where
  refl _ := ⟨.refl _,.refl _⟩
  symm h := ⟨h.2,h.1⟩
  trans h k := SameCheck.iff_at.mpr fun s ok =>
    (SameCheck.iff_at.mp h s ok).trans (SameCheck.iff_at.mp k s ok)

theorem SameCheck.refl (p : Code) : SameCheck p p := SameCheck.equivalence.refl p

theorem SameCheck.seq (h : SameCheck a b) (k : SameCheck c d) :
    SameCheck (.seq a c) (.seq b d) := ⟨h.1.seq k.1,h.2.seq k.2⟩

theorem SameCheck.branch (h : SameCheck a b) (k : SameCheck c d) :
    SameCheck (.branch a c) (.branch b d) := ⟨h.1.branch k.1,h.2.branch k.2⟩

theorem SameCheck.loop (h : SameCheck a b) : SameCheck (.loop a) (.loop b) :=
  ⟨h.1.loop,h.2.loop⟩

-- 移入两臂需要从合并成功推出两侧成功。严格循环不保证这个方向。
theorem push_tail (noLoop : loopFree p) :
    Preserves (.seq (.branch a b) p) (.branch (.seq a p) (.seq b p)) := by
  apply Preserves.of_local
  intro s u ok pass
  obtain ⟨m,arms,tail⟩ := seq_iff.mp pass
  obtain ⟨l,r,one,two,eq,rfl⟩ := (branch_iff ok).mp arms
  have both := (joined eq).build noLoop
  rw [tail] at both
  cases left : build l p <;> cases right : build r p <;> rw [left,right] at both <;>
    try contradiction
  rename_i x y
  change Joined u x y at both
  have aligned := both.left.symm.trans both.right
  refine ⟨_,(branch_iff ok).mpr ⟨x,y,seq_iff.mpr ⟨l,one,left⟩,
    seq_iff.mpr ⟨r,two,right⟩,aligned,rfl⟩,?_⟩
  exact both.balanced (joined aligned) (.refl _) (.refl _)

-- 提取共同后段时，原来更早的汇合点必须已经具备相同的所有者帧。
def Aligned (a b : Code) : Prop :=
  ∀ ⦃s l r⦄, OK s → build s a = some l → build s b = some r → l.frame = r.frame

theorem pull_tail (frames : Aligned a b) :
    Preserves (.branch (.seq a p) (.seq b p)) (.seq (.branch a b) p) := by
  apply Preserves.of_local
  intro s u ok pass
  obtain ⟨x,y,left,right,_,rfl⟩ := (branch_iff ok).mp pass
  obtain ⟨l,one,first⟩ := seq_iff.mp left
  obtain ⟨r,two,last⟩ := seq_iff.mp right
  have eq := frames ok one two
  obtain ⟨v,ran,out⟩ := join_forward (verified ok one).1 (verified ok two).1 eq first last
  exact ⟨v,seq_iff.mpr ⟨_,(branch_iff ok).mpr ⟨l,r,one,two,eq,rfl⟩,ran⟩,out.symm⟩

theorem factor_tail (frames : Aligned a b) (noLoop : loopFree p) :
    SameCheck (.seq (.branch a b) p) (.branch (.seq a p) (.seq b p)) :=
  ⟨push_tail noLoop,pull_tail frames⟩

theorem Aligned.of_program (eq : a.program = b.program) : Aligned a b := by
  intro s l r ok one two
  have first := (verified ok one).2
  rw [eq] at first
  exact (Prod.mk.inj (Option.some.inj (first.symm.trans (verified ok two).2))).1

end SHITalgebra.E.Dep.Flow
