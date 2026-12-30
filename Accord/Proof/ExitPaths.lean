import Accord.Proof.ExitBase

namespace Accord.ExitPorts

variable {out : List Nat} {base : Option State} {s a b : State} {code : Code}
    {xs : List Op} {d : Option Exit} {l r : Result}

private def Ending (out : List Nat) (base : Option State) (s : State) (d : Option Exit)
    (r : Result) : Prop :=
  match d with
  | none => ∃ t, r = some (some t) ∧ Same s t
  | some .returned => Closed out s
  | some .stop | some .again => ∃ t, base = some t ∧ Same s t

private theorem Ending.cast (ok : Ending out base a d r) (eq : Same a b) :
    Ending out base b d r := by
  rcases d with _|(_|_|_) <;> try exact Closed.cast ok eq
  all_goals
    obtain ⟨t,hit,same⟩ := ok
    exact ⟨t,hit,eq.symm.trans same⟩

private theorem Ending.weaken (ok : Ending out base s d l)
    (eq : ∀ x, l = some (some x) → ∃ y, r = some (some y) ∧ Same x y) :
    Ending out base s d r := by
  rcases d with _|(_|_|_) <;> try exact ok
  obtain ⟨x,hit,h⟩ := ok
  obtain ⟨y,next,g⟩ := eq _ hit
  exact ⟨y,next,h.trans g⟩

private theorem merge_ok (h : (merge l r).isSome) :
    l.isSome ∧ r.isSome ∧
    (∀ x, l = some (some x) → ∃ y, merge l r = some (some y) ∧ Same x y) ∧
    (∀ x, r = some (some x) → ∃ y, merge l r = some (some y) ∧ Same x y) := by
  rcases l with _|(_|a) <;> rcases r with _|(_|b) <;> simp only [merge] at h ⊢ <;>
    try contradiction
  case some.some.some.some =>
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      refine ⟨rfl,rfl,?_,?_⟩
      · rintro _ e; cases e; exact ⟨_,rfl,.refl _⟩
      · rintro _ e; cases e; exact ⟨_,rfl,(same eq).symm⟩
    contradiction
  all_goals exact ⟨rfl,rfl,fun x e => by cases e <;> exact ⟨_,rfl,.refl _⟩,
    fun x e => by cases e <;> exact ⟨_,rfl,.refl _⟩⟩

private theorem seq_first {b : Code} (h : (scan out base s (.seq code b)).isSome) :
    (scan out base s code).isSome := by
  rw [scan] at h
  cases eq : scan out base s code <;> rw [eq] at h <;> first | contradiction | rfl

private theorem accepted {test : State → Bool} (ok : accepts test l) :
    l.isSome ∧ (∀ t, l = some (some t) → test t) := by
  rcases l with _|(_|a) <;> simp [accepts] at ok ⊢
  exact ok

private theorem split_loop {test} (h : (scan out base s (.loop test code)).isSome) :
    Same (test.foldl advance s) s ∧
    (scan out (some s) s code).isSome ∧
    (∀ t, scan out (some s) s code = some (some t) → Same s t) ∧
    scan out base s (.loop test code) = some (some s) := by
  rw [scan] at h ⊢
  split at h
  · rename_i ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨used,after⟩ := accepted rest
    exact ⟨same first,used,fun t eq => same (after t eq),ite_eq_left ok⟩
  contradiction

private theorem path (p : ExecutionPath code xs d) (h : (scan out base s code).isSome) :
    Ending out base (xs.foldl advance s) d (scan out base s code) := by
  induction p generalizing s base with
  | block => rw [scan]; exact ⟨_,rfl,.refl _⟩
  | @exit e =>
    cases e <;> simp only [scan,List.foldl_nil,Ending] at h ⊢
    all_goals split at h
    all_goals first | contradiction | exact closed (by assumption) |
      (rename_i ok; cases base <;> first | contradiction | exact ⟨_,rfl,same ok⟩)
  | @next a xs b ys d _ _ first next =>
    obtain ⟨u,eq,ok⟩ := first (seq_first h)
    rw [scan,eq] at h ⊢
    rw [List.foldl_append]
    exact (next h).cast (ok.block ys).symm
  | @skip a xs d b _ ih =>
    have ok := ih (seq_first h)
    cases d <;> exact ok
  | left _ ih =>
    rw [scan] at h ⊢
    obtain ⟨l,_,move,_⟩ := merge_ok h
    exact (ih l).weaken move
  | right _ ih =>
    rw [scan] at h ⊢
    obtain ⟨_,r,_,move⟩ := merge_ok h
    exact (ih r).weaken move
  | done =>
    obtain ⟨same,_,_,last⟩ := split_loop h
    exact ⟨_,last,same⟩
  | @stop test b xs _ ih =>
    obtain ⟨same,body,_,last⟩ := split_loop h
    obtain ⟨u,eq,saved⟩ := ih body
    cases eq
    rw [List.foldl_append]
    exact ⟨_,last,(same.block _).trans saved⟩
  | ret _ ih =>
    obtain ⟨same,body,_⟩ := split_loop h
    rw [List.foldl_append]
    exact (ih body).cast (same.block _).symm
  | @again d b xs test ys next exit _ _ ih tail =>
    obtain ⟨same,body,back,_⟩ := split_loop h
    have loop : Same (xs.foldl advance s) s := by
      have step := ih body
      rcases exit with rfl | rfl
      · obtain ⟨u,eq,now⟩ := step
        exact now.trans (back u eq).symm
      · obtain ⟨u,eq,now⟩ := step
        cases eq; exact now
    simp only [List.foldl_append]
    exact (tail h).cast (((same.block xs).trans loop).block ys).symm

theorem checked_path {p : Procedure} (h : balanced p) (exec : ExecutionPath p.code xs d) :
    Closed (expected p) (xs.foldl advance (start p)) := by
  obtain ⟨used,fall⟩ := accepted h
  have last := path exec used
  rcases d with _|(_|_|_)
  · obtain ⟨t,eq,same⟩ := last
    exact (closed (fall t eq)).cast same.symm
  all_goals first | exact last | (obtain ⟨_,eq,_⟩ := last; contradiction)

end Accord.ExitPorts
