import SHITalgebra.Core.Owner.Owner

namespace SHITalgebra.Owner

variable {env next : Env} {t u : Table} {x : Name} {s : Slot}

private theorem OwnOK.create (ok : OwnOK env t) (fresh : env x = none)
    (vacant : t.live s = false) (live : u.live = put t.live s true) :
    OwnOK (put env x (some s)) u where
  cover r := by
    rw [live]
    by_cases eq : r = s
    · subst r
      exact iff_of_true (by simp [put]) ⟨x, by simp [put]⟩
    · simp only [put, ite_eq_right eq, ok.cover]
      constructor
      · rintro ⟨a, ha⟩
        have ne : a ≠ x := by rintro rfl; simp [fresh] at ha
        exact ⟨a, by simpa [ne] using ha⟩
      · rintro ⟨a, ha⟩
        split at ha
        · simp [Ne.symm eq] at ha
        · exact ⟨a, ha⟩
  unique := by
    intro a b r ha hb
    have absent := (ok.vacant_iff s).mp vacant
    simp only [put] at ha hb
    split at ha <;> split at hb
    · exact ‹a = x›.trans ‹b = x›.symm
    · cases ha; exact (absent b hb).elim
    · cases hb; exact (absent a ha).elim
    · exact ok.unique ha hb

private theorem OwnOK.free (ok : OwnOK env t) (bound : env x = some s)
    (live : u.live = put t.live s false) : OwnOK (put env x none) u where
  cover r := by
    rw [live]
    constructor
    · intro hr
      simp only [put] at hr
      split at hr
      · contradiction
      · obtain ⟨a, ha⟩ := (ok.cover r).mp hr
        have ne : a ≠ x := by rintro rfl; simp [bound, Ne.symm ‹r ≠ s›] at ha
        exact ⟨a, by simp [put, ne, ha]⟩
    · rintro ⟨a, ha⟩
      have ne : a ≠ x := by rintro rfl; simp [put] at ha
      have old : env a = some r := by simpa [put, ne] using ha
      have diff : r ≠ s := by rintro rfl; exact ne (ok.unique old bound)
      simpa [put, diff] using (ok.cover r).mpr ⟨a, old⟩
  unique := by
    intro a b r ha hb
    simp only [put] at ha hb
    split at ha <;> split at hb <;> first | contradiction | exact ok.unique ha hb

theorem resolve_preserves {i : Instr} {ops : List Op} (ok : OwnOK env t)
    (resolved : resolve env i = some (next, ops)) (ran : execute Table.step t ops = some u) :
    OwnOK next u := by
  cases i with
  | create x s n =>
    cases hx : env x <;> simp [resolve, hx] at resolved
    obtain ⟨rfl, rfl⟩ := resolved
    cases hs : t.live s <;> simp [execute, Table.step, hs] at ran
    subst u
    exact ok.create hx hs rfl
  | move x y =>
    cases hx : env x <;> cases hy : env y <;> simp [resolve, hx, hy] at resolved
    obtain ⟨rfl, rfl⟩ := resolved
    cases ran
    exact ok.transfer x y
  | read x | write x _ | free x =>
    cases hx : env x with
    | none => simp [resolve, hx] at resolved
    | some s =>
      simp [resolve, hx] at resolved
      obtain ⟨rfl, rfl⟩ := resolved
      have hs := (ok.cover s).mpr ⟨x, hx⟩
      simp [execute, Table.step, Table.lookup, hs] at ran
      subst u
      first | exact ok | exact ok.free hx rfl

theorem lower_preserves {code : List Instr} {ops : List Op} (ok : OwnOK env t)
    (lowered : lower env code = some (next, ops)) (ran : Fragment t ops u) : OwnOK next u := by
  induction code generalizing env t ops with
  | nil =>
    simp [lower] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    cases ran
    exact ok
  | cons i rest ih =>
    cases hi : resolve env i with
    | none => simp [lower, hi] at lowered
    | some pair =>
      obtain ⟨mid, head⟩ := pair
      cases hr : lower mid rest with
      | none => simp [lower, hi, hr] at lowered
      | some pair =>
        obtain ⟨last, tail⟩ := pair
        simp [lower, hi, hr] at lowered
        obtain ⟨rfl, rfl⟩ := lowered
        obtain ⟨m, first, later⟩ := fragment_append_iff.mp ran
        exact ih (resolve_preserves ok hi first) hr later

theorem OwnOK.after_eval (ok : OwnOK env t) {code : List Instr}
    (ran : evalWith Table.step env t code = some (next, u)) : OwnOK next u := by
  obtain ⟨⟨mid, ops⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨last, ex, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact lower_preserves ok lo ex

-- 复用底层片段定理。出口既要保留唯一责任，也要能作为下一段的入口。
theorem sound {h : Heap} {code : List Instr} (wf : NoFuture h)
    (ok : OwnOK env (project h)) (accepted : evalWith Table.step env (project h) code = some (next, u)) :
    OwnOK next u ∧ ∃ last, evalWith Heap.step env h code = some (next, last) ∧
      project last = u ∧ NoFuture last := by
  cases lo : lower env code with
  | none => simp [evalWith, lo] at accepted
  | some pair =>
    obtain ⟨finalEnv, ops⟩ := pair
    cases st : execute Table.step (project h) ops with
    | none => simp [evalWith, lo, st] at accepted
    | some finalTable =>
      simp [evalWith, lo, st] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨last, ran, proj, safe⟩ := fragment_sound wf st
      exact ⟨lower_preserves ok lo st, last, by simp [evalWith, lo, ran], proj, safe⟩

-- 从空状态执行。前缀可以保留活对象，不能要求空出口。
abbrev SafeRun (xs : List Instr) : Prop :=
  ∃ e h, run xs = some (e,h) ∧ OwnOK e (project h) ∧ NoFuture h

-- 作用域、通道和直线块共用同一条反向模拟。
theorem eval_project {h k : Heap} {xs : List Instr} (wf : NoFuture h)
    (pass : evalWith Heap.step env h xs = some (next,k)) :
    evalWith Table.step env (project h) xs = some (next,project k) := by
  obtain ⟨⟨_,raw⟩,lo,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,ran,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  simp [evalWith,lo,(simulation raw h wf).1,ran]

theorem check_sound (code : List Instr) (accepted : check code = true) :
    SafeRun code := by
  unfold check at accepted
  cases st : evalWith Table.step empty {} code with
  | none => simp [st] at accepted
  | some pair =>
    obtain ⟨e, t⟩ := pair
    obtain ⟨ok, last, ran, proj, safe⟩ :=
      sound (h := {}) (by intro a r g found; cases found) empty_ok st
    exact ⟨e, last, ran, proj.symm ▸ ok, safe⟩

theorem safeRun_iff {xs : List Instr} : SafeRun xs ↔ (run xs).isSome = true := by
  constructor
  · rintro ⟨e,h,ran,_⟩
    exact Option.isSome_iff_exists.mpr ⟨_,ran⟩
  · intro ok
    obtain ⟨⟨e,h⟩,ran⟩ := Option.isSome_iff_exists.mp ok
    have wf : NoFuture {} := by intro a r g found; cases found
    exact check_sound xs (Option.isSome_iff_exists.mpr ⟨_,eval_project wf ran⟩)

end SHITalgebra.Owner
