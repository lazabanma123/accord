import SHITalgebra.Derived.Control.AliasExit

/-! 只研究公共后缀的整槽存活性。保留两边一致的别名，不改动 Frame.join?。 -/
namespace SHITalgebra.Owner.AliasMeet

-- 两侧活槽相同才使用这个视图。只有同时出现的 (别名, 槽) 才可见。
def meet (l r : Table) : Table :=
  { l with refs := fun a => if l.refs a = r.refs a then l.refs a else none }

def Compatible (l r : Table) : Prop :=
  ∀ a s t, l.refs a = some s → r.refs a = some t → s = t

variable {l r : Table}

theorem mem (a : Alias) (s : Slot) :
    (meet l r).refs a = some s ↔ l.refs a = some s ∧ r.refs a = some s := by
  simp [meet]
  grind

private theorem preserve (ok : Compatible l r) (s : Slot) (act : Action) :
    Compatible (l.applyAt s act) (r.applyAt s act) := by
  intro a x y hx hy
  cases act with
  | read | write _ => exact ok a x y hx hy
  | bind b =>
    by_cases eq : a = b
    · simp [Table.applyAt, put, eq] at hx hy
      exact hx.symm.trans hy
    · simp [Table.applyAt, put, eq] at hx hy
      exact ok a x y hx hy
  | free =>
    simp [Table.applyAt] at hx hy
    exact ok a x y hx.2 hy.2

private theorem apply_meet (l r : Table) (s : Slot) (act : Action) :
    (meet l r).applyAt s act = meet (l.applyAt s act) (r.applyAt s act) := by
  apply (Table.mk.injEq ..).mpr
  refine ⟨by cases act <;> rfl, ?_⟩
  funext a
  cases act with
  | read | write _ => rfl
  | bind b =>
    by_cases eq : a = b <;> simp [Table.applyAt, meet, put, eq]
  | free =>
    simp only [Table.applyAt, meet]
    grind

-- 两侧均成功才保留公共出口。
def both (l r : Option Table) : Option Table := do
  return meet (← l) (← r)

theorem execute_meet (live : l.live = r.live) (ok : Compatible l r) (ops : List Op) :
    execute Table.step (meet l r) ops =
      both (execute Table.step l ops) (execute Table.step r ops) := by
  induction ops generalizing l r with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | create s n =>
      cases hr : r.live s
      · have recStep := ih (l := {l with live := put l.live s true})
          (r := {r with live := put r.live s true}) (by simp [live]) ok
        simpa [meet, execute, Table.step, live, hr] using recStep
      · simp [meet, execute, Table.step, live, hr, both]
    | use p act =>
      have look (s : Slot) : (meet l r).lookup p = some s ↔
          l.lookup p = some s ∧ r.lookup p = some s := by
        cases p with
        | slot _ => simp [Table.lookup]
        | ref a => exact mem a s
      have absent (bad : l.lookup p = none ∨ r.lookup p = none) :
          (meet l r).lookup p = none := by
        cases h : (meet l r).lookup p with
        | none => rfl
        | some s => have := (look s).mp h; grind
      cases hl : l.lookup p with
      | none => simp [execute, Table.step, hl, absent (.inl hl), both]
      | some s =>
        cases hr : r.lookup p with
        | none => simp [execute, Table.step, hr, absent (.inr hr), both]
        | some t =>
          have same : s = t := by
            cases p with
            | slot _ => simp [Table.lookup] at hl hr; exact hl.symm.trans hr
            | ref a => exact ok a s t hl hr
          subst t
          have found := (look s).mpr ⟨hl, hr⟩
          have active : (meet l r).live = r.live := live
          cases valid : r.live s
          · simp [execute, Table.step, found, hl, hr, active, live, valid, both]
          · have after : (l.applyAt s act).live = (r.applyAt s act).live := by
              cases act <;> simp [Table.applyAt, live]
            simpa [execute, Table.step, found, hl, hr, active, live, valid, apply_meet]
              using ih after (preserve ok s act)

theorem accepts_iff (live : l.live = r.live) (ok : Compatible l r) (ops : List Op) :
    (execute Table.step (meet l r) ops).isSome = true ↔
      (execute Table.step l ops).isSome = true ∧ (execute Table.step r ops).isSome = true := by
  rw [execute_meet live ok]
  cases execute Table.step l ops <;> cases execute Table.step r ops <;> simp [both]

-- 即便同名别名在两臂改指不同槽，交集通过依然足以保证两侧通过。
theorem sound (live : l.live = r.live) (ops : List Op)
    (pass : (execute Table.step (meet l r) ops).isSome = true) :
    (execute Table.step l ops).isSome = true ∧ (execute Table.step r ops).isSome = true := by
  have includeSide (t : Table) (eq : l.live = t.live)
      (sub : ∀ a s, (meet l r).refs a = some s → t.refs a = some s) :
      (execute Table.step t ops).isSome = true := by
    have ok : Compatible (meet l r) t := by
      intro a s u hit other
      exact Option.some.inj ((sub a s hit).symm.trans other)
    have idem : meet (meet l r) t = meet l r := by
      apply (Table.mk.injEq ..).mpr
      refine ⟨rfl, ?_⟩
      funext a
      change (if (meet l r).refs a = t.refs a then (meet l r).refs a else none) = (meet l r).refs a
      cases h : (meet l r).refs a with
      | none => simp
      | some s => simp [sub a s h]
    exact ((accepts_iff (l := meet l r) eq ok ops).mp (by rwa [idem])).2
  exact ⟨includeSide l rfl (fun a s h => ((mem a s).mp h).1),
    includeSide r live (fun a s h => ((mem a s).mp h).2)⟩

variable {aliases : List Alias} {f g h : Frame aliases} {left right : List Instr}

private theorem origin (ok : f.advance left = some g) (a : Alias) (s : Slot)
    (hit : g.table.refs a = some s) : f.table.refs a = some s := by
  have ran := Frame.advance_iff.mp ok
  unfold evalWith at ran
  obtain ⟨⟨_, _⟩, lo, tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, done, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ((AliasExit.survives lo done a s).mp hit).1

-- 只要求两个所有者出口名字映射相同。活槽一致与别名目标兼容都由现有定理推出。
theorem owner_exits (a : f.advance left = some g) (b : f.advance right = some h)
    (names : g.env = h.env) (ops : List Op) :
    execute Table.step (meet g.table h.table) ops =
      both (execute Table.step g.table ops) (execute Table.step h.table ops) := by
  apply execute_meet
  · funext s
    apply Bool.eq_iff_iff.mpr
    rw [g.owns.cover, h.owns.cover, names]
  · intro p s t x y
    exact Option.some.inj ((origin a p s x).symm.trans (origin b p t y))

end SHITalgebra.Owner.AliasMeet
