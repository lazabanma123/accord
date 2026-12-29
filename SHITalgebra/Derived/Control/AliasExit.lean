import SHITalgebra.Core.Control.Loop

/-! 从同一入口出发的所有者分支。已有别名只能被撤销，不能改指其他槽。 -/
namespace SHITalgebra.Owner.AliasExit

variable {e m : Env} {t u : Table} {ops : List Op}

private theorem step {i : Instr} (lo : resolve e i = some (m, ops))
    (ran : Fragment t ops u) (p : Alias) (s : Slot) :
    u.refs p = some s ↔ t.refs p = some s ∧ Op.use (.slot s) .free ∉ ops := by
  cases i with
  | create x r n =>
    simp [resolve] at lo
    obtain ⟨_, rfl, rfl⟩ := lo
    cases live : t.live r <;> simp [Fragment, execute, Table.step, live] at ran
    subst u
    simp
  | move x y =>
    cases hx : e x <;> cases hy : e y <;> simp [resolve, hx, hy] at lo
    obtain ⟨rfl, rfl⟩ := lo
    cases ran
    simp
  | read x | write x _ | free x =>
    obtain ⟨r, hx⟩ : ∃ r, e x = some r := by
      cases hx : e x <;> simp_all [resolve]
    simp [resolve, hx] at lo
    obtain ⟨rfl, rfl⟩ := lo
    cases live : t.live r <;>
      simp [Fragment, execute, Table.step, Table.lookup, live] at ran
    subst u
    simp [Table.applyAt] <;> grind

theorem survives {code : List Instr} (lo : lower e code = some (m, ops))
    (ran : Fragment t ops u) (p : Alias) (s : Slot) :
    u.refs p = some s ↔ t.refs p = some s ∧ Op.use (.slot s) .free ∉ ops := by
  induction code generalizing e t ops with
  | nil =>
    cases lo
    cases ran
    simp
  | cons i rest ih =>
    unfold lower at lo
    obtain ⟨⟨mid, first⟩, resolveI, tail⟩ := Option.bind_eq_some_iff.mp lo
    obtain ⟨⟨out, later⟩, lowerRest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨v, one, more⟩ := fragment_append_iff.mp ran
    rw [ih lowerRest more, step resolveI one]
    simp [and_assoc]

variable {aliases : List Alias} {f l r : Frame aliases}
    {left right : List Instr} {ls rs : List Op}

private theorem at_exit (ok : f.advance left = some l)
    (lo : lower f.env left = some (l.env, ls)) (p : Alias) (s : Slot) :
    l.table.refs p = some s ↔
      f.table.refs p = some s ∧ Op.use (.slot s) .free ∉ ls := by
  have ran := Frame.advance_iff.mp ok
  simp [evalWith, lo] at ran
  obtain ⟨_, done, eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact survives lo done p s

-- 只比较入口别名所指的槽是否被释放过。次数、次序和其他槽都不参与这一项。
theorem same_exit_iff (a : f.advance left = some l) (b : f.advance right = some r)
    (la : lower f.env left = some (l.env, ls)) (lb : lower f.env right = some (r.env, rs)) :
    l = r ↔ l.env = r.env ∧ ∀ p s, f.table.refs p = some s →
      (Op.use (.slot s) .free ∈ ls ↔ Op.use (.slot s) .free ∈ rs) := by
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro p s hit
    have same := (at_exit a la p s).symm.trans (at_exit b lb p s)
    simp [hit] at same
    simpa using not_congr same
  · rintro ⟨names, same⟩
    apply Frame.same_frame names
    intro p _
    have eq (s : Slot) : l.table.refs p = some s ↔ r.table.refs p = some s := by
      rw [at_exit a la, at_exit b lb]
      by_cases hit : f.table.refs p = some s
      · rw [same p s hit]
      · simp [hit]
    cases h : l.table.refs p with
    | some s => exact ((eq s).mp h).symm
    | none =>
      cases k : r.table.refs p with
      | none => rfl
      | some s => exact h.symm.trans ((eq s).mpr k)

theorem join_iff (a : f.advance left = some l) (b : f.advance right = some r)
    (la : lower f.env left = some (l.env, ls)) (lb : lower f.env right = some (r.env, rs)) :
    f.join? (fun c => some (if c then left else right)) = some l ↔
      l.env = r.env ∧ ∀ p s, f.table.refs p = some s →
        (Op.use (.slot s) .free ∈ ls ↔ Op.use (.slot s) .free ∈ rs) := by
  rw [Frame.join_iff, ← same_exit_iff a b la lb]
  constructor
  · intro both
    have reached : f.advance right = some l := Frame.advance_iff.mpr (both false)
    exact Option.some.inj (reached.symm.trans b)
  · rintro rfl c
    cases c
    · exact Frame.advance_iff.mp b
    · exact Frame.advance_iff.mp a

-- 一个循环回边与空路径汇合。空路径未释放任何入口槽。
theorem loop_iff (a : f.advance left = some l)
    (la : lower f.env left = some (l.env, ls)) :
    f.loop? left = some f ↔ l.env = f.env ∧ ∀ p s, f.table.refs p = some s →
      Op.use (.slot s) .free ∉ ls := by
  have idle : f.advance [] = some f := Frame.advance_iff.mpr rfl
  rw [Frame.loop_iff, a, Option.some.injEq, and_iff_left rfl,
    same_exit_iff a idle la (rs := []) rfl]
  simp

end SHITalgebra.Owner.AliasExit
