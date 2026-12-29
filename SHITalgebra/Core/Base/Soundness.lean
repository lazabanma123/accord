import SHITalgebra.Core.Base.Model

namespace SHITalgebra

-- 避免凭空产生指向未来实例的别名。旧世代的记录可以继续留在堆中。
def NoFuture (h : Heap) : Prop :=
  ∀ a s g, h.refs a = some (s, g) → g ≤ h.epoch s

def project (h : Heap) : Table where
  live s := (h.data s).isSome
  refs a := h.lookup (.ref a)

theorem noFuture_apply (h : Heap) (ok : NoFuture h) (s v : Nat) (act : Action) :
    NoFuture (h.applyAt s v act) := by
  intro a r g found
  cases act with
  | read | write => exact ok a r g found
  | bind dst =>
    by_cases eq : a = dst
    · simp [Heap.applyAt, put, eq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact Nat.le_refl _
    · exact ok a r g (by simpa [Heap.applyAt, put, eq] using found)
  | free =>
    have le := ok a r g found
    simp only [Heap.applyAt, put]
    split
    · subst r; exact Nat.le_succ_of_le le
    · exact le

-- 关键一步。推进一个槽位的世代恰好等价于撤销表中指向它的所有别名。
theorem invalidate (h : Heap) (ok : NoFuture h) (s v : Nat) (a : Alias) :
    (h.applyAt s v .free).lookup (.ref a) =
      (if h.lookup (.ref a) = some s then none else h.lookup (.ref a)) := by
  cases found : h.refs a with
  | none => simp [Heap.applyAt, Heap.lookup, found]
  | some pair =>
    obtain ⟨r, g⟩ := pair
    by_cases eq : r = s
    · subst r
      have past := Nat.ne_of_lt (Nat.lt_succ_of_le (ok a s g found))
      by_cases current : g = h.epoch s
      · simp [Heap.applyAt, Heap.lookup, found, put, current]
      · simp [Heap.applyAt, Heap.lookup, found, put, current, past]
    · simp [Heap.applyAt, Heap.lookup, found, put, eq]

private theorem table_eq {t u : Table} (live : t.live = u.live) (refs : t.refs = u.refs) :
    t = u := by
  cases t; cases u; exact Table.mk.injEq .. |>.mpr ⟨live, refs⟩

private theorem live_put (data : Slot → Option Nat) (s : Slot) (v : Option Nat) :
    (fun i => (put data s v i).isSome) = put (fun i => (data i).isSome) s v.isSome := by
  funext i
  simp only [put]
  split <;> rfl

theorem project_apply (h : Heap) (ok : NoFuture h) (s v : Nat) (act : Action)
    (live : h.data s = some v) :
    project (h.applyAt s v act) = (project h).applyAt s act := by
  cases act with
  | read => rfl
  | bind dst =>
    refine table_eq rfl ?_
    funext a
    by_cases eq : a = dst
    · simp [project, Table.applyAt, Heap.applyAt, Heap.lookup, put, eq]
    · simp only [project, Table.applyAt, Heap.applyAt, Heap.lookup, put, ite_eq_right eq]
      rfl
  | write n =>
    refine table_eq ?_ rfl
    funext i
    by_cases eq : i = s <;> simp [project, Table.applyAt, Heap.applyAt, put, eq, live]
  | free =>
    exact table_eq (live_put h.data s none) (funext (invalidate h ok s v))

theorem step_correct (h : Heap) (ok : NoFuture h) (op : Op) :
    (project h).step op = (h.step op).map project ∧
    ∀ next, h.step op = some next → NoFuture next := by
  cases op with
  | create s n =>
    simp only [Table.step, Heap.step, show (project h).live s = (h.data s).isSome from rfl]
    split
    · simp
    · constructor
      · exact congrArg some (table_eq (live_put h.data s (some n)).symm rfl)
      · intro next eq; cases eq; exact ok
  | use p act =>
    have look : (project h).lookup p = h.lookup p := by cases p <;> rfl
    simp only [Table.step, Heap.step, look]
    cases hx : h.lookup p with
    | none => simp
    | some s =>
      have status : (project h).live s = (h.data s).isSome := rfl
      cases val : h.data s with
      | none => simp [status, val]
      | some v =>
        simp [status, val, project_apply h ok s v act val, noFuture_apply h ok]

theorem simulation (ops : List Op) (h : Heap) (ok : NoFuture h) :
    execute Table.step (project h) ops = (execute Heap.step h ops).map project ∧
    ∀ last, execute Heap.step h ops = some last → NoFuture last := by
  induction ops generalizing h with
  | nil => exact ⟨rfl, by intro last eq; cases eq; exact ok⟩
  | cons op rest ih =>
    obtain ⟨step, preserve⟩ := step_correct h ok op
    simp only [execute, step]
    cases eq : h.step op with
    | none => simp
    | some next => exact ih next (preserve next eq)

theorem check_iff_runs (ops : List Op) :
    check ops = true ↔ ∃ h, run ops = some h := by
  have ok : NoFuture {} := by intro a s g found; cases found
  unfold check run
  rw [show ({} : Table) = project {} from rfl, (simulation ops {} ok).1]
  cases execute Heap.step {} ops <;> simp

end SHITalgebra
