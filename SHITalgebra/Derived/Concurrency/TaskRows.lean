import SHITalgebra.Derived.Concurrency.TaskLoans
import SHITalgebra.Derived.Borrow.SharedRows

/-! 任务句柄负责等待，读者名只标识一次借读。将当前依赖表投影成 SharedRows，
在每个快照内编号，既不分配运行时名字，也不跨快照比较这些编号。 -/
namespace SHITalgebra.TaskRows
open TaskLoans
open Owner (Name)
open Owner.SharedRows (Rows WellFormed readers source free)

-- 同名的本地资源、继承来源与临时读者互不混淆。
def key : Source → Name
  | .localSlot x => 4*x
  | .inherited x => 4*x+2

def reader (i : Nat) := 2*i+1

def rows : Links → Rows
  | [] => []
  | (_,s) :: rest => Owner.SharedRows.add (rows rest) (key s) (reader rest.length)

variable {xs : Links} {x h k : Nat} {s : Source}

private theorem absent {z : Name} (miss : ∀ i < xs.length, z ≠ reader i) :
    source (rows xs) z = none := by
  induction xs generalizing z with
  | nil => rfl
  | cons e rest ih =>
    have fresh := ih (z := reader rest.length) (by intro i hi eq; simp only [reader, Name] at eq; omega)
    simp only [List.length_cons] at miss
    rw [rows, Owner.SharedRows.source_add fresh, ite_eq_right (miss rest.length (by omega))]
    exact ih (by intro i hi; exact miss i (by omega))

theorem wellFormed (xs : Links) : WellFormed (rows xs) := by
  induction xs with
  | nil => exact Owner.SharedRows.empty_rows
  | cons e rest ih =>
    exact ih.extend (absent (by intro i hi eq; simp only [reader, Name] at eq; omega)) _

theorem owner (xs : Links) (s : Source) : source (rows xs) (key s) = none :=
  absent (by intro i _ eq; cases s <;> simp only [key, reader, Name] at eq <;> omega)

-- 若把同一个句柄本身当作读者名，逆查只能恢复一个来源。
theorem single_source {rs : Rows} (wf : WellFormed rs)
    (a : h ∈ readers rs x) (b : h ∈ readers rs k) : x = k :=
  Option.some.inj (((wf.inverse x h).mp a).symm.trans ((wf.inverse k h).mp b))

theorem clear_iff : free (rows xs) (key s) = true ↔ ¬ ∃ j, (j,s) ∈ xs := by
  simp only [free, owner, Option.isNone_none, Bool.true_and, Owner.SharedRows.row]
  induction xs with
  | nil => simp [rows, readers]
  | cons e rest ih =>
    obtain ⟨j,t⟩ := e
    have eq : key t = key s ↔ t = s := by
      cases s <;> cases t <;> simp [key, Name] <;> omega
    rw [rows, Owner.SharedRows.readers_add]
    by_cases same : t = s
    · simp [same]
    · simp [eq, same, Ne.symm same, ih]

theorem local_free (xs : Links) (x : Nat) :
    free (rows xs) (key (.localSlot x)) = !busy xs x := by
  apply Bool.eq_iff_iff.mpr
  simp [clear_iff, ← Bool.not_eq_true, busy_iff]

theorem after_move (xs : Links) (h k : Nat) : rows (transfer xs h k) = rows xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    unfold transfer at *
    simp only [List.map_cons, rows, List.length_map, ih]

theorem after_wait :
    free (rows (retire xs h)) (key s) = true ↔ ∀ j, (j,s) ∈ xs → j = h := by
  simp only [clear_iff, retire_iff]
  grind

-- 用任务号分组时，同一号码可以出现在多行。保留这层对应就能逐行更新。
def holders (xs : Links) (s : Source) :=
  xs.filterMap fun (j,t) => if t = s then some j else none

theorem member : h ∈ holders xs s ↔ (h,s) ∈ xs := by
  simp [holders, List.mem_filterMap, Prod.exists]
  grind

theorem holders_clear : free (rows xs) (key s) = true ↔ holders xs s = [] := by
  simp [clear_iff, List.eq_nil_iff_forall_not_mem, member]

theorem move_row (xs : Links) (s : Source) (h k : Nat) :
    holders (transfer xs h k) s = (holders xs s).map (fun j => if j == h then k else j) := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨j,t⟩ := e
    unfold holders transfer at *
    by_cases same : t = s <;> simp [same] at ih ⊢ <;> exact ih

theorem wait_row (xs : Links) (s : Source) (h : Nat) :
    holders (retire xs h) s = (holders xs s).filter (· != h) := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨j,t⟩ := e
    unfold holders retire at *
    by_cases same : t = s <;> by_cases done : j = h <;> simp [same, done] at ih ⊢ <;> exact ih

-- 假定 h 是已完成同步的任务句柄。先验证它自己未被借读，再用普通 F 清理绑定。
-- 等待完成是调度或平台提供的前提，不能靠删除读者来制造同步。
theorem after_sync {env : Owner.Env} {t : Table} {slot : Slot}
    (own : Owner.OwnOK env t) (bound : Backed env xs) (handle : env h = some slot)
    (ready : free (rows xs) (key (.localSlot h)) = true) :
    Owner.resolve env (.free h) = some (put env h none, [.use (.slot slot) .free]) ∧
    Owner.OwnOK (put env h none) (t.applyAt slot .free) ∧
    Backed (put env h none) (retire xs h) ∧
    Owner.resolve (put env h none) (.free h) = none := by
  have resolved : Owner.resolve env (.free h) =
      some (put env h none, [.use (.slot slot) .free]) := by simp [Owner.resolve, handle]
  have live := (own.cover slot).mpr ⟨h,handle⟩
  have idle : busy xs h = false := by simpa [local_free] using ready
  exact ⟨resolved, Owner.resolve_preserves own resolved
    (by simp [execute, Table.step, Table.lookup, live]),
    wait_preserves bound idle, by simp [Owner.resolve, put]⟩

open L1.TaskScope in
theorem after_schedule (pass : emit parent child 0 [] script = some plan)
    (path : Path plan actions tag)
    (started : ∀ e ∈ xs, e.1 ∈ (starts actions).map Entry.id) :
    rows (settle xs (waits actions)) = [] := by
  rw [drained_after_schedule pass path xs started]
  rfl

end SHITalgebra.TaskRows
