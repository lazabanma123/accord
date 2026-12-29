import SHITalgebra.Core.Base.Soundness

namespace SHITalgebra

-- E(input, output) 包含从 input 正常结束于 output 的所有片段。
def Fragment (input : Table) (ops : List Op) (output : Table) : Prop :=
  execute Table.step input ops = some output

def Closed (ops : List Op) : Prop := Fragment {} ops {}

theorem execute_append {α : Type} (step : α → Op → Option α)
    (initial : α) (a b : List Op) :
    execute step initial (a ++ b) =
      (execute step initial a).bind fun mid => execute step mid b := by
  induction a generalizing initial with
  | nil => rfl
  | cons op rest ih =>
    rw [List.cons_append, execute, execute]
    cases step initial op with
    | none => rfl
    | some next => exact ih next

theorem fragment_append_iff {i o : Table} {a b : List Op} :
    Fragment i (a ++ b) o ↔ ∃ m, Fragment i a m ∧ Fragment m b o := by
  unfold Fragment
  rw [execute_append]
  cases execute Table.step i a <;> simp

theorem compose {i m o : Table} {a b : List Op}
    (ha : Fragment i a m) (hb : Fragment m b o) : Fragment i (a ++ b) o :=
  fragment_append_iff.mpr ⟨m, ha, hb⟩

theorem closed_append {a b : List Op} (ha : Closed a) (hb : Closed b) :
    Closed (a ++ b) := compose ha hb

-- 同一资源表既是入口又是出口时，任意有限次重复仍满足该契约。
theorem repeat_fragment {i : Table} {body : List Op} (hb : Fragment i body i) (n : Nat) :
    Fragment i (List.replicate n body).flatten i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact compose hb ih

-- 串接时运行时堆不会清零。先前的世代号、失效别名和读出的值都可以保留。
theorem fragment_sound {h : Heap} {ops : List Op} {out : Table}
    (ok : NoFuture h) (typed : Fragment (project h) ops out) :
    ∃ last, execute Heap.step h ops = some last ∧ project last = out ∧ NoFuture last := by
  unfold Fragment at typed
  obtain ⟨sim, preserve⟩ := simulation ops h ok
  rw [sim] at typed
  obtain ⟨last, ran, proj⟩ := Option.map_eq_some_iff.mp typed
  exact ⟨last, ran, proj, preserve last ran⟩

theorem closed_sound {ops : List Op} (ok : Closed ops) :
    ∃ last, run ops = some last ∧ ∀ s, last.data s = none := by
  obtain ⟨last, ran, proj, _⟩ := fragment_sound (h := {}) (by intro a s g found; cases found) ok
  refine ⟨last, ran, fun s => ?_⟩
  have empty := congrArg (fun t => t.live s) proj
  simpa [project] using empty

end SHITalgebra
