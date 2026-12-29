import SHITalgebra.Core.Control.Join
import SHITalgebra.Derived.Data.Retry

/-! 整槽检查只观察接受与拒绝。分别用槽位指令和所有者指令区分当前绑定。 -/
namespace SHITalgebra.Owner.Observation

variable {t u : Table} {e : Env} {s : Slot}

-- 只需知道在每个活槽上是否命中，就能复原一个指向活槽的部分映射。
private theorem targets {a b : Option Slot}
    (left : ∀ r, a = some r → t.live r = true)
    (right : ∀ r, b = some r → t.live r = true)
    (agree : ∀ r, t.live r = true → (a = some r ↔ b = some r)) : a = b := by
  cases a with
  | some r => exact ((agree r (left r rfl)).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some r => exact (agree r (right r rfl)).mpr rfl

-- s 已占用，只有刚才释放的恰好是 s，才能立即在 s 上重新创建。
theorem alias_probe (live : t.live s = true) (a : Alias) :
    (execute Table.step t [.use (.ref a) .free, .create s 0]).isSome = true ↔
      t.refs a = some s := by
  cases hit : t.refs a with
  | none => simp [execute, Table.step, Table.lookup, hit]
  | some r =>
    by_cases eq : s = r
    · subst r
      simp [execute, Table.step, Table.lookup, hit, live, Table.applyAt, put]
    · cases hr : t.live r <;>
        simp [execute, Table.step, Table.lookup, hit, hr, Table.applyAt, put, eq, live, Ne.symm eq]

theorem owner_probe (live : t.live s = true) (x : Name) :
    (evalWith Table.step e t [.free x, .create x s 0]).isSome = true ↔
      e x = some s := by
  cases hit : e x with
  | none => simp [evalWith, lower, resolve, hit]
  | some r =>
    by_cases eq : s = r
    · subst r
      simp [evalWith, lower, resolve, hit, put, execute, Table.step, Table.lookup, live, Table.applyAt]
    · cases hr : t.live r <;>
        simp [evalWith, lower, resolve, hit, put, execute, Table.step, Table.lookup, hr,
          Table.applyAt, eq, live, Ne.symm eq]

theorem table_eq (left : Retry.LiveRefs t) (right : Retry.LiveRefs u)
    (agree : ∀ ops : List Op, ops.length ≤ 2 →
      (execute Table.step t ops).isSome = (execute Table.step u ops).isSome) : t = u := by
  have live : t.live = u.live := by
    funext r
    have test := agree [.use (.slot r) .read] (by simp)
    cases ht : t.live r <;> cases hu : u.live r <;>
      simp [execute, Table.step, Table.lookup, ht, hu] at test ⊢
  have refs : t.refs = u.refs := by
    funext a
    refine targets (t := t) (left a) (fun r h => by rw [live]; exact right a r h) ?_
    intro r hr
    rw [← alias_probe hr, ← alias_probe (show u.live r = true by rw [← live, hr]),
      agree _ (by simp)]
  exact (Table.mk.injEq ..).mpr ⟨live, refs⟩

-- 参考堆的资源投影相同，当且仅当所有有限槽位后缀的接受结果相同。
theorem project_iff {h k : Heap} (lh : NoFuture h) (rh : NoFuture k)
    (left : Retry.LiveRefs (project h)) (right : Retry.LiveRefs (project k)) :
    project h = project k ↔ ∀ ops : List Op,
      (execute Heap.step h ops).isSome = (execute Heap.step k ops).isSome := by
  have sim (b : Heap) (ok : NoFuture b) (ops : List Op) :
      (execute Table.step (project b) ops).isSome = (execute Heap.step b ops).isSome := by
    simp [(simulation ops b ok).1]
  constructor
  · intro eq ops
    rw [← sim h lh ops, ← sim k rh ops, eq]
  · intro agree
    apply table_eq left right
    intro ops _
    rw [sim h lh ops, sim k rh ops, agree]

-- 只投影整槽所有者指令。读写要求有绑定，但不改变映射。
def Step (e : Env) (i : Instr) (out : Env) : Prop :=
  match i with
  | .create x s _ => e x = none ∧ (∀ y, e y ≠ some s) ∧ put e x (some s) = out
  | .free x => (e x).isSome ∧ put e x none = out
  | .move x y => (e x).isSome ∧ e y = none ∧ transfer e x y = out
  | .read x | .write x _ => (e x).isSome ∧ e = out

def Path (e : Env) : List Instr → Env → Prop
  | [], out => e = out
  | i :: rest, out => ∃ mid, Step e i mid ∧ Path mid rest out

variable {out : Env}

theorem step_iff (ok : OwnOK e t) (i : Instr) :
    Step e i out ↔ ∃ u, evalWith Table.step e t [i] = some (out, u) := by
  cases i with
  | create x s n =>
    rw [Step, ← ok.vacant_iff]
    cases hx : e x <;> cases hs : t.live s <;>
      simp [hx, hs, evalWith, lower, resolve, execute, Table.step]
  | move x y =>
    cases hx : e x <;> cases hy : e y <;>
      simp [Step, hx, hy, evalWith, lower, resolve, execute]
  | free x | read x | write x _ =>
    cases hx : e x with
    | none => simp [Step, hx, evalWith, lower, resolve]
    | some s =>
      have live := (ok.cover s).mpr ⟨x, hx⟩
      simp [Step, hx, evalWith, lower, resolve, execute, Table.step, Table.lookup, live]

theorem path_iff (ok : OwnOK e t) (code : List Instr) :
    Path e code out ↔ ∃ u, evalWith Table.step e t code = some (out, u) := by
  induction code generalizing e t with
  | nil => simp [Path, evalWith, lower, execute]
  | cons i rest ih =>
    rw [Path, show i :: rest = [i] ++ rest from rfl, eval_append]
    constructor
    · rintro ⟨mid, step, tail⟩
      obtain ⟨v, first⟩ := (step_iff ok i).mp step
      simpa [first] using (ih (ok.after_eval first)).mp tail
    · rintro ⟨u, ran⟩
      obtain ⟨⟨mid, v⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      exact ⟨mid, (step_iff ok i).mpr ⟨v, first⟩, (ih (ok.after_eval first)).mpr ⟨u, tail⟩⟩

-- 由映射路径直接获得参考堆上的成功执行和出口所有权。
theorem path_sound {h : Heap} {code : List Instr} (safe : NoFuture h)
    (ok : OwnOK e (project h)) (path : Path e code out) :
    ∃ last, evalWith Heap.step e h code = some (out, last) ∧
      OwnOK out (project last) ∧ NoFuture last := by
  obtain ⟨_, pass⟩ := (path_iff ok code).mp path
  obtain ⟨valid, last, ran, rfl, wf⟩ := sound safe ok pass
  exact ⟨last, ran, valid, wf⟩

-- 指定名字 x。若槽空闲，总能直接创建或先释放 x 再创建。
-- 若槽已占用，只有它的唯一所有者能通过第二种测试。
private theorem vacant_probe (ok : OwnOK e t) (r : Slot) :
    t.live r = false ↔ ∀ x,
      (evalWith Table.step e t [.create x r 0]).isSome = true ∨
      (evalWith Table.step e t [.free x, .create x r 0]).isSome = true := by
  constructor
  · intro vacant x
    cases hx : e x with
    | none => exact .inl ((ok.create_iff x r 0).mpr ⟨hx, (ok.vacant_iff r).mp vacant⟩)
    | some s =>
      have live := (ok.cover s).mpr ⟨x, hx⟩
      have ne : r ≠ s := by grind
      right
      simp [evalWith, lower, resolve, hx, put, execute, Table.step, Table.lookup, Table.applyAt,
        live, ne, vacant]
  · intro all
    cases live : t.live r with
    | false => rfl
    | true =>
      have hit (x : Name) : e x = some r := by
        apply (owner_probe live x).mp
        apply (all x).resolve_left
        intro accepted
        have absent := ((ok.create_iff x r 0).mp accepted).2
        exact Bool.noConfusion (live.symm.trans ((ok.vacant_iff r).mpr absent))
      exact absurd (ok.unique (hit 0) (hit 1)) (by decide)

-- 只观察名字指令，不读取底层别名表。两条指令足以区分任意不同的所有者环境。
theorem env_eq {b : Env} (left : OwnOK e t) (right : OwnOK b u)
    (agree : ∀ code : List Instr, code.length ≤ 2 →
      (evalWith Table.step e t code).isSome = (evalWith Table.step b u code).isSome) :
    e = b := by
  have live : t.live = u.live := by
    funext r
    have eq : t.live r = false ↔ u.live r = false := by
      rw [vacant_probe left, vacant_probe right]
      apply forall_congr'
      intro x
      rw [agree [.create x r 0] (by simp), agree [.free x, .create x r 0] (by simp)]
    cases h : t.live r <;> cases k : u.live r <;> simp [h, k] at eq ⊢
  funext x
  refine targets (t := t) (fun r h => (left.cover r).mpr ⟨x, h⟩)
    (fun r h => by rw [live]; exact (right.cover r).mpr ⟨x, h⟩) ?_
  intro r hr
  rw [← owner_probe hr, ← owner_probe (show u.live r = true by rw [← live, hr]),
    agree _ (by simp)]

theorem env_iff {b : Env} (left : OwnOK e t) (right : OwnOK b u) :
    e = b ↔ ∀ code : List Instr,
      (evalWith Table.step e t code).isSome = (evalWith Table.step b u code).isSome := by
  constructor
  · rintro rfl code
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isSome_iff_exists, Prod.exists]
    exact exists_congr fun _ => (path_iff left code).symm.trans (path_iff right code)
  · exact fun eq => env_eq left right (fun code _ => eq code)

-- 名字指令看不到别名。两种指令各自比较，不允许拼接后绕过所有权检查。
variable {aliases : List Alias} {f g : Frame aliases}

theorem state_iff (left : Retry.LiveRefs f.table) (right : Retry.LiveRefs g.table) :
    (f.env = g.env ∧ f.table.refs = g.table.refs) ↔
    (∀ ops : List Op, ops.length ≤ 2 →
      (execute Table.step f.table ops).isSome = (execute Table.step g.table ops).isSome) ∧
    (∀ code : List Instr, code.length ≤ 2 →
      (evalWith Table.step f.env f.table code).isSome =
      (evalWith Table.step g.env g.table code).isSome) := by
  constructor
  · rintro ⟨names, refs⟩
    have same := Frame.same_frame names (fun _ _ => by rw [refs])
    rw [same]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rintro ⟨slots, names⟩
  exact ⟨env_eq f.owns g.owns names, congrArg Table.refs (table_eq left right slots)⟩

end SHITalgebra.Owner.Observation
