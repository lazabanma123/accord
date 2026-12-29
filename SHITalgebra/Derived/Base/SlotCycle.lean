import SHITalgebra.Derived.Base.Revocation
import SHITalgebra.Derived.Data.Retry

/-! 整槽创建与释放。比较完整参考堆、资源投影和后续指令的接受性。 -/
namespace SHITalgebra.Owner.SlotCycle

variable {e : Env} {h : Heap} {x : Name} {s : Slot} {v : Nat}

-- 只推进指定槽的世代。旧别名记录仍在原处。
def next (h : Heap) (s : Slot) : Heap :=
  {h with epoch := put h.epoch s (h.epoch s + 1)}

theorem next_ne (h : Heap) (s : Slot) : next h s ≠ h := by
  intro eq
  have bad := congrArg (fun k : Heap => k.epoch s) eq
  simp [next, put] at bad

private theorem restore {α : Type} {f : Nat → α} {i : Nat} {a : α}
    (prev : f i = a) (b : α) : put (put f i b) i a = f := by
  funext j
  by_cases eq : j = i <;> simp [put, eq, prev]

theorem create_free (fresh : e x = none) (vacant : h.data s = none) (v : Nat) :
    evalWith Heap.step e h [.create x s v, .free x] = some (e, next h s) := by
  have found : put e x (some s) x = some s := by simp [put]
  have data : put h.data s (some v) s = some v := by simp [put]
  simp [evalWith, lower, resolve, fresh, found, execute, Heap.step, Heap.lookup,
    vacant, data, Heap.applyAt, restore fresh, restore vacant, next]

-- 反向顺序只考虑在原槽重建同一个值，以隔离世代对别名的影响。
theorem free_create (bound : e x = some s) (live : h.data s = some v) :
    evalWith Heap.step e h [.free x, .create x s v] = some (e, next h s) := by
  have gone : put e x none x = none := by simp [put]
  have vacant : put h.data s none s = none := by simp [put]
  simp [evalWith, lower, resolve, bound, gone, execute, Heap.step, Heap.lookup,
    live, vacant, Heap.applyAt, restore bound, restore live, next]

theorem project_iff (wf : NoFuture h) :
    project (next h s) = project h ↔ ∀ a, h.lookup (.ref a) ≠ some s := by
  have cleared (a : Alias) : (project (next h s)).refs a =
      (if h.lookup (.ref a) = some s then none else h.lookup (.ref a)) :=
    invalidate h wf s 0 a
  constructor
  · intro same a hit
    have eq := cleared a
    rw [same, ite_eq_left hit] at eq
    cases hit.symm.trans eq
  · intro absent
    have same : (project (next h s)).refs = (project h).refs := by
      funext a
      rw [cleared, ite_eq_right (absent a)]
      rfl
    exact (Table.mk.injEq ..).mpr ⟨rfl, same⟩

-- 对从空堆成功执行到的入口，空槽不会有仍能解析的别名。
theorem vacant_future {pre : List Op} (ran : SHITalgebra.run pre = some h)
    (vacant : h.data s = none) (suffix : List Op) :
    (execute Heap.step (next h s) suffix).map project =
      (execute Heap.step h suffix).map project := by
  obtain ⟨sim, safe⟩ := simulation pre {} (by intro a r g found; cases found)
  have wf := safe h ran
  have valid : Retry.LiveRefs (project h) :=
    Retry.live_reachable (ops := pre) (sim.trans (congrArg (Option.map project) ran))
  have same : project (next h s) = project h := by
    apply (project_iff wf).mpr
    intro a hit
    have live := valid a s hit
    simp [project, vacant] at live
  have safeNext : NoFuture (next h s) := noFuture_apply h wf s 0 .free
  exact Revocation.same_future safeNext wf same suffix

end SHITalgebra.Owner.SlotCycle
