import Accord.Proof.TaskSlots

/-! 子帧与调用者共用物理堆，子帧未必能看到每个槽。对没有名字的活槽
    反向追溯，允许继承不可见的槽，但不允许凭空丢掉最后一个名字。 -/
namespace Accord.Run.Physical
open SHITalgebra

def Hidden (f : Frame) (s : Nat) :=
  (f.heap.data s).isSome ∧ ∀ i, f.env i ≠ some s

def Guard (f : Frame) : Owner.Instr → Prop
  | .free x | .write x _ => f.env x ≠ some 0
  | _ => True

def Guarded (f : Frame) : Op → Prop
  | .mem i _ => Guard f i
  | _ => True

/-- 保留 0 号槽的载荷和世代只对已有服务且不写该槽的步骤作要求。 -/
structure Covers (f g : Frame) (guarded : Prop := True) : Prop where
  hidden : ∀ ⦃s⦄, Hidden g s → Hidden f s
  jobs : Tasks f → Tasks g
  root : guarded → (f.heap.data 0).isSome →
    g.heap.data 0 = f.heap.data 0 ∧ g.heap.epoch 0 = f.heap.epoch 0

namespace Covers

variable {f g r : Frame} {x y s : Nat} {p q : Prop}

theorem same (names : g.env = f.env) (data : g.heap.data = f.heap.data)
    (epochs : g.heap.epoch = f.heap.epoch) (tasks : g.pending = f.pending) : Covers f g p := by
  constructor
  · simp [Hidden,names,data]
  · exact fun h => h.same data tasks
  simp [data,epochs]

theorem trans (h : Covers f g p) (k : Covers g r p) : Covers f r p := by
  refine ⟨fun _ later => h.hidden (k.hidden later),k.jobs ∘ h.jobs,?_⟩
  intro allow live
  obtain ⟨payload,birth⟩ := h.root allow live
  obtain ⟨last,age⟩ := k.root allow (by rw [payload]; exact live)
  exact ⟨last.trans payload,age.trans birth⟩

theorem restrict (h : Covers f g p) (subset : q → p) : Covers f g q :=
  ⟨h.hidden,h.jobs,fun y => h.root (subset y)⟩

theorem install {v} (blank : f.env x = none) (fresh : f.heap.data s = none)
    (names : g.env = put f.env x (some s)) (data : g.heap.data = put f.heap.data s (some v))
    (epochs : g.heap.epoch = f.heap.epoch) (tasks : g.pending = f.pending) : Covers f g p := by
  constructor
  · intro t invisible
    have ne : t ≠ s := by
      rintro rfl
      exact invisible.2 x (by simp [names,put])
    refine ⟨by simpa [data,put,ne] using invisible.1,?_⟩
    intro i
    by_cases eq : i = x
    · simp [eq,blank]
    simpa [names,put,eq] using invisible.2 i
  · exact fun h => h.update data tasks
  intro _ live
  have ne : 0 ≠ s := by rintro rfl; rw [fresh] at live; contradiction
  simp [data,put,ne,epochs]

theorem remove (atX : f.env x = some s) (away : p → 0 ≠ s)
    (names : g.env = put f.env x none) (data : g.heap.data = put f.heap.data s none)
    (epochs : ∀ i, i ≠ s → g.heap.epoch i = f.heap.epoch i) (tasks : g.pending = f.pending)
    (clear : Tasks.Clear f s) : Covers f g p := by
  constructor
  · intro t invisible
    have ne : t ≠ s := by
      rintro rfl
      have live := invisible.1
      simp [data,put] at live
    refine ⟨by simpa [data,put,ne] using invisible.1,?_⟩
    intro i
    by_cases eq : i = x
    · simp [eq,atX,Ne.symm ne]
    simpa [names,put,eq] using invisible.2 i
  · exact fun h => h.remove clear data tasks
  intro allowed _
  exact ⟨by simp [data,put,away allowed],epochs _ (away allowed)⟩

theorem update {v} (atX : f.env x = some s) (away : p → 0 ≠ s)
    (names : g.env = f.env) (data : g.heap.data = put f.heap.data s (some v))
    (epochs : g.heap.epoch = f.heap.epoch) (tasks : g.pending = f.pending) : Covers f g p := by
  constructor
  · intro t invisible
    have ne : t ≠ s := by
      rintro rfl
      exact invisible.2 x (names ▸ atX)
    exact ⟨by simpa [data,put,ne] using invisible.1,by rw [←names]; exact invisible.2⟩
  · exact fun h => h.update data tasks
  intro allow _
  simp [data,put,away allow,epochs]

theorem transfer (names : g.env = Owner.transfer f.env x y) (data : g.heap.data = f.heap.data)
    (epochs : g.heap.epoch = f.heap.epoch) (tasks : g.pending = f.pending) : Covers f g p := by
  constructor
  · intro t invisible
    refine ⟨by rw [←data]; exact invisible.1,?_⟩
    intro i
    by_cases ix : i = x
    · subst i
      by_cases eq : y = x <;> simpa [names,Owner.transfer,Owner.swap,eq] using invisible.2 y
    by_cases iy : i = y
    · subst i
      simpa [names,Owner.transfer,Owner.swap,Ne.symm ix] using invisible.2 x
    simpa [names,Owner.transfer,Owner.swap,ix,iy] using invisible.2 i
  · exact fun h => h.same data tasks
  simp [data,epochs]

end Covers
end Accord.Run.Physical
