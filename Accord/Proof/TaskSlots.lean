import Accord.Proof.FrameState

/-! 等待表按物理槽记录，移交名字不会使悬而未决的任务失效。
    这里同时跟踪任务本身和它可能借用的输入。 -/
namespace Accord.Run.Physical
open SHITalgebra

def Tasks (f : Frame) : Prop :=
  ∀ ⦃k dep⦄, (k,dep) ∈ f.pending → ∀ ⦃s⦄, s = k ∨ dep = some s → (f.heap.data s).isSome

namespace Tasks

variable {f g : Frame} {s x : Nat}

theorem same (h : Tasks f) (data : g.heap.data = f.heap.data) (jobs : g.pending = f.pending) :
    Tasks g := by
  unfold Tasks
  rw [data,jobs]
  exact h

theorem update (h : Tasks f) {v} (data : g.heap.data = put f.heap.data s (some v))
    (jobs : g.pending = f.pending) : Tasks g := by
  intro k dep member t endpoint
  rw [data]
  rw [jobs] at member
  by_cases eq : t = s
  · simp [put,eq]
  simpa [put,eq] using h member endpoint

def Clear (f : Frame) (s : Nat) := f.pending.any (fun (k,b) => k == s || b == some s) = false

theorem remove (h : Tasks f) (clear : Clear f s)
    (data : g.heap.data = put f.heap.data s none) (jobs : g.pending = f.pending) : Tasks g := by
  intro k dep member t endpoint
  rw [data]
  rw [jobs] at member
  have ne : t ≠ s := by
    rintro rfl
    have no := List.any_eq_false.mp clear (k,dep) member
    rcases endpoint with rfl | rfl <;> simp at no
  simpa [put,ne] using h member endpoint

private theorem bound {α β : Type} (a : α) (k : α → Check β) :
    (Except.ok a >>= k) = k a := rfl

theorem clear {label} (ok : memory f (.free x) label = .ok g)
    (active : f.vacant.contains x ≠ true) (atX : f.env x = some s)
    (live : (f.heap.data s).isSome) : Clear f s := by
  by_cases idle : f.pending = []
  · simp [Clear,idle]
  have hit : liveSlot f x = .ok s := by simp [liveSlot,atX,live]; rfl
  have available : f.pending.any (·.2 == some s) = false ∧ f.pending.lookup s = none := by
    have busy : f.pending.isEmpty = false := by simpa using idle
    cases readers : f.pending.any (·.2 == some s) <;> cases task : f.pending.lookup s <;>
      first | exact ⟨rfl,rfl⟩
            | (simp only [memory,active,busy,hit,bound,readers,task,↓reduceIte,Option.isSome,
                 Bool.not_false,Bool.true_and,Bool.false_eq_true] at ok; contradiction)
  apply List.any_eq_false.mpr
  rintro ⟨k,d⟩ mem
  have a := List.lookup_eq_none_iff.mp available.2 (k,d) mem
  have b := List.any_eq_false.mp available.1 (k,d) mem
  simp at a b
  simp [Ne.symm a,b]

theorem start {src} (ok : launch f x src = .ok g) (h : Tasks f) : Tasks g := by
  unfold launch at ok
  obtain ⟨key,found,rest⟩ := bind_ok ok
  obtain ⟨dep,get,done⟩ := bind_ok rest
  split at done
  · contradiction
  cases done
  intro k d mem s active
  rcases List.mem_cons.mp mem with eq|old
  · cases eq
    rcases active with rfl|rfl
    · exact (live_ok found).2
    cases src with
    | none => cases get
    | some y =>
      unfold Option.mapM at get
      obtain ⟨_,read,saved⟩ := bind_ok get
      cases saved
      exact (live_ok read).2
  exact h old active

theorem join {id} (ok : waitTask f id = .ok g) (h : Tasks f) : Tasks g := by
  simp only [waitTask] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals
    cases rest
    intro k d mem s use
    exact h (List.mem_filter.mp mem).1 use

end Tasks
end Accord.Run.Physical
