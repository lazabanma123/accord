import SHITalgebra.Derived.L1.L1TaskScope

/-! 同一缓冲区可同时被多个任务读。边的左端是持有等待义务的绑定，
右端是本帧的资源或由任务形参带入的外部依赖。无须对运行时指针计数。 -/
namespace SHITalgebra.TaskLoans

inductive Source where
  | localSlot (id : Nat)
  | inherited (param : Nat)
  deriving Inhabited, DecidableEq, Repr

abbrev Links := List (Nat × Source)

def busy (xs : Links) (x : Nat) := xs.any (·.2 == .localSlot x)

def retire (xs : Links) (h : Nat) := xs.filter (·.1 != h)

def transfer (xs : Links) (h k : Nat) : Links :=
  xs.map fun (i,s) => (if i == h then k else i,s)

theorem busy_iff : busy xs x = true ↔ ∃ h, (h, Source.localSlot x) ∈ xs := by
  simp [busy, List.any_eq_true]

theorem transfer_busy (xs : Links) (h k x : Nat) :
    busy (transfer xs h k) x = busy xs x := by
  simp [busy, transfer, List.any_map, Function.comp_def]

theorem transfer_return (xs : Links) (h k : Nat) (s : Source)
    (owned : (h,s) ∈ xs) : (k,s) ∈ transfer xs h k :=
  List.mem_map.mpr ⟨(h,s),owned,by simp⟩

theorem retire_iff : (k,s) ∈ retire xs h ↔ (k,s) ∈ xs ∧ k ≠ h := by
  simp [retire]

theorem writable_after_wait :
    busy (retire xs h) x = false ↔ ∀ k, (k, Source.localSlot x) ∈ xs → k = h := by
  rw [← Bool.not_eq_true, busy_iff]
  simp [retire_iff]

theorem sibling_still_busy (other : k ≠ h) (live : (k, Source.localSlot x) ∈ xs) :
    busy (retire xs h) x = true :=
  busy_iff.mpr ⟨k, retire_iff.mpr ⟨live, other⟩⟩

-- 对于已实化的边，持有者 Move 不改变根绑定及其活槽。
def Backed (env : Owner.Env) (xs : Links) :=
  ∀ h src, (h,src) ∈ xs →
    (env h).isSome ∧ ∀ x, src = .localSlot x → (env x).isSome

theorem move_preserves {env : Owner.Env} {t : Table} {h k : Nat} {xs : Links}
    (own : Owner.OwnOK env t) (bound : Backed env xs)
    (fromSlot : env h = some z) (fresh : env k = none) (free : busy xs h = false) :
    Owner.OwnOK (Owner.transfer env h k) t ∧
    Backed (Owner.transfer env h k) (transfer xs h k) := by
  obtain ⟨_,ok,_,dst,same⟩ := Owner.move_spec own fromSlot fresh
  refine ⟨ok,?_⟩
  intro a src edge
  obtain ⟨⟨b,s⟩,hit,e⟩ := List.mem_map.mp edge
  simp at e
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨live,root⟩ := bound b s hit
  constructor
  · split
    · simp [dst]
    · rename_i ne
      have bk : b ≠ k := by rintro rfl; simp [fresh] at live
      rwa [same b ne bk]
  · rintro x rfl
    have val := root x rfl
    have xk : x ≠ k := by rintro rfl; simp [fresh] at val
    have xh : x ≠ h := by
      rintro rfl
      have := (busy_iff (xs := xs) (x := x)).mpr ⟨b,hit⟩
      simp [free] at this
    rwa [same x xh xk]

theorem wait_preserves {env : Owner.Env} {xs : Links}
    (bound : Backed env xs) (free : busy xs h = false) :
    Backed (put env h none) (retire xs h) := by
  intro k src edge
  obtain ⟨hit,ne⟩ := retire_iff.mp edge
  obtain ⟨live,root⟩ := bound k src hit
  constructor
  · simpa [put, ne] using live
  · rintro x rfl
    have xh : x ≠ h := by
      rintro rfl
      have := (busy_iff (xs := xs) (x := x)).mpr ⟨k,hit⟩
      simp [free] at this
    simpa [put, xh] using root x rfl

-- 将每个任务的源绑定附加到已有的调度。不同任务可以映到同一来源。
open L1.TaskScope
def settle (xs : Links) (js : List Entry) :=
  js.foldl (fun rest j => retire rest j.id) xs

theorem settle_iff (js : List Entry) (xs : Links) :
    (k,s) ∈ settle xs js ↔ (k,s) ∈ xs ∧ k ∉ js.map Entry.id := by
  induction js generalizing xs with
  | nil => simp [settle]
  | cons j js ih =>
    change (k,s) ∈ settle (retire xs j.id) js ↔ _
    simp [ih, retire_iff, and_assoc]

theorem drained_after_schedule (pass : emit parent child 0 [] script = some plan)
    (path : Path plan actions tag) (xs : Links)
    (started : ∀ e ∈ xs, e.1 ∈ (starts actions).map Entry.id) :
    settle xs (waits actions) = [] := by
  have perm := ((exactly_once pass path).1.map Entry.id)
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k,s⟩ hit
  obtain ⟨src,miss⟩ := (settle_iff _ _).mp hit
  exact miss (perm.mem_iff.mp (started _ src))

end SHITalgebra.TaskLoans
