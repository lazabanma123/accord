import SHITalgebra.Core.Owner.Binding
import SHITalgebra.Core.Borrow.Borrow

/-! 一次替换引入一个小作用域。外层目标名在块内重新取得绑定，
但不属于临时名字清单。此处只处理没有子资源和外部析构的独立槽。 -/
namespace SHITalgebra.Owner.Replacement

structure Site where
  target : Name
  newName : Name
  oldName : Name

-- 新值构造成功才交接。最后一次 move 的目标是已有的外层名字。
def prepare (a : Site) (dst : Slot) (n : Nat) : List Instr :=
  [.create a.newName dst n, .move a.target a.oldName]

def body (a : Site) (dst : Slot) (n : Nat) : List Instr :=
  prepare a dst n ++ [.move a.newName a.target]

def emit (a : Site) (loans : Borrow.Loans) (active : List Slot) (env : Env)
    (t : Table) (dst : Slot) (n : Nat) : Option (List Instr) := do
  let src ← env a.target
  guard (loans.available a.target && loans.available a.newName && loans.available a.oldName)
  guard (src ∉ active ∧ dst ∉ active ∧ t.live src = true ∧ t.live dst = false)
  withCleanup env (body a dst n) (bindings (prepare a dst n))

variable {a : Site} {env : Env} {src dst n : Nat} {h : Heap} {t : Table}
  {loans : Borrow.Loans} {active : List Slot} {code : List Instr}

theorem blocked (bound : env a.target = some src)
    (held : loans.available a.target = false ∨ src ∈ active) :
    emit a loans active env t dst n = none := by
  rcases held with frozen | protectedSlot <;>
    simp [emit, *, guard, failure]

-- 临时名的空闲性由原有 resolve 检查。不能用同一个名字充当两份责任。
theorem lowered (bound : env a.target = some src)
    (pass : emit a loans active env t dst n = some code) :
    t.live src = true ∧ t.live dst = false ∧
    code = body a dst n ++ [.free a.oldName] ∧
    lower env code = some (put env a.target (some dst),
      [.create dst n, .use (.slot src) .free]) := by
  by_cases gates : (loans.available a.target && loans.available a.newName &&
      loans.available a.oldName) = true
  case neg => simp [emit, bound, gates, guard, failure] at pass
  by_cases ready : src ∉ active ∧ dst ∉ active ∧ t.live src = true ∧ t.live dst = false
  case neg => simp [emit, bound, gates, ready, guard, failure] at pass
  simp only [emit, bound, gates, guard, ready, ↓reduceIte, pure_bind] at pass
  have vacant : env a.newName = none := by
    cases hnew : env a.newName with
    | none => rfl
    | some s => simp [withCleanup, body, prepare, lower, resolve, hnew] at pass
  have target : a.target ≠ a.newName := by
    intro eq; simp [eq, vacant] at bound
  have old : a.oldName ≠ a.newName := by
    intro eq
    simp [withCleanup, body, prepare, lower, resolve, eq, vacant, put, target, bound] at pass
  have emptyOld : env a.oldName = none := by
    cases ho : env a.oldName with
    | none => rfl
    | some s =>
      simp [withCleanup, body, prepare, lower, resolve, vacant, put, target, bound, old, ho] at pass
  have dest : a.target ≠ a.oldName := by
    intro eq; simp [eq, emptyOld] at bound
  let mid := transfer (transfer (put env a.newName (some dst)) a.target a.oldName)
    a.newName a.target
  have staged : lower env (body a dst n) = some (mid, [.create dst n]) := by
    simp [body, prepare, lower, resolve, vacant, put, target, bound, old, emptyOld,
      transfer, swap, Ne.symm target, Ne.symm old, mid]
  have saved : mid a.oldName = some src := by
    simp [mid, transfer, swap, put, old, Ne.symm dest, target, bound]
  have moved : mid a.newName = none := by
    simp [mid, transfer, swap, put, old, emptyOld]
  have exit : put mid a.oldName none = put env a.target (some dst) := by
    funext z
    by_cases zo : z = a.oldName
    · simp [put, zo, Ne.symm dest, emptyOld]
    by_cases zn : z = a.newName
    · simp [put, zn, Ne.symm old, Ne.symm target, moved, vacant]
    by_cases zt : z = a.target
    · simp [put, zt, dest, mid, transfer, swap, target, Ne.symm target, Ne.symm old]
    simp [put, mid, transfer, swap, zo, zn, zt]
  have shape : body a dst n ++ [.free a.oldName] = code := by
    simpa [withCleanup, staged, prepare, bindings, cleanup, moved, saved, ready.1,
      ready.2.2.1] using pass
  refine ⟨ready.2.2.1, ready.2.2.2, shape.symm, ?_⟩
  rw [← shape, lower_append, staged]
  simp [lower, resolve, saved, exit]

-- 参考堆的精确后态。旧槽的世代只推进一次，旧别名不能重新绑定到新值。
def replaceHeap (h : Heap) (src dst n : Nat) : Heap :=
  { h with data := put (put h.data dst (some n)) src none
           epoch := put h.epoch src (h.epoch src + 1) }

theorem sound (wf : NoFuture h) (ok : OwnOK env (project h)) (bound : env a.target = some src)
    (pass : emit a loans active env (project h) dst n = some code) :
    let next := put env a.target (some dst)
    let last := replaceHeap h src dst n
    src ≠ dst ∧ evalWith Heap.step env h code = some (next, last) ∧
      OwnOK next (project last) ∧ NoFuture last ∧ last.data dst = some n ∧
      last.data src = none ∧ last.epoch src = h.epoch src + 1 ∧
      ∀ r, r ≠ src → r ≠ dst → last.data r = h.data r ∧ last.epoch r = h.epoch r := by
  obtain ⟨live, fresh, _, lo⟩ := lowered bound pass
  have ne : src ≠ dst := by rintro rfl; simp [live] at fresh
  let created := {project h with live := put (project h).live dst true}
  have typed : evalWith Table.step env (project h) code =
      some (put env a.target (some dst), created.applyAt src .free) := by
    simp [evalWith, lo, execute, Table.step, Table.lookup, fresh, put, ne, live, created]
  obtain ⟨owns, k, ran, same, safe⟩ := Owner.sound wf ok typed
  have actual : evalWith Heap.step env h code =
      some (put env a.target (some dst), replaceHeap h src dst n) := by
    change (h.data src).isSome = true at live
    change (h.data dst).isSome = false at fresh
    obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp live
    simp [evalWith, lo, execute, Heap.step, Heap.lookup, fresh, put, ne, found,
      Heap.applyAt, replaceHeap]
  rw [actual] at ran
  cases ran
  rw [← same] at owns
  refine ⟨ne, actual, owns, safe, ?_, ?_, ?_, ?_⟩
  · simp [replaceHeap, put, Ne.symm ne]
  · simp [replaceHeap, put]
  · simp [replaceHeap, put]
  · intro r different other
    simp [replaceHeap, put, different, other]

-- 列表给出实际成功构造的各轮槽号和值，不预先要求所有槽号互异。
def rounds (a : Site) (loans : Borrow.Loans) (active : List Slot)
    (env : Env) (h : Heap) : List (Slot × Nat) → Option (Env × Heap)
  | [] => some (env, h)
  | (dst, n) :: rest => do
    let code ← emit a loans active env (project h) dst n
    let (next, last) ← evalWith Heap.step env h code
    rounds a loans active next last rest

-- 任意有限轮后，除目标的槽号外其余名字保持原绑定。配合 OwnOK 排除无主活槽。
theorem rounds_sound {xs : List (Slot × Nat)} {next : Env} {last : Heap}
    (wf : NoFuture h) (ok : OwnOK env (project h)) (bound : env a.target = some src)
    (pass : rounds a loans active env h xs = some (next, last)) :
    OwnOK next (project last) ∧ NoFuture last ∧ (∃ s, next a.target = some s) ∧
      ∀ x, x ≠ a.target → next x = env x := by
  induction xs generalizing env h src with
  | nil =>
    cases pass
    exact ⟨ok, wf, ⟨src, bound⟩, fun _ _ => rfl⟩
  | cons pair rest ih =>
    obtain ⟨dst, n⟩ := pair
    obtain ⟨ops, made, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_, ran, owns, safe, _⟩ := sound wf ok bound made
    obtain ⟨mid, first, tail⟩ := Option.bind_eq_some_iff.mp later
    rw [ran] at first
    cases first
    obtain ⟨final, valid, target, kept⟩ := ih safe owns (src := dst) (by simp [put]) tail
    exact ⟨final, valid, target, fun x ne => by rw [kept x ne]; simp [put, ne]⟩

theorem possible (bound : env a.target = some src) (vacant : env a.newName = none)
    (absent : env a.oldName = none) (ne : a.oldName ≠ a.newName)
    (live : t.live src = true) (fresh : t.live dst = false) (n : Nat) :
    ∃ code, emit a {} [] env t dst n = some code := by
  have diff : a.target ≠ a.newName := by intro eq; simp [eq, vacant] at bound
  rw [← Option.isSome_iff_exists]
  simp [emit, bound, Borrow.Loans.available, Borrow.Gate.openOwner, live, fresh,
    guard, withCleanup, body, prepare, lower, resolve, vacant, put, diff, ne, absent,
    transfer, swap, Ne.symm diff, Ne.symm ne]

def alternate (src dst : Slot) : List Nat → List (Slot × Nat)
  | [] => []
  | n :: rest => (dst,n) :: alternate dst src rest

-- 旧槽在本轮结束后可供下一轮构造。无需预设每次 emit 成功。
theorem two_slots (wf : NoFuture h) (ok : OwnOK env (project h)) (bound : env a.target = some src)
    (vacant : env a.newName = none) (absent : env a.oldName = none) (ne : a.oldName ≠ a.newName)
    (fresh : h.data dst = none) (values : List Nat) :
    ∃ e k, rounds a {} [] env h (alternate src dst values) = some (e,k) := by
  induction values generalizing env h src dst with
  | nil => exact ⟨env, h, rfl⟩
  | cons n rest ih =>
    have live := (ok.cover src).mpr ⟨_,bound⟩
    obtain ⟨ops, made⟩ := possible bound vacant absent ne live (dst := dst) (by simp [project, fresh]) n
    obtain ⟨_, ran, owns, safe, _, gone, _⟩ := sound wf ok bound made
    have vn : a.newName ≠ a.target := by intro eq; simp [eq,bound] at vacant
    have vo : a.oldName ≠ a.target := by intro eq; simp [eq,bound] at absent
    obtain ⟨e,k,tail⟩ := ih safe owns (src := dst) (dst := src) (by simp [put])
      (by simp [put,vn,vacant]) (by simp [put,vo,absent]) gone
    exact ⟨e,k, by rw [alternate, rounds, made]; simp [ran,tail]⟩

end SHITalgebra.Owner.Replacement
