import SHITalgebra.Core.Control.Join

/-! 整槽的词法借用。借用名直接指向唯一所有者名，进入子块时只改权限。
退出子块沿用实际出口环境，以免撤销对其他资源的移动或释放。 -/
namespace SHITalgebra.Owner.Borrow

inductive Mode where
  | shared | excl
  deriving DecidableEq, Repr

inductive Gate where
  | owned
  | exclusive (holder : Name)
  | readers (allowed : Name → Bool)

def Gate.openOwner : Gate → Bool
  | .owned => true
  | _ => false

def Gate.frozen : Gate → Bool
  | .readers _ => true
  | _ => false

-- 对所有者 r，当前允许以 x 的身份请求何种权限？
def Gate.allows (r x : Name) (m : Mode) : Gate → Bool
  | .owned => x == r
  | .exclusive y => x == y
  | .readers names => m == .shared && names x

theorem exclusive_unique {g : Gate} {r x y : Name} {m : Mode}
    (writer : g.allows r x .excl) (access : g.allows r y m) : x = y := by
  cases g <;> simp [Gate.allows] at writer access
  all_goals exact writer.trans access.symm

structure Loans where
  alias : Name → Option Name := fun _ => none
  gate : Name → Gate := fun _ => .owned

def Loans.root (l : Loans) (x : Name) : Name := (l.alias x).getD x

def Loans.extend (l : Loans) (r y : Name) (m : Mode) : Loans :=
  let g := match m with
    | .excl => Gate.exclusive y
    | .shared => Gate.readers fun x => x == y || (l.gate r).allows r x .shared
  ⟨put l.alias y (some r), put l.gate r g⟩

def enter (l : Loans) (env : Env) (m : Mode) (x y : Name) : Option Loans := do
  let r := l.root x
  let _ ← env r
  guard (env y == none && l.alias y == none && (l.gate r).allows r x m)
  return l.extend r y m

-- 生命周期操作只能经未借出的所有者名进行。新名字也不能覆盖借用名。
def Loans.available (l : Loans) (x : Name) : Bool :=
  l.alias x == none && (l.gate x).openOwner

def authorize (l : Loans) : Instr → Option Instr
  | .create x s n => if l.available x then some (.create x s n) else none
  | .free x => if l.available x then some (.free x) else none
  | .move x y => if l.available x && l.available y then some (.move x y) else none
  | .read x =>
    let r := l.root x
    if (l.gate r).allows r x .shared then some (.read r) else none
  | .write x n =>
    let r := l.root x
    if (l.gate r).allows r x .excl then some (.write r n) else none

inductive Code where
  | atom (i : Instr)
  | seq (a b : Code)
  | borrow (m : Mode) (x y : Name) (body : Code)
  deriving Repr

def compile (l : Loans) (env : Env) : Code → Option (Env × List Instr)
  | .atom i => do
    let j ← authorize l i
    let (next, _) ← resolve env j
    return (next, [j])
  | .seq a b => do
    let (mid, left) ← compile l env a
    let (last, right) ← compile l mid b
    return (last, left ++ right)
  | .borrow m x y body => do
    let inner ← enter l env m x y
    compile inner env body

def emit (code : Code) : Option (List Instr) :=
  (compile {} empty code).map Prod.snd

def check (code : Code) : Bool := (emit code).any Owner.check
def run (code : Code) := (emit code).bind Owner.run

theorem check_sound {code : Code} (ok : check code) :
    ∃ e h, run code = some (e, h) ∧ OwnOK e (project h) ∧ NoFuture h := by
  cases c : emit code with
  | none => simp [check, c] at ok
  | some ops =>
    simpa [run, c] using Owner.check_sound ops (by simpa [check, c] using ok)

variable {l inner : Loans} {env next : Env} {r x y : Name} {m : Mode}
  {body : Code} {ops : List Instr}

theorem enter_iff : enter l env m x y = some inner ↔
    (∃ s, env (l.root x) = some s) ∧ env y = none ∧ l.alias y = none ∧
    (l.gate (l.root x)).allows (l.root x) x m = true ∧
    l.extend (l.root x) y m = inner := by
  cases e : env (l.root x) <;> simp [enter, e, guard, and_assoc]
  split
  · simp_all
  · change (none : Option Loans) = some inner ↔ _
    simp
    grind

theorem access_granted (pass : enter l env m x y = some inner) :
    inner.root y = l.root x ∧ (inner.gate (l.root x)).allows (l.root x) y m = true ∧
    (inner.gate (l.root x)).openOwner = false ∧
    (inner.gate (l.root x)).frozen = (m == .shared) := by
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp pass
  cases m <;> simp [Loans.root, Loans.extend, put, Gate.allows, Gate.openOwner, Gate.frozen]

-- 从独占转入共享也只增加新读者，不能顺带唤醒更外层已暂停的路径。
theorem shared_readers (pass : enter l env .shared x y = some inner) (z : Name) :
    (inner.gate (l.root x)).allows (l.root x) z .shared = true ↔
      z = y ∨ (l.gate (l.root x)).allows (l.root x) z .shared = true := by
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp pass
  simp [Loans.extend, put, Gate.allows]

theorem exclusive_suspends (pass : enter l env .excl x y = some inner)
    {z : Name} (other : z ≠ y) (same : inner.root z = l.root x) (n : Nat) :
    authorize inner (.read z) = none ∧ authorize inner (.write z n) = none := by
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp pass
  simp only [authorize, same]
  simp [Loans.extend, put, Gate.allows, other]

-- 每一条实际交给所有者层的指令都要满足借用边界，包含任意深度的再借用。
def Protect (r : Name) (frozen : Bool) : Instr → Prop
  | .create x _ _ | .free x => x ≠ r
  | .move x y => x ≠ r ∧ y ≠ r
  | .write x _ => x = r → frozen = false
  | .read _ => True

private theorem distinct (held : l.available r = false)
    (free : l.available x) : x ≠ r := by
  rintro rfl
  simp [held] at free

private theorem atom_protect {i j : Instr} (held : l.available r = false)
    (pass : authorize l i = some j) : Protect r (l.gate r).frozen j := by
  cases i <;> simp [authorize] at pass
  · obtain ⟨h, rfl⟩ := pass
    exact distinct held h
  · obtain ⟨⟨a, b⟩, rfl⟩ := pass
    exact ⟨distinct held a, distinct held b⟩
  · obtain ⟨_, rfl⟩ := pass
    trivial
  · obtain ⟨w, rfl⟩ := pass
    intro eq
    subst r
    generalize l.gate _ = g at w ⊢
    cases g <;> simp [Gate.frozen, Gate.allows] at w ⊢
  · obtain ⟨h, rfl⟩ := pass
    exact distinct held h

private theorem nested (held : l.available r = false)
    (pass : enter l env m x y = some inner) :
    inner.available r = false ∧
    ((l.gate r).frozen = true → (inner.gate r).frozen = true) := by
  obtain ⟨_, _, _, allowed, rfl⟩ := enter_iff.mp pass
  by_cases eq : r = l.root x
  · subst r
    cases m <;> cases g : l.gate (l.root x) <;>
      simp [Loans.available, Loans.extend, put, g, Gate.openOwner, Gate.frozen, Gate.allows] at allowed ⊢
  · by_cases fresh : r = y
    · subst r
      simp [Loans.available, Loans.extend, put, eq]
    · simpa [Loans.available, Loans.extend, put, eq, fresh] using held

theorem protected_ops (pass : compile l env body = some (next, ops))
    (held : l.available r = false) :
    ∀ i ∈ ops, Protect r (l.gate r).frozen i := by
  induction body generalizing l env next ops with
  | atom i =>
    obtain ⟨j, approved, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨e, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simpa using atom_protect held approved
  | seq a b left right =>
    obtain ⟨⟨e, xs⟩, first, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨f, ys⟩, second, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    intro i mem
    exact (List.mem_append.mp mem).elim (left first held i) (right second held i)
  | borrow m x y body ih =>
    obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨locked, freeze⟩ := nested held entered
    intro i mem
    have h := ih lowered locked i mem
    cases i <;> simp only [Protect] at h ⊢ <;> try assumption
    intro eq
    exact Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true ((h eq).symm.trans (freeze yes))

-- 检查时沿途解析的名字和所有者层重放时解析的名字一致。
theorem replay (pass : compile l env body = some (next, ops)) :
    ∃ raw, lower env ops = some (next, raw) := by
  induction body generalizing l env next ops with
  | atom i =>
    obtain ⟨j, _, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨e, raw⟩, resolved, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨raw, by simp [lower, resolved]⟩
  | seq a b left right =>
    obtain ⟨⟨e, xs⟩, first, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨f, ys⟩, second, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨u, hu⟩ := left first
    obtain ⟨v, hv⟩ := right second
    exact ⟨u ++ v, by simp [lower_append, hu, hv]⟩
  | borrow m x y body ih =>
    obtain ⟨_, _, lowered⟩ := Option.bind_eq_some_iff.mp pass
    exact ih lowered

-- 作用域中途也不能先破坏槽位再复原。独占可改值，共享还要求值不变。
variable {s : Slot} {h k : Heap} {freeze : Bool}

private theorem one_step {i : Instr}
    (ok : OwnOK env (project h)) (bound : env r = some s)
    (safe : Protect r freeze i)
    (ran : evalWith Heap.step env h [i] = some (next, k)) :
    next r = some s ∧ k.epoch s = h.epoch s ∧ (freeze = true → k.data s = h.data s) := by
  have live := (ok.cover s).mpr ⟨r, bound⟩
  change (h.data s).isSome = true at live
  cases i with
  | create x a n =>
    change x ≠ r at safe
    cases hx : env x <;> cases avail : (h.data a).isSome <;>
      simp [evalWith, lower, resolve, hx, execute, Heap.step, avail] at ran
    obtain ⟨rfl, rfl⟩ := ran
    have ne : s ≠ a := by rintro rfl; simp [live] at avail
    simp [put, ne, Ne.symm safe, bound]
  | move x y =>
    change x ≠ r ∧ y ≠ r at safe
    cases hx : env x <;> cases hy : env y <;>
      simp [evalWith, lower, resolve, hx, hy, execute] at ran
    obtain ⟨rfl, rfl⟩ := ran
    simp [transfer, swap, Ne.symm safe.1, Ne.symm safe.2, bound]
  | read x | write x _ | free x =>
    cases hx : env x with
    | none => simp [evalWith, lower, resolve, hx] at ran
    | some a =>
      cases ha : h.data a <;>
        simp [evalWith, lower, resolve, hx, execute, Heap.step, Heap.lookup, ha] at ran
      obtain ⟨rfl, rfl⟩ := ran
      simp only [Protect] at safe
      have same : s = a → x = r := by
        rintro rfl
        exact ok.unique hx bound
      simp [Heap.applyAt, put, bound] <;> grind

theorem stable (wf : NoFuture h) (ok : OwnOK env (project h))
    (bound : env r = some s) (safe : ∀ i ∈ ops, Protect r freeze i)
    {u : Table} (typed : evalWith Table.step env (project h) ops = some (next, u)) :
    ∃ last, evalWith Heap.step env h ops = some (next, last) ∧
      next r = some s ∧ last.epoch s = h.epoch s ∧ (freeze = true → last.data s = h.data s) := by
  induction ops generalizing env h with
  | nil =>
    cases typed
    exact ⟨h, rfl, bound, rfl, fun _ => rfl⟩
  | cons i rest ih =>
    rw [← List.singleton_append, eval_append] at typed
    obtain ⟨⟨mid, t⟩, first, tail⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨owns, z, ran, proj, valid⟩ := Owner.sound wf ok first
    obtain ⟨binding, epoch, value⟩ := one_step ok bound (safe i (by simp)) ran
    subst t
    obtain ⟨last, later, name, gen, val⟩ :=
      ih valid owns binding (fun j mem => safe j (List.mem_cons_of_mem i mem)) tail
    exact ⟨last, by rw [← List.singleton_append, eval_append, ran]; exact later,
      name, gen.trans epoch, fun yes => (val yes).trans (value yes)⟩

theorem borrow_prefix (wf : NoFuture h) (ok : OwnOK env (project h))
    (bound : env (l.root x) = some s) (entered : enter l env m x y = some inner)
    (pass : compile inner env body = some (next, ops))
    {u : Table} (typed : evalWith Table.step env (project h) ops = some (next, u))
    {part : List Instr} (pre : part <+: ops) :
    ∃ e last, evalWith Heap.step env h part = some (e, last) ∧
      e (l.root x) = some s ∧ last.epoch s = h.epoch s ∧
      (m = .shared → last.data s = h.data s) := by
  obtain ⟨_, _, held, frozen⟩ := access_granted entered
  have safe := protected_ops (r := l.root x) pass (by simp [Loans.available, held])
  obtain ⟨rest, rfl⟩ := pre
  rw [eval_append] at typed
  obtain ⟨⟨e, _⟩, first, _⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨last, ran, name, epoch, value⟩ :=
    stable wf ok bound (fun i mem => safe i (List.mem_append_left rest mem)) first
  exact ⟨e, last, ran, name, epoch, fun eq => value (by simp [frozen, eq])⟩

-- 临时名字在出口处仍为空。编译后续代码使用外层权限和实际出口环境。
theorem no_escape (entered : enter l env m x y = some inner)
    (pass : compile inner env body = some (next, ops))
    {t u : Table} (typed : evalWith Table.step env t ops = some (next, u)) :
    next y = none ∧ l.alias y = none := by
  obtain ⟨_, vacant, fresh, _, rfl⟩ := enter_iff.mp entered
  have safe := protected_ops (r := y) pass (by simp [Loans.available, Loans.extend, put])
  refine ⟨((frame_effect typed).1 y ?_).trans vacant, fresh⟩
  intro member
  obtain ⟨i, hi, touchedName⟩ := List.mem_flatMap.mp member
  have valid := safe i hi
  cases i <;> simp [touched, Protect] at valid touchedName <;> grind

theorem replay_env {α : Type} {step : α → Op → Option α} {a b : α} {e : Env}
    (pass : compile l env body = some (next, ops))
    (ran : evalWith step env a ops = some (e, b)) : next = e := by
  obtain ⟨raw, lo⟩ := replay pass
  unfold evalWith at ran
  rw [lo] at ran
  cases done : execute step a raw <;> simp [done] at ran
  exact ran.1

-- 把名字解析、检查表和实际执行串起来。只要求检查成功，不预设出口名字与重放一致。
theorem restored (wf : NoFuture h) (ok : OwnOK env (project h))
    (entered : enter l env m x y = some inner)
    (pass : compile inner env body = some (next, ops))
    (checked : (evalWith Table.step env (project h) ops).isSome) :
    ∃ s last, env (l.root x) = some s ∧
      evalWith Heap.step env h ops = some (next, last) ∧
      next (l.root x) = some s ∧ last.epoch s = h.epoch s ∧
      (m = .shared → last.data s = h.data s) ∧
      enter l next m x y = some inner ∧ next y = none ∧ l.alias y = none := by
  obtain ⟨⟨e, t⟩, typed⟩ := Option.isSome_iff_exists.mp checked
  have eq := replay_env pass typed
  subst e
  obtain ⟨⟨s, bound⟩, _, _, allowed, extension⟩ := enter_iff.mp entered
  obtain ⟨vacant, fresh⟩ := no_escape entered pass typed
  obtain ⟨mid, last, ran, kept, gen, value⟩ :=
    borrow_prefix wf ok bound entered pass typed (List.prefix_refl _)
  have final := replay_env pass ran
  subst mid
  exact ⟨s, last, bound, ran, kept, gen, value,
    enter_iff.mpr ⟨⟨s, kept⟩, vacant, fresh, allowed, extension⟩, vacant, fresh⟩

end SHITalgebra.Owner.Borrow
