import SHITalgebra.Derived.Algebra.Action
import SHITalgebra.Derived.Borrow.MixedBorrow
import SHITalgebra.Derived.Borrow.ExclMove

/-! 从词法权限和代码直接构造所有者指令序列，不预知入口所有者表。 -/
namespace SHITalgebra.Owner.Borrow
open Algebra

-- 权限来自词法路径。来源有绑定、目标名为空这两个条件仍要在实际入口检验。
def permitted (l : Loans) (m : Mode) (x y : Name) : Bool :=
  l.alias y == none && (l.gate (l.root x)).allows (l.root x) x m

def represent (l : Loans) : Code → List Instr
  | .atom i => match authorize l i with
    | some j => [j]
    | none => [.move 0 0]
  | .seq a b => represent l a ++ represent l b
  | .borrow m x y body =>
    let r := l.root x
    if permitted l m x y then
      [.move r y, .move y r] ++ represent (l.extend r y m) body
    else [.move 0 0]

private theorem reject (e : Env) : lower e [.move 0 0] = none := by
  cases h : e 0 <;> simp [lower, resolve, h]

private theorem test (e : Env) (x y : Name) :
    lower e [.move x y, .move y x] =
      if (e x).isSome && (e y == none) then some (e, []) else none := by
  rw [relay_move, transfer_self]
  by_cases eq : y = x
  · subst y
    cases e x <;> simp
  simp [eq]

-- 同时证明两条路线有相同的失败行为、出口环境和底层指令。
private theorem simulate_represent (l : Loans) (e : Env) (b : Code) :
    match compile l e b with
    | none => lower e (represent l b) = none
    | some (out, code) => ∃ ops, lower e (represent l b) = some (out, ops) ∧
        lower e code = some (out, ops) := by
  induction b generalizing l e with
  | atom i =>
    cases h : authorize l i with
    | none => simp [compile, represent, h, reject]
    | some j =>
      cases k : resolve e j with
      | none => simp [compile, represent, h, lower, k]
      | some pair =>
        obtain ⟨mid, ops⟩ := pair
        simp [compile, represent, h, lower, k]
  | seq u v left right =>
    specialize left l e
    rw [represent, lower_append, compile]
    cases h : compile l e u with
    | none =>
      rw [h] at left
      simp [left]
    | some pair =>
      obtain ⟨mid, xs⟩ := pair
      rw [h] at left
      obtain ⟨head, lo, orig⟩ := left
      specialize right l mid
      cases k : compile l mid v with
      | none =>
        rw [k] at right
        simp [k, lo, right]
      | some pair =>
        obtain ⟨out, ys⟩ := pair
        rw [k] at right
        obtain ⟨tail, last, body⟩ := right
        simp [lo, k, last, lower_append, orig, body]
  | borrow m x y body ih =>
    have entry : enter l e m x y =
        if permitted l m x y && (e (l.root x)).isSome && (e y == none) then
          some (l.extend (l.root x) y m) else none := by
      apply Option.ext
      intro inner
      rw [enter_iff]
      split <;> simp [permitted, Option.isSome_iff_exists] at * <;> grind
    rw [compile, entry, represent]
    cases allow : permitted l m x y with
    | false => simp [reject]
    | true =>
      simp only [ite_true, Bool.true_and, lower_append, test]
      cases ready : ((e (l.root x)).isSome && (e y == none)) with
      | false => simp
      | true =>
        specialize ih (l.extend (l.root x) y m) e
        cases h : lower e (represent (l.extend (l.root x) y m) body) with
        | none => simpa [h] using ih
        | some pair =>
          obtain ⟨out, ops⟩ := pair
          simpa [h] using ih

theorem represent_lower (l : Loans) (e : Env) (b : Code) :
    lower e (represent l b) = (compile l e b).bind (fun result => lower e result.2) := by
  have h := simulate_represent l e b
  cases h' : compile l e b with
  | none => rw [h'] at h; exact h
  | some pair =>
    obtain ⟨out, code⟩ := pair
    rw [h'] at h
    obtain ⟨_, lhs, rhs⟩ := h
    exact lhs.trans rhs.symm

theorem represent_eval {α : Type} (step : α → Op → Option α) (l : Loans) (e : Env) (s : α)
    (b : Code) :
    evalWith step e s (represent l b) =
      (compile l e b).bind (fun result => evalWith step e s result.2) := by
  unfold evalWith
  rw [represent_lower l e b]
  cases compile l e b <;> rfl

theorem mixed_lower (e : Env) (b : Code) :
    lower e (represent {} b) = MixedBorrow.lowerBlock {} e b := by
  rw [represent_lower, MixedBorrow.equivalent]
  cases compile {} e b <;> rfl

-- 权限条件可能依赖外层的借用方式，所有者上的入口检查则与模式无关。
theorem block_action (l : Loans) (m : Mode) (x y : Name) (body : Code) :
    denote (represent l (.borrow m x y body)) =
      if permitted l m x y then
        let r := l.root x
        (denote [.move r y] * denote [.move y r]) * denote (represent (l.extend r y m) body)
      else 0 := by
  cases h : permitted l m x y with
  | false => simp [represent, h, impossible]
  | true =>
    simp only [represent, h, ite_true, denote_append]
    rw [← denote_append [.move (l.root x) y] [.move y (l.root x)]]
    rfl

theorem graph_iff (l : Loans) (a d : State) {t : Table} (ok : OwnOK a.val t) (b : Code) :
    (denote (represent l b)).graph a d ↔
      ∃ u, ((compile l a.val b).bind fun result =>
        evalWith Table.step a.val t result.2) = some (d.val, u) := by
  rw [← represent_eval Table.step l a.val t b]
  exact Observation.path_iff ok _

-- 只量化授权后的真实指令前缀。入口测试使用的两条 Move 不属于借用体。
theorem block_prefix {l : Loans} {a d : State} {h : Heap} {m : Mode} {x y : Name}
    {body : Code} (wf : NoFuture h) (ok : OwnOK a.val (project h))
    (pass : (denote (represent l (.borrow m x y body))).graph a d) :
    ∃ inner ops s, enter l a.val m x y = some inner ∧
      compile inner a.val body = some (d.val, ops) ∧ a.val (l.root x) = some s ∧
      d.val y = none ∧ ∀ part, part <+: ops →
        ∃ e last, evalWith Heap.step a.val h part = some (e, last) ∧
          e (l.root x) = some s ∧ last.epoch s = h.epoch s ∧
          (m = .shared → last.data s = h.data s) := by
  obtain ⟨u, ran⟩ := (graph_iff l a d ok _).mp pass
  obtain ⟨⟨out, ops⟩, built, typed⟩ := Option.bind_eq_some_iff.mp ran
  rw [compile] at built
  obtain ⟨inner, entered, code⟩ := Option.bind_eq_some_iff.mp built
  have checked : evalWith Table.step a.val (project h) ops = some (d.val, u) := typed
  have same := replay_env code checked
  subst out
  obtain ⟨⟨s, src⟩, _⟩ := enter_iff.mp entered
  exact ⟨inner, ops, s, entered, code, src, (no_escape entered code checked).1,
    fun _ pre => borrow_prefix wf ok src entered code checked pre⟩

-- 提前归还第一次就越权。无论后面怎样修补，整个块的作用都是零。
theorem early_zero (l : Loans) (m : Mode) (x y z : Name) (tail : Code) :
    denote (represent l (.borrow m x y (.seq (.atom (.move y z)) tail))) = 0 := by
  rw [block_action]
  split
  · have denied : authorize (l.extend (l.root x) y m) (.move y z) = none := by
      simp [authorize, Loans.available, Loans.extend, put]
    simp only [represent, denote_append, denied, impossible, zero_mul, mul_zero]
  · rfl

end SHITalgebra.Owner.Borrow
