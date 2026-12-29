import SHITalgebra.Core.Borrow.Borrow

/-! 对照从未借出的根进入一次 Excl 和带绑定限制的 Move 往返。 -/
namespace SHITalgebra.Owner.ExclMove
open Borrow

variable {e : Env} {a p : Name} {s : Slot}

-- 两个名字在借用体内都不能重新绑定。读写不在 touched 中。
def reserved (a p : Name) (i : Instr) : Bool :=
  !(touched i).contains a && !(touched i).contains p

def wrap (a p : Name) (body : List Instr) : List Instr :=
  .move a p :: (body ++ [.move p a])

-- 保留原公开名称。名字置换的证明由 Owner 统一提供。
theorem undo (e : Env) (a p : Name) :
    transfer (transfer e a p) p a = e := transfer_back e a p

private theorem commute_put {x : Name} (xa : x ≠ a) (xp : x ≠ p) (v : Option Slot) :
    put (transfer e a p) x v = transfer (put e x v) a p := by
  funext z
  by_cases za : z = a <;> by_cases zp : z = p <;>
    simp_all [transfer, swap, put, Ne.symm xa, Ne.symm xp]

private theorem commute_move {x y : Name} (xa : x ≠ a) (xp : x ≠ p)
    (ya : y ≠ a) (yp : y ≠ p) :
    transfer (transfer e a p) x y = transfer (transfer e x y) a p := by
  funext z
  simp only [transfer, swap]
  grind

private def loan (a p : Name) := ({} : Loans).extend a p .excl

private def one (e : Env) (a p : Name) (i : Instr) := do
  let j ← authorize (loan a p) i
  resolve e j

private theorem step (dst : e p = none) (ne : p ≠ a) (i : Instr) :
    (if reserved a p i then resolve (transfer e a p) i else none) =
      (one e a p i).map (fun (out, ops) => (transfer out a p, ops)) := by
  have avail (x : Name) : (loan a p).available x = true ↔ x ≠ a ∧ x ≠ p := by
    by_cases ha : x = a <;> by_cases hp : x = p <;>
      simp_all [loan, Loans.extend, Loans.available, put, Gate.openOwner]
  have same {x : Name} (ha : x ≠ a) (hp : x ≠ p) : transfer e a p x = e x := by
    simp [transfer, swap, ha, hp]
  cases i with
  | read x | write x _ =>
    by_cases ha : x = a <;> by_cases hp : x = p <;>
      simp_all [reserved, touched, resolve, one, authorize, loan, Loans.extend, Loans.root,
        Gate.allows, put, transfer, swap, Ne.symm ne] <;>
      rfl
  | create x _ _ | free x =>
    by_cases ok : x ≠ a ∧ x ≠ p
    · obtain ⟨ha,hp⟩ := ok
      cases hit : e x <;>
        simp [reserved, touched, one, authorize, avail, resolve, same ha hp, hit, ha, hp,
          Ne.symm ha, Ne.symm hp, commute_put ha hp]
    · simp [reserved, touched, one, authorize, avail, ok]
      grind
  | move x y =>
    by_cases ok : (x ≠ a ∧ x ≠ p) ∧ (y ≠ a ∧ y ≠ p)
    · obtain ⟨⟨ha,hp⟩,ya,yp⟩ := ok
      cases hx : e x <;> cases hy : e y <;>
        simp [reserved, touched, one, authorize, avail, resolve, same ha hp, same ya yp, hx, hy,
          ha, hp, ya, yp, Ne.symm ha, Ne.symm hp, Ne.symm ya, Ne.symm yp, commute_move ha hp ya yp]
    · simp [reserved, touched, one, authorize, avail, ok]
      grind

-- 用同一份词法权限授权每条原子指令，再按所有者名字解析。
private def direct (e : Env) (a p : Name) (body : List Instr) := do
  let checked ← body.mapM (authorize (loan a p))
  lower e checked

private theorem cons_direct (e : Env) (a p : Name) (i : Instr) (rest : List Instr) :
    direct e a p (i :: rest) = (do
      let (mid, raw) ← one e a p i
      let (out, tail) ← direct mid a p rest
      return (out, raw ++ tail)) := by
  unfold direct one
  rw [List.mapM_cons]
  cases authorize (loan a p) i with
  | none => rfl
  | some j =>
    cases rest.mapM (authorize (loan a p)) <;> cases resolve e j <;> simp [lower, *]

-- 成功解析的指令不会改变两个受保护名字在原表中的绑定。
private theorem fixed {i : Instr} {mid : Env} {ops : List Op}
    (ok : one e a p i = some (mid, ops)) :
    mid a = e a ∧ mid p = e p := by
  obtain ⟨j, auth, ran⟩ := Option.bind_eq_some_iff.mp ok
  have off : ∀ z, z = a ∨ z = p → (loan a p).available z = false := by
    rintro z (rfl | rfl) <;> simp [loan, Loans.available, Loans.extend, Gate.openOwner, put]
  have unchanged (z : Name) (h : z = a ∨ z = p) : mid z = e z := by
    have blocked := off z h
    cases i <;> simp [authorize] at auth
    all_goals
      obtain ⟨permit, rfl⟩ := auth
      simp [resolve, Option.bind_eq_some_iff] at ran
    case create => rw [← ran.2.1]; simp only [put]; grind
    case move => rw [← ran.2.2.1]; simp only [transfer, swap]; grind
    case free => obtain ⟨_, _, rfl, _⟩ := ran; simp only [put]; grind
    case read => obtain ⟨_, _, rfl, _⟩ := ran; rfl
    case write => obtain ⟨_, _, rfl, _⟩ := ran; rfl
  exact ⟨unchanged a (.inl rfl), unchanged p (.inr rfl)⟩

private theorem inside (src : e a = some s) (dst : e p = none) (body : List Instr) :
    (if body.all (reserved a p) then lower (transfer e a p) (body ++ [.move p a])
     else none) = direct e a p body := by
  have ne : p ≠ a := by rintro rfl; simp [src] at dst
  induction body generalizing e with
  | nil => simp [direct, lower, move_back src dst]
  | cons i rest ih =>
    rw [cons_direct]
    have first := step dst ne i
    cases pass : reserved a p i <;>
      simp only [List.all_cons, pass, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ite_false, ite_true, List.cons_append] at first ⊢
    · cases h : one e a p i <;> simp [h] at first ⊢
    · cases h : one e a p i with
      | none => simp [h] at first; simp [lower, first]
      | some pair =>
        obtain ⟨mid, ops⟩ := pair
        obtain ⟨ha,hp⟩ := fixed h
        simp [h] at first
        have recStep := ih (ha.trans src) (hp.trans dst)
        cases test : rest.all (reserved a p) <;>
          simp [test, lower, first] at recStep ⊢
        · rw [← recStep]; rfl
        · rw [recStep]

private theorem straight (src : e a = some s) (dst : e p = none) (body : List Instr) :
    (if body.all (reserved a p) then lower e (wrap a p body) else none) =
      direct e a p body := by
  rw [← inside src dst body]
  simp [wrap, lower, resolve, src, dst]
  cases lower (transfer e a p) (body ++ [.move p a]) <;> rfl

-- Borrow.Code 没有空块，按非空列表构造直线借用体。
def atoms (i : Instr) : List Instr → Code
  | [] => .atom i
  | j :: rest => .seq (.atom i) (atoms j rest)

private theorem compiled (e : Env) (a p : Name) (i : Instr) (rest : List Instr) :
    direct e a p (i :: rest) = (do
      let (_, ops) ← compile (loan a p) e (atoms i rest)
      lower e ops) := by
  induction rest generalizing i e with
  | nil =>
    rw [cons_direct]
    cases ha : authorize (loan a p) i with
    | none => simp [one, atoms, compile, ha]
    | some k =>
      cases hr : resolve e k <;> simp [one, atoms, compile, ha, hr, direct, lower]
  | cons j rest ih =>
    rw [cons_direct]
    cases ha : authorize (loan a p) i with
    | none => simp [one, atoms, compile, ha]
    | some k =>
      cases hr : resolve e k with
      | none => simp [one, atoms, compile, ha, hr]
      | some result =>
        obtain ⟨mid, raw⟩ := result
        cases hc : compile (loan a p) mid (atoms j rest) <;>
          simp [one, atoms, compile, ha, hr, ih, hc, lower]

theorem equivalent (src : e a = some s) (dst : e p = none) (i : Instr) (rest : List Instr) :
    (if (i :: rest).all (reserved a p) then lower e (wrap a p (i :: rest)) else none) =
      (do
        let (_, ops) ← compile {} e (.borrow .excl a p (atoms i rest))
        lower e ops) := by
  have entered : enter {} e .excl a p = some (loan a p) := by
    simp [enter, Loans.root, src, dst, Gate.allows, guard, loan]
  rw [straight src dst, compiled]
  simp [compile, entered]

-- 未检查绑定限制时，借用体可提前还给 a，读 a 后再交回 p。两条路径降级结果相同。
theorem early_return (src : e a = some s) (dst : e p = none) :
    lower e (wrap a p [.read p]) = some (e, [.use (.slot s) .read]) ∧
    lower e (wrap a p [.move p a, .read a, .move a p]) = some (e, [.use (.slot s) .read]) := by
  have ne : p ≠ a := by rintro rfl; simp [src] at dst
  have hp : transfer e a p p = some s := by simp [transfer, swap, ne, src]
  have first : resolve e (.move a p) = some (transfer e a p, []) := by simp [resolve, src, dst]
  have readP : resolve (transfer e a p) (.read p) =
      some (transfer e a p, [.use (.slot s) .read]) := by simp [resolve, hp]
  have readA : resolve e (.read a) = some (e, [.use (.slot s) .read]) := by simp [resolve, src]
  simp [wrap, lower, first, readP, readA, move_back src dst]

end SHITalgebra.Owner.ExclMove
