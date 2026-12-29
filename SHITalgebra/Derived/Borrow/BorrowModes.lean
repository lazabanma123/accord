import SHITalgebra.Core.Storage.LoanJoin

/-! 比较同一入口的两次借用。区分借用中的共同授权和借用块结束后的续段。 -/
namespace SHITalgebra.Owner.BorrowModes
open Borrow

variable {base sh ex : Loans} {env out : Env} {x p q : Name}

-- 同一个临时名借到同一个根，别名映射无法区分借用模式。
theorem same_alias (shared : enter base env .shared x p = some sh)
    (excl : enter base env .excl x p = some ex) : sh.alias = ex.alias := by
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp shared
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp excl
  rfl

-- 比较同一根上的请求。Shared 允许的旧读者没有自动获得 Excl 的许可。
theorem common_access (shared : enter base env .shared x p = some sh)
    (excl : enter base env .excl x q = some ex) (z : Name) (m : Mode) :
    ((sh.gate (base.root x)).allows (base.root x) z m = true ∧
      (ex.gate (base.root x)).allows (base.root x) z m = true) ↔
      z = q ∧ m = .shared ∧
        (q = p ∨ (base.gate (base.root x)).allows (base.root x) q .shared = true) := by
  obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp excl
  cases m with
  | shared =>
    rw [shared_readers shared]
    simp [Loans.extend, put, Gate.allows]
    grind
  | excl =>
    obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp shared
    simp [Loans.extend, put, Gate.allows]

theorem same_name (shared : enter base env .shared x p = some sh)
    (excl : enter base env .excl x p = some ex) (z : Name) (m : Mode) :
    ((sh.gate (base.root x)).allows (base.root x) z m = true ∧
      (ex.gate (base.root x)).allows (base.root x) z m = true) ↔
      z = p ∧ m = .shared := by
  simp [common_access shared excl]

-- 从未借出的根出发，若两个临时名不同，则没有共同的读写路径。
theorem different_names (owner : base.gate (base.root x) = .owned)
    (shared : enter base env .shared x p = some sh)
    (excl : enter base env .excl x q = some ex) (ne : p ≠ q) (z : Name) (m : Mode) :
    ¬ ((sh.gate (base.root x)).allows (base.root x) z m = true ∧
      (ex.gate (base.root x)).allows (base.root x) z m = true) := by
  obtain ⟨⟨s, bound⟩, fresh, _⟩ := enter_iff.mp excl
  have other : q ≠ base.root x := by
    intro eq
    rw [eq, bound] at fresh
    contradiction
  rw [common_access shared excl]
  simp [owner, Gate.allows, other, Ne.symm ne]

-- 两种模式都不移交生命周期操作。根与临时名均不允许用作 Move 源或 F 的目标。
theorem no_transfer {child : Loans} {m : Mode} (ok : enter base env m x p = some child)
    {z : Name} (name : z = base.root x ∨ z = p) (dst : Name) :
    authorize child (.move z dst) = none ∧ authorize child (.free z) = none := by
  have off : child.available z = false := by
    rcases name with rfl | rfl
    · simp [Loans.available, (access_granted ok).2.2.1]
    · obtain ⟨_, _, _, _, rfl⟩ := enter_iff.mp ok
      simp [Loans.available, Loans.extend, put]
  simp [authorize, off]

-- 只有在退出局部借用、父权限和实际出口环境一致后，才能复用同一段权限检查。
theorem after_exit {left right : Code} {ls rs : List Instr}
    (shared : enter base env .shared x p = some sh)
    (excl : enter base env .excl x q = some ex)
    (a : compile sh env left = some (out, ls))
    (b : compile ex env right = some (out, rs)) (tail : Code) :
    (compile base env (.seq (.borrow .shared x p left) tail)).isSome =
    (compile base env (.seq (.borrow .excl x q right) tail)).isSome := by
  rw [Storage.LoanJoin.continuation shared a, Storage.LoanJoin.continuation excl b]
  simp

end SHITalgebra.Owner.BorrowModes
