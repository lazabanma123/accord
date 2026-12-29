import SHITalgebra.Derived.Algebra.Borrow
import SHITalgebra.Core.Owner.Preserves

/-! 在编译借用块时保留词法权限。编译或执行拒绝都没有出口。 -/
namespace SHITalgebra.Owner.Borrow

variable {α : Type} (step : α → Op → Option α) (l : Loans) (a b : Code)

def checked (step : α → Op → Option α) (l : Loans) (p : Code) :
    Contract.Step (Env × α) := fun (e,t) =>
  (compile l e p).bind fun r => evalWith step e t r.2

theorem seq_checked : checked step l (.seq a b) =
    Contract.seq (checked step l a) (checked step l b) := by
  funext ⟨e,t⟩
  simp only [checked,Contract.seq,← represent_eval,represent,eval_append]
  cases evalWith step e t (represent l a) <;> simp [checked,← represent_eval]

theorem wp_seq (Q : Env × α → Prop) :
    Contract.wp (checked step l (.seq a b)) Q =
      Contract.wp (checked step l a) (Contract.wp (checked step l b) Q) := by
  rw [seq_checked,Contract.wp_seq]

theorem preserves_seq {H P M Q : Env × α → Prop}
    (first : Contract.Preserves (checked step l a) H P M)
    (second : Contract.Preserves (checked step l b) H M Q) :
    Contract.Preserves (checked step l (.seq a b)) H P Q := by
  rw [seq_checked]
  exact Contract.compose first second (fun _ h _ => h)

-- 内层权限只对块体生效。成功进入本身不改变所有者表或载荷。
theorem wp_shared (x y : Name) (e : Env) (t : α) (Q : Env × α → Prop) :
    Contract.wp (checked step l (.borrow .shared x y a)) Q (e,t) ↔
      ∃ inner, enter l e .shared x y = some inner ∧
        Contract.wp (checked step inner a) Q (e,t) := by
  cases h : enter l e .shared x y <;> simp [Contract.wp,checked,compile,h]

end SHITalgebra.Owner.Borrow
