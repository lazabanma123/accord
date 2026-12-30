import Accord.Proof.ExecutionPath
import Accord.Proof.TypeEquality

/-! 从调用点的返回摘要得到任意实际出口的列布局。
    过程中使用的编号只在本帧内有意义，跨帧比较类型和顺序。 -/
namespace Accord.ReturnCheck

variable {xs : List Op} {dest : Option Exit} {p : Code} {fall jump : Bool}

private def allowed (fall jump : Bool) : Option Exit → Bool
  | none => fall
  | some .returned => false
  | some _ => jump

def provided (xs : List Op) := xs.any (fun op => (fields op).isSome)

private theorem missing (path : ExecutionPath p xs dest)
    (pass : covers fall jump p) (empty : provided xs = false) : allowed fall jump dest := by
  unfold provided at empty
  induction path generalizing fall jump with
  | block => simpa [covers,empty,allowed] using pass
  | @exit d => cases d <;> simp [covers,allowed] at * <;> assumption
  | next _ _ l r =>
    rw [List.any_append,Bool.or_eq_false_iff] at empty
    rw [covers] at pass
    exact r (l pass empty.1) empty.2
  | @skip _ _ d _ _ ih =>
    rw [covers] at pass
    have out := ih pass empty
    cases d <;> exact out
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp pass).1 empty
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp pass).2 empty
  | done =>
    rw [covers,empty,Bool.false_or] at pass
    exact (Bool.and_eq_true_iff.mp pass).1
  | stop _ _ =>
    rw [List.any_append,Bool.or_eq_false_iff] at empty
    rw [covers,empty.1,Bool.false_or] at pass
    exact (Bool.and_eq_true_iff.mp pass).1
  | ret _ ih =>
    rw [List.any_append,Bool.or_eq_false_iff] at empty
    rw [covers,empty.1,Bool.false_or] at pass
    exact ih (jump := fall) (Bool.and_eq_true_iff.mp pass).2 empty.2
  | again _ _ _ _ ih =>
    rw [List.any_append,Bool.or_eq_false_iff] at empty
    exact ih pass empty.2

theorem provided_of_covers (path : ExecutionPath p xs dest)
    (pass : covers false false p) : provided xs := by
  cases e : provided xs
  · have bad := missing path pass e
    cases dest with
    | none => contradiction
    | some d => cases d <;> contradiction
  · rfl

theorem trans {a b c : Option Fields} (x : ResultPorts.compatible a b)
    (y : ResultPorts.compatible b c) : ResultPorts.compatible a c := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · rfl
  simp only [ResultPorts.compatible,ResultPorts.sameTypes,Ty.beq_list_iff] at x y ⊢
  exact x.trans y

theorem linked {ps : Array Procedure} {args t dst cols slots} {callee : Procedure}
    (ok : check (ps.map view) (.invoke t args dst cols slots))
    (hit : ps.find? (·.name == t.text) = some callee) :
    (view callee).valid ∧ ResultPorts.compatible (view callee).layout cols := by
  rw [check,Array.find?_map] at ok
  change ((ps.find? (·.name == t.text)).map view).any _ = true at ok
  rw [hit] at ok
  exact Bool.and_eq_true_iff.mp ok

end Accord.ReturnCheck
