import Accord.Proof.OriginCells
import Accord.Proof.OriginMemory
import Accord.Proof.OriginCalls

/-! 普通指令保持函数值来源。只有 function、worker 能引入新目标。
    L1 的 host 操作记录事件，不会把外部函数指针变成 Accord 闭包。 -/
namespace Accord.Run.Origin
open Physical

variable {ps : Policy} {f g : Frame}

private theorem overflow (x : Overflow) : Known ps (overflowValue x) := by
  refine .record ?_ (Policy.numbers (by simp))
  intro v mem
  simp at mem
  rcases mem with rfl | rfl <;> exact .scalar

private theorem number {t op r a b v} (ok : binary t op r a b = .ok v) : Known ps v := by
  cases op <;> simp (config := {ground := true}) only [binary,Bool.false_or,
    Bool.true_or,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
  all_goals repeat' first
    | contradiction
    | (cases ok; exact .scalar)
    | (cases ok; exact overflow _)
    | split at ok

namespace Sourced

private theorem float {d run site op} (h : Sourced ps f)
    (ok : executeOp ps.program d run f (.floating site op) = .ok g) : Sourced ps g := by
  simp only [executeOp] at ok
  obtain ⟨⟨_,rest⟩,pop,tail⟩ := bind_ok ok
  have hr := h.integer pop
  cases op <;> dsimp only at tail
  case binary k =>
    obtain ⟨⟨_,next⟩,more,last⟩ := bind_ok tail
    have hn := hr.integer more
    obtain ⟨v,arith,push⟩ := bind_ok last
    cases push
    cases k <;> first | contradiction | cases arith; exact hn.pushed .scalar
  all_goals repeat' first | contradiction | (cases tail; exact hr.pushed .scalar) | split at tail

private theorem awaited {id} (h : Sourced ps f) (ok : waitTask f id = .ok g) :
    Sourced ps g := by
  unfold waitTask at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; exact h.same rfl rfl rfl rfl

theorem basic_with {d op run} (h : Sourced ps f) (atOp : Listed ps.program op) (plain : ordinary op)
    (packed : ∀ ⦃n vs rest⦄, op = .pack n → popArgs f n = .ok (vs,rest) → ps.scalars vs.toArray)
    (ok : executeOp ps.program d run f op = .ok g) : Sourced ps g := by
  cases op
  case apply | invoke => contradiction
  case floating => exact h.float ok
  case' text op => cases op
  case' mem i _ => cases i
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage => exact h.storage ok
  case elements => exact h.elements ok
  case duplicate => exact h.duplicate ok
  case «seal» => exact h.packed ok
  case openCell => exact h.unpack ok
  case fresh | acquire | create | move | read | write => exact h.memory ok
  case free =>
    obtain ⟨_,first,mem⟩ := bind_ok ok
    exact (h.children first).memory mem
  case launch =>
    unfold launch at ok
    obtain ⟨_,_,rest⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok rest
    split at eq
    · contradiction
    cases eq; exact h.same rfl rfl rfl rfl
  case worker =>
    cases ok
    exact h.pushed (.closure (atOp _ (by simp [avoids])) (by simp))
  case function =>
    obtain ⟨⟨vs,rest⟩,pop,eq⟩ := bind_ok ok
    cases eq
    obtain ⟨bound,out⟩ := h.args pop
    exact out.pushed (.closure (atOp _ (by simp [avoids])) bound)
  case pack =>
    obtain ⟨⟨vs,rest⟩,pop,eq⟩ := bind_ok ok
    cases eq
    obtain ⟨bound,out⟩ := h.args pop
    exact out.pushed (.record (by simpa [Values] using bound) (packed rfl pop))
  case field =>
    obtain ⟨⟨v,rest⟩,pop,eq⟩ := bind_ok ok
    obtain ⟨val,out⟩ := h.popped pop
    cases val <;> try contradiction
    rename_i arr valid _
    dsimp only at eq
    split at eq
    · rename_i x hit
      cases eq; exact out.pushed (valid _ (Array.mem_of_getElem? hit))
    · contradiction
  case binary =>
    obtain ⟨⟨_,_⟩,first,rest⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,second,last⟩ := bind_ok rest
    obtain ⟨_,op,eq⟩ := bind_ok last
    cases eq
    exact ((h.integer first).integer second).pushed (number op)
  case get =>
    split at ok
    · rename_i x hit; cases ok; exact h.pushed (h.vars hit)
    · contradiction
  case set | ret | drop =>
    obtain ⟨⟨v,r⟩,pop,eq⟩ := bind_ok ok
    obtain ⟨val,out⟩ := h.popped pop
    cases eq
    first
    | exact out
    | exact ⟨out.stack,out.vars.insert val,out.result,out.trees⟩
    | exact ⟨out.stack,out.vars,fun _ eq => by cases eq; exact val,out.trees⟩
  all_goals
    repeat' first
    | contradiction
    | (cases ok; first | exact h.same rfl rfl rfl rfl
                       | exact h.pushed .scalar | exact h.pushed .bytes | exact h.pushed (overflow _))
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; cases eq
       exact (h.awaited wait).same rfl rfl rfl rfl)
    | (obtain ⟨⟨z,rr⟩,pop,k⟩ := bind_ok ok; clear ok
       first
       | have h := h.integer pop; try dsimp only at k
         revert k; intro ok
       | have h := (h.popped pop).2; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | split at ok

theorem basic {ps : Array Procedure} {d op run} (h : Sourced ps f) (atOp : Listed ps op)
    (plain : ordinary op) (ok : executeOp ps d run f op = .ok g) : Sourced ps g :=
  h.basic_with atOp plain (fun _ _ _ _ _ _ _ impossible => impossible.elim) ok

end Sourced
end Accord.Run.Origin
