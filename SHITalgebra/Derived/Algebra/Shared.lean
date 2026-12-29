import SHITalgebra.Derived.Algebra.Borrow
import SHITalgebra.Derived.Borrow.SharedAlias

/-! 纯共享借用的整槽表示。编码只依赖代码和词法别名，不读取入口所有者表。 -/
namespace SHITalgebra.Owner.SharedAlias
open Borrow

-- 仅用于给出已有代数中的代表。往返不发出槽指令，权限冲突用恒拒绝表示。
def encode (links : Links) : Code → List Instr
  | .atom i => match rewrite links i with
    | some j => [j]
    | none => [.move 0 0]
  | .seq u v => encode links u ++ encode links v
  | .borrow .shared x y body =>
    let r := root links x
    if links.lookup y == none then
      [.move r y, .move y r] ++ encode ((y, r) :: links) body
    else [.move 0 0]
  | .borrow .excl .. => [.move 0 0]

-- 纯共享的有限别名表与一般词法权限产生逐条相同的代表。
private theorem same {links : Links} {l : Loans} (ok : Matches links l)
    (b : Code) (shared : onlyShared b) : encode links b = represent l b := by
  induction b generalizing links l with
  | atom i => cases h : rewrite links i <;> simp [encode, represent, ok.atom, h]
  | seq a b left right =>
    obtain ⟨ha, hb⟩ := shared
    simp [encode, represent, left ok ha, right ok hb]
  | borrow m x y body ih =>
    obtain ⟨rfl, h⟩ := shared
    simp only [encode, represent, permitted, ok.read, Bool.and_true]
    simp only [ok.alias, ok.root_eq, ih (ok.extend _ y) h]

theorem encode_eq_represent (b : Code) (shared : onlyShared b) :
    encode [] b = represent {} b :=
  same Matches.empty b shared

-- 编码可先于任何入口分析。原编译器只在通过授权后才生成所有者指令。
theorem encode_lower (e : Env) (b : Code) (shared : onlyShared b) :
    lower e (encode [] b) = (compile {} e b).bind (fun result => lower e result.2) := by
  rw [encode_eq_represent b shared, represent_lower]

theorem encode_eval {α : Type} (step : α → Op → Option α) (e : Env) (s : α)
    (b : Code) (shared : onlyShared b) :
    evalWith step e s (encode [] b) =
      (compile {} e b).bind (fun result => evalWith step e s result.2) := by
  rw [encode_eq_represent b shared, represent_eval]

-- 不需要扩充 Action。入口的条件恒等变换与借用体相乘。
open Algebra

theorem shared_action (links : Links) (x y : Name) (body : Code) :
    denote (encode links (.borrow .shared x y body)) =
      if links.lookup y == none then
        let r := root links x
        (denote [.move r y] * denote [.move y r]) * denote (encode ((y, r) :: links) body)
      else 0 := by
  cases h : links.lookup y with
  | some z => simp [encode, h, impossible]
  | none =>
    simp only [encode, h, beq_self_eq_true, ite_true, denote_append]
    rw [← denote_append [.move (root links x) y] [.move y (root links x)]]
    rfl

theorem graph_iff (a d : State) {t : Table} (ok : OwnOK a.val t)
    (b : Code) (shared : onlyShared b) :
    (denote (encode [] b)).graph a d ↔
      ∃ u, ((compile {} a.val b).bind fun result =>
        evalWith Table.step a.val t result.2) = some (d.val, u) := by
  rw [encode_eq_represent b shared]
  exact Borrow.graph_iff {} a d ok b

-- 固定所有者表时，读与写在空权限环境下作用相同，在共享块内可区分。
namespace Witness
def underLoan (body : Code) : List Instr :=
  encode [] (.borrow .shared 1 2 body)

def start : List Instr := [.create 1 8 7]
end Witness
open Witness

theorem read_write_separated :
    denote [.write 1 0] = denote [.read 1] ∧
    denote (encode [] (.borrow .shared 1 2 (.atom (.write 1 0)))) ≠
    denote (encode [] (.borrow .shared 1 2 (.atom (.read 1)))) := by
  refine ⟨write_eq_read 1 0, fun eq => ?_⟩
  have same := congrArg (fun f => denote start * f) eq
  rw [← denote_append, ← denote_append] at same
  have h := (denote_eq_iff _ _).mp same empty {} empty_ok [] (by decide)
  exact Bool.noConfusion h

-- 即便只考虑单条指令，也无法给已忘掉读写差异的 Action 事后套一层共享借用。
theorem no_shared_wrapper :
    ¬ ∃ wrap : Algebra.Action → Algebra.Action, ∀ i : Instr,
      wrap (denote [i]) = denote (encode [] (.borrow .shared 1 2 (.atom i))) := by
  rintro ⟨wrap, spec⟩
  apply read_write_separated.2
  rw [← spec, ← spec, read_write_separated.1]

end SHITalgebra.Owner.SharedAlias
