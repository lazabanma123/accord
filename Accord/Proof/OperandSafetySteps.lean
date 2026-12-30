import Accord.IR.OperandSafety
import Accord.Proof.MemoryReady

/-! 用解释器真实的成功指令解释标量摘要。不要求当前正在检查的下一步成功。 -/
namespace Accord.Run.Entry.Operand
open OperandSafety Physical Acceptance

variable {f g : Frame} {ps : Array Procedure} {d : Nat}

-- 即使入口是共享堆，0 号名字也必须在场，不能冒充空堆执行创建。
def InitialHeap (f : Frame) := f.env 0 = some 0 ∨ ∀ slot, f.heap.data slot = none

def Top : Nat → List Value → Prop
  | 0, _ => True
  | n+1, .scalar _ :: vs => Top n vs
  | _+1, _ => False

private theorem calculated {t k r a b v} (result : binary t k r a b = .ok v)
    (xs : List Value) : Top (if k == .addOverflow then 0 else 1) (v :: xs) := by
  cases k <;> simp [binary] at result ⊢
  all_goals repeat' first | contradiction | trivial | split at result
  all_goals cases result; trivial

theorem binary_top {tk k r} (ok : step ps d f (.binary tk k r) = .ok g) :
    Top (if k == .addOverflow then 0 else 1) g.stack := by
  simp only [step,executeOp] at ok
  obtain ⟨⟨b,m⟩,_,rest⟩ := bind_ok ok
  obtain ⟨⟨a,w⟩,_,res⟩ := bind_ok rest
  obtain ⟨v,ran,eq⟩ := bind_ok res
  cases eq
  exact calculated ran _

theorem storage_top {op} (ok : storageOp f op = .ok g) : Top (stored op) g.stack := by
  simp only [storageOp] at ok
  split at ok
  · trivial
  obtain ⟨⟨v,r⟩,_,rest⟩ := bind_ok ok
  clear ok
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | trivial
    | contradiction
    | (cases rest; trivial)
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | have h := popInt_shape step; try dsimp only at k
         revert k; intro rest
       | have h := pop_shape step; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; trivial)
    | split at rest

-- 缓冲区操作会先验证描述符，再交给后续 write。扩容先写目标再写源。
theorem buffer_top {op l} (ok : Run.elements f op l = .ok g) :
    Top (match op with | .relocate .. => 2 | _ => 1) g.stack := by
  rw [(Entry.elements ok).stack]
  unfold Run.elements at ok
  split at ok
  rename_i block offset shape
  split at ok
  all_goals try contradiction
  rename_i raw atOffset
  obtain ⟨i,src,rest⟩ := bind_ok ok
  clear ok
  cases op <;> dsimp only at rest shape <;> cases shape
  case relocate.refl =>
    split at rest
    all_goals try contradiction
    obtain ⟨_,_,eq⟩ := bind_ok rest
    split at eq
    all_goals try contradiction
    rename_i hd tail stk
    rw [stk] at atOffset ⊢
    cases tail with
    | nil => contradiction
    | cons v vs => cases atOffset; trivial
  all_goals
    cases stk : f.stack with
    | nil => simp [stk] at atOffset
    | cons v vs => rw [stk] at atOffset; cases atOffset; trivial

end Accord.Run.Entry.Operand
