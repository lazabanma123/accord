import Accord.Optimization.C11LoopView
import Accord.Optimization.C11Bound

/-! 在通过 LoopView 的紧凑帧上识别无符号 i < limit。资源、值槽和被调方的参数分别检查。 -/
namespace Accord.C11.LoopBound

structure Scan where
  index : Nat
  limit : Nat
  length : Nat

private def Scan.protects (s : Scan) (id : Nat) :=
  id == s.index || id == s.limit || id == s.length

-- 只在快版的被调过程中消去第 3 个参数与第 2 个参数的原比较。
def lengthTest : List Op → Bool
  | [.get 3, .get 2, .binary _ .ge r] => r.lo == 0
  | _ => false

-- LoopView 已检查资源端口和融合块。下标必须来自参数 3，
-- 参数 2 的 update 仅为原值写回，两个参数全程保持不变。
private def accessor (p : Procedure) (write : Bool) : Bool :=
  p.numbers.ids.contains 2 && p.numbers.ids.contains 3 &&
    p.code.allOps fun op => match op with
      | .set x => x != 2 && x != 3
      | .elements (.get 1 dst 3) _ => !write && dst != 2 && dst != 3
      | .elements (.set 1 3 _) _ => write
      | .elements .. => false
      | _ => true

-- value 的编号是占位符。用紧邻调用的两条入栈指令恢复来源。
private def source (ps : Array Procedure) (index : Nat) : List Op → Option Nat
  | [.get len, .get i, .invoke t [(.shared, _), (.value, _), (.value, _)] none _ _] => do
    guard (i == index)
    let p ← ps.find? (·.name == t.text)
    guard (accessor p false)
    return len
  | [.get i, .get _, .invoke t [(.owned, _), (.update, len), (.value, _), (.value, _)] none _ _] => do
    guard (i == index)
    let p ← ps.find? (·.name == t.text)
    guard (accessor p true)
    return len
  | _ => none

private def firstLength (ps : Array Procedure) (i : Nat) : Code → Option Nat
  | .seq (.block []) b => firstLength ps i b
  | .seq (.block xs) _ | .block xs => source ps i xs
  | _ => none

private def blockOK (ps : Array Procedure) (s : Scan) (xs : List Op) : Bool := Id.run do
  let mut prev : List Op := []
  for op in xs do
    match op with
    | .set x => if s.protects x then return false
    | .invoke _ _ _ outputs _ =>
      if outputs.any (·.any fun f => s.protects f.1) then return false
      if source ps s.index (prev.reverse ++ [op]) != some s.length then return false
    | .gather fs => if fs.any (fun f => s.protects f.1) then return false
    | _ => pure ()
    prev := op :: prev.take 1
  return true

private def invariant (ps : Array Procedure) (s : Scan) : Code → Bool
  | .block xs => blockOK ps s xs
  | .seq a b | .branch a b => invariant ps s a && invariant ps s b
  | .exit _ => true
  | .loop .. => false

-- 唯一允许的下标赋值是整个循环体末尾的无符号受检加一。
-- 仍执行原加法。成功后新值非负，下一轮重新判断 i < limit。
private def tailOK (ps : Array Procedure) (s : Scan) : Code → Bool
  | .seq a (.block []) => tailOK ps s a
  | .seq a b => invariant ps s a && tailOK ps s b
  | .block [.get i, .push 1, .binary _ .add r, .set j] =>
    i == s.index && j == i && r.lo == 0
  | _ => false

-- 调用者必须先通过 LoopView.certify。首次条件成功后还要检查两种实际长度。
def refine? (ps : Array Procedure) (test : List Op) (body : Code) : Option Scan :=
  match test with
  | [.get index, .get limit, .binary _ .lt r] => do
    guard (r.lo == 0)
    let len ← firstLength ps index body
    guard (index != limit && index != len && len != limit)
    let s : Scan := ⟨index, limit, len⟩
    guard (tailOK ps s body)
    return s
  | _ => none

-- 识别器和布局证明使用同一个条件。slots 只描述无符号值；
-- 从循环条件到实际访问的槽值保持由 blockOK 和 accessor 检查。
def holds (slots : Nat → Nat) : List Op → Prop
  | [.get i, .get n, .binary _ .lt _] => slots i < slots n
  | _ => False

theorem recognized_lt (cert : refine? ps test body = some s) (cond : holds slots test) :
    slots s.index < slots s.limit := by
  unfold refine? at cert
  split at cert
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at cert
    split at cert <;> simp at cert
    obtain ⟨_, _, _, _, rfl⟩ := cert
    exact cond
  · contradiction

theorem certified_dispatch {α : Type} (cert : refine? ps test body = some s)
    (cond : holds slots test) (v : Bound.View) (payload : Nat → Except String α) :
    Bound.dispatch v (slots s.limit) (slots s.index) payload =
      Bound.reference v (slots s.index) payload :=
  Bound.dispatch_eq v (recognized_lt cert cond) payload

end Accord.C11.LoopBound
