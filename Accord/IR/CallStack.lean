import Accord.IR.Instructions

/-! 普通参数从值栈中取出。只跟踪成功执行后栈高度的下界，不推断值的内容。
    借读、独占、移交和标量写回都不占用实参栈。 -/
namespace Accord.CallStack

def need : Op → Nat
  | .invoke _ args .. => args.countP (·.1 == .value)
  | .function _ n => n
  | .apply _ n => n+1
  | _ => 0

def storage (n : Nat) : StorageOp → Nat
  | .arraySet => n - 2
  | .byte | .initialize .. | .arrayGet _ | .request | .valid => n - 1
  | .reserve => n + 1
  | .arrayRepeat .. | .size | .alignment | .child .. | .packValue _ | .unpackValue _ | .inspect .. => n

def height (n : Nat) : Op → Nat
  | .text (.literal _) | .push _ | .get _ | .available | .worker .. | .mem (.read _) _ => n + 1
  | .set _ | .drop | .mem (.write ..) _ | .mem (.create ..) _ | .fresh .. | .acquire .. | .ret
  | .binary .. | .floating _ (.binary _) | .text .byteAt => n - 1
  | .apply _ k => n - k
  | .function _ k | .pack k => n - k + 1
  | op@(.invoke _ _ target fields _) =>
    n - need op + if target.isSome || fields.isSome then 0 else 1
  | .storage op => storage n op
  | .convert .. | .text .length | .field _ | .floating .. | .mem .. | .port .. | .host ..
  | .elements .. | .inactive .. | .gather .. | .launch .. | .vacant .. | .duplicate ..
  | .seal .. | .openCell .. => n

def block (n : Nat) : List Op → Option Nat
  | [] => some n
  | op::ops => if need op ≤ n then block (height n op) ops else none

-- 顺序块可以共用已压入的实参。条件本身消耗一个值，分支只承诺共同下界。
-- 循环可以执行零次或多次，不假定任何一轮留下额外参数。
def scan (n : Nat) : Code → Option Nat
  | .block xs => block n xs
  | .exit _ => some n
  | .seq a b => (scan n a).bind fun k => scan k b
  | .branch a b => do
    let x ← scan (n-1) a
    let y ← scan (n-1) b
    return min x y
  | .loop test body => do
    let m ← block 0 test
    let _ ← scan (m-1) body
    return 0

def check (p : Procedure) : Bool := (scan 0 p.code).isSome

end Accord.CallStack
