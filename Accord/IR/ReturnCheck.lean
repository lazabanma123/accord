import Accord.IR.Instructions

/-! 过程只汇总一次返回列。出口必须在所有返回路径上提供相同的类型序列。
    调用点可指定不同的目标名，空结果列同样需要明确交接。 -/
namespace Accord.ReturnCheck

abbrev Fields := List (Nat × Ty)

def fields : Op → Option Fields
  | .gather xs => some xs
  | _ => none

def first : Code → Option Fields
  | .block xs => xs.findSome? fields
  | .exit _ => none
  | .seq a b | .branch a b => first a <|> first b
  | .loop test body => test.findSome? fields <|> first body

-- 反向检查。fall 和 jump 分别表示正常继续、循环内跳转时，
-- 后续路径是否保证已经有返回列。循环还必须考虑测试一次就离开的路径。
def covers (fall jump : Bool) : Code → Bool
  | .block xs => fall || xs.any (fun op => (fields op).isSome)
  | .exit .returned => false
  | .exit _ => jump
  | .seq a b => covers (covers fall jump b) jump a
  | .branch a b => covers fall jump a && covers fall jump b
  | .loop test body =>
    test.any (fun op => (fields op).isSome) || (fall && covers fall fall body)

def agrees (layout : Option Fields) : Op → Bool
  | .gather xs => ResultPorts.compatible (some xs) layout
  | _ => true

structure View where
  name : String
  layout : Option Fields
  valid : Bool

def view (p : Procedure) : View :=
  let layout := first p.code
  ⟨p.name,layout,(layout.isNone || covers false false p.code) &&
    p.code.allOps (agrees layout)⟩

def check (table : Array View) : Op → Bool
  | .invoke t _ _ expected _ =>
    (table.find? (·.name == t.text)).any fun v =>
      v.valid && ResultPorts.compatible v.layout expected
  | _ => true

end Accord.ReturnCheck
