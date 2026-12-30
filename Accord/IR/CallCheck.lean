import Accord.IR.ExitPorts

/-! 直接调用必须和最终过程表里的签名相符。独占堆参数不可与同一
    实参的另一处使用重叠，任意多个只读实参可以同名。 -/
namespace Accord.CallCheck

def Separate (a b : Passing × Nat) : Prop :=
  a.1.heap → b.1.heap → a.2 = b.2 → a.1.exclusive = false ∧ b.1.exclusive = false

instance (a b : Passing × Nat) : Decidable (Separate a b) := by
  unfold Separate
  infer_instance

def check (ps : Array Procedure) : Op → Bool
  | .invoke t args target _ _ =>
    match ps.find? (·.name == t.text) with
    | none => false
    | some p => args.map Prod.fst == p.modes && target.isSome == p.output.isSome &&
        decide (args.Pairwise Separate)
  | _ => true

-- 函数值可能先经过捕获、记录或堆再到达 apply。构造时就按空帧检查实际目标。
def closure (ps : Array Procedure) : Op → Bool
  | .function name _ | .worker _ name => (ps.find? (·.name == name)).any ExitPorts.standalone
  | _ => true

end Accord.CallCheck
