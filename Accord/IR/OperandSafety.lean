import Accord.IR.ActiveCalls

/-! 整槽操作只关心标量与可追踪的回调。其余类型折叠为 opaque。
    固定槽的创建另要求尚未改变初始堆。 -/
namespace Accord.OperandSafety

def stored : StorageOp → Nat
  | .reserve => 3
  | .request | .valid | .initialize .. | .packValue .. | .size | .alignment | .byte | .arrayGet _ => 1
  | _ => 0

end Accord.OperandSafety

namespace Accord.OperandSafety.Calls

inductive Mark where
  | opaque
  | scalar
  | worker
  | closure (name : String) (count : Nat)
  deriving DecidableEq, Inhabited, Repr

abbrev Names := List (Nat × Mark)

structure Claim where
  params : Names := []
  scalar : Bool := false
  branch : Bool := false
  deriving BEq, Inhabited, Repr

structure Table where
  claims : List (String × Claim)
  fields : List Nat
  tag : Int
  deriving BEq, Inhabited, Repr

def claim (t : Table) (name : String) := (t.claims.lookup name).getD {}

structure Row where
  stack : List Mark := []
  vars : Names := []
  entry : Bool := false
  fresh : Bool := false
  test : Active.Mark := .clear
  facts : Active.Facts := []
  guarded : Option (Nat × Nat) := none
  deriving Inhabited

def Row.top (s : Row) := s.stack.headD .opaque

def starts (t : Table) (p : Procedure) : Row := {entry := true, fresh := true, vars := (claim t p.name).params}

end Accord.OperandSafety.Calls
