import Accord.IR.CallStack

/-! 对正常到达的出口，检查返回标记、返回值和栈清空。
    栈高取上界，是否已有结果取所有分支的交集。 -/
namespace Accord.ReturnControl

structure State where
  level : Nat := 0
  value : Bool := false

def result (ready : Bool) : Op → Bool
  | .ret => true
  | _ => ready

def advance (s : State) (op : Op) : State :=
  ⟨CallStack.height s.level op,result s.value op⟩

def pop (s : State) : State := {s with level := s.level-1}

def below (s t : State) : Bool :=
  decide (s.level ≤ t.level) && (!t.value || s.value)

def join (s t : State) : State := ⟨max s.level t.level,s.value && t.value⟩

abbrev Result := Option (Option State)

def merge : Result → Result → Result
  | some none,b | b,some none => b
  | some (some s),some (some t) => some (some (join s t))
  | _,_ => none

def returns (s : State) := s.level == 0 && s.value

def back (s : State) : Result → Bool
  | some none => true
  | some (some x) => below x s
  | none => false

def scan (base : Option State) (s : State) : Code → Result
  | .block ops => some (some (ops.foldl advance s))
  | .exit .returned => if returns s then some none else none
  | .exit _ => if base.any (below s) then some none else none
  | .seq a b =>
    match scan base s a with
    | some (some mid) => scan base mid b
    | x => x
  | .branch a b => merge (scan base (pop s) a) (scan base (pop s) b)
  | .loop test body =>
    let t := pop (test.foldl advance s)
    if below t s && back s (scan (some s) t body) then some (some s) else none

def complete : Result → Bool
  | some none => true
  | _ => false

def check (p : Procedure) : Bool :=
  complete (scan none {} p.code)

end Accord.ReturnControl
