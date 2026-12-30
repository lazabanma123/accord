import Accord.IR.Activation

/-! 在复合返回值中同时保留已知整数和可能为空的资源位置。
    分支只按真实的整数比较排除与该路径矛盾的返回情况。 -/
namespace Accord.Active
open FrameInputs Activation

abbrev Fields := List (Nat × Ty)
abbrev Call := String × Nat
abbrev Facts := List (Nat × Int)
abbrev Cell := Option Int × Bool
abbrev Row := Option (List Cell)

structure Table where
  holes : List Call := []
  rows : List (String × Row) := []
  deriving BEq

def Table.inputs (table : Table) (name : String) :=
  table.holes.filterMap fun (t,i) => if name == t then some i else none

def Table.results (table : Table) (name : String) : List Row :=
  table.rows.filterMap fun (t,r) => if name == t then some r else none

def sends (name : String) (holes : List Nat) : Nat → List (Passing × Nat) → List Call
  | _, [] => []
  | i, (m,x)::rest =>
    let tail := sends name holes (i+1) rest
    if m.heap && holes.contains x then (name,i)::tail else tail

def calls (holes : List Nat) : Op → List Call
  | .invoke t args .. => sends t.text holes 1 args
  | _ => []

structure Case where
  holes : List Nat := []
  facts : Facts := []

def keep (writes : List Nat) (facts : Facts) : Facts :=
  facts.filter fun (x,_) => !writes.contains x

-- 逐列换成接收方的变量名。同名标量以后一次写入为准。
def rename : Fields → List Cell → Case
  | (k,t)::xs,(v,b)::vs =>
    let tail := rename xs vs
    if t.resource then
      if b then {tail with holes := k::tail.holes} else tail
    else match v with
      | some n =>
        if (columns xs).contains k then tail else {tail with facts := (k,n)::tail.facts}
      | none => tail
  | _,_ => {}

def receive (xs : Fields) : Row → Case
  | none => {holes := ResultPorts.owners xs}
  | some cells => rename xs cells

inductive Mark where
  | clear
  | literal (n : Int)
  | read (k : Nat)
  | compare (k : Nat) (n : Int)
  | decision (k : Nat) (n : Int)

structure State where
  holes : List Nat := []
  facts : Facts := []
  cases : List Case := [{}]
  top : Mark := .clear
  row : Row := none

def State.possible (s : State) := s.holes ++ s.cases.flatMap Case.holes

def cell (s : State) (k : Nat) (t : Ty) : Cell :=
  if t.resource then (none,s.possible.contains k) else (s.facts.lookup k,false)

def mark (s : State) : Op → Mark
  | .get k => .read k
  | .push n =>
    match s.top with
    | .read x => .compare x n
    | _ => .literal n
  | .binary _ .eq _ =>
    match s.top with
    | .compare x n => .decision x n
    | _ => .clear
  | _ => .clear

def constants (s : State) (op : Op) : Facts :=
  let rest := keep (writes op) s.facts
  match op with
  | .set x => match s.top with
    | .literal n => (x,n) :: rest
    | _ => rest
  | _ => rest

def retain : Op → Bool
  | .invoke .. | .apply .. | .gather .. => false
  | _ => true

def rowAfter (s : State) (op : Op) : Row :=
  match op with
  | .gather fields => some (fields.map fun (x,t) => cell s x t)
  | _ =>
    if retain op && (writes op).isEmpty && (added s.possible op).isEmpty then s.row
    else none

def regular (s : State) (op : Op) : State :=
  { holes := added s.possible op ++ s.holes
    facts := constants s op
    cases := s.cases.map fun c => {c with facts := keep (writes op) c.facts}
    top := mark s op
    row := rowAfter s op }

def advance (table : Table) (s : State) (op : Op) : State :=
  match op with
  | .invoke t args _ fields _ =>
    { holes := returned args ++ s.possible
      cases := (table.results t.text).map (receive (fields.getD [])) }
  | _ => regular s op

def consistent (k : Nat) (n : Int) (left : Bool) (c : Case) :=
  c.facts.all fun (x,v) => x != k || (v == n) == left

def choose (s : State) (left : Bool) : State :=
  match s.top with
  | .decision x n => {s with cases := s.cases.filter (consistent x n left), top := .clear}
  | _ => {s with top := .clear}

end Accord.Active
