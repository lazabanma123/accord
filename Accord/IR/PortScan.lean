import Accord.IR.Instructions

/-! 按直接调用涉及的资源名字核对端口。指令树只需静态扫描，循环无需展开。
    入口处已装入的形参与只影响投影的 port 指令形成差额。在调用实际用到某个
    名字时，该名字的差额必须为零。充分性证明见 Accord.Proof.PortScan。 -/
namespace Accord
open SHITalgebra

namespace NameBalance

def unit (i x : Nat) : Int := if i = x then 1 else 0

def change (i : Nat) : Owner.Instr → Int
  | .create x .. => unit i x
  | .move x y => unit i y - unit i x
  | .free x => - unit i x
  | .write .. | .read .. => 0

def net (i : Nat) (xs : List Owner.Instr) : Int := (xs.map (change i)).sum

/-- 调用摘要只产生读、写、撤销、接收四种动作。 -/
def requiresName : Owner.Instr → Option (Nat × Int)
  | .create x .. => some (x,0)
  | .read x | .write x _ | .free x => some (x,1)
  | .move .. => none

def ports : Op → List Owner.Instr
  | .port p => [p]
  | _ => []

end NameBalance

namespace PortScan
open NameBalance

def mentioned : Op → List Nat
  | op@(.invoke ..) => (op.effects.filterMap requiresName).map Prod.fst
  | _ => []

def names : Code → List Nat
  | .block xs => xs.flatMap mentioned
  | .branch l r | .seq l r => names l ++ names r
  | .loop test body => test.flatMap mentioned ++ names body
  | .exit _ => []

def bump (i : Nat) (xs : List Op) := net i (xs.flatMap ports)

/-- 检查从当前差额进入基本块，每个直接调用使用该名字时的差额是否为零。 -/
def block (i : Nat) (v : Int) : List Op → Bool
  | [] => true
  | op :: rest => (!((mentioned op).contains i) || v == 0) &&
      block i (v - net i (ports op)) rest

-- none 表示核对失败。some none 表示所有路径都提前跳走，不向后传播。
abbrev Checkpoint := Option (Option Int)

def merge : Checkpoint → Checkpoint → Checkpoint
  | some none, y | y, some none => y
  | some (some x), some (some y) => if x == y then some (some x) else none
  | _, _ => none

def compatible (v : Int) : Checkpoint → Bool
  | some (some x) => x == v
  | some none => true
  | none => false

def scan (i : Nat) (v loopStart : Int) : Code → Checkpoint
  | .block xs => if block i v xs then some (some (v - bump i xs)) else none
  | .exit .returned => some none
  | .exit _ => if v == loopStart then some none else none
  | .seq left right =>
    match scan i v loopStart left with
    | some (some x) => scan i x loopStart right
    | y => y
  | .branch left right => merge (scan i v loopStart left) (scan i v loopStart right)
  | .loop test body =>
    if block i v test && bump i test == 0 && compatible v (scan i v v body) then
      some (some v)
    else none

def check (entry : Nat → Int) (p : Code) :=
  (names p).eraseDups.all fun i => (scan i (entry i) 0 p).isSome

def inputs (modes : List Passing) (cross : Bool) : Nat → Int
  | 0 => if cross then 1 else 0
  | i+1 => if modes[i]?.any Passing.heap then 1 else 0

/-- 函数值和任务指令中显式出现的目标，另需按空帧检查。 -/
def usesEmpty (ps : Array Procedure) (name : String) : Bool :=
  name == "main" || ps.any fun p => !(p.code.allOps fun
    | .function n _ | .worker _ n => n != name
    | _ => true)

def checkOne (ps : Array Procedure) (p : Procedure) : Bool :=
  check (inputs p.modes false) p.code && check (inputs p.modes true) p.code &&
    (check (fun _ => 0) p.code || !usesEmpty ps p.name)

def audit (ps : Array Procedure) := ps.all (checkOne ps)

end PortScan
end Accord
