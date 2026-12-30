import Accord.IR.ExitPorts

/-! 在每个实际资源动作前核对端口差额。形参在帧内已经存在，
    port 只改变投影，不能单凭它构造可以读取的物理对象。
    循环无需展开，充分性证明见 Accord.Proof.PortScan。 -/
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

def operands : Owner.Instr → List Nat
  | .move i j => [i,j]
  | .read i | .write i _ | .free i | .create i .. => [i]

-- 包括默认堆的名字 0。投影提示中的槽号不是名字，移动需核对两端。
def mentioned : Op → List Nat
  | op@(.invoke ..) => (op.effects.filterMap requiresName).map Prod.fst
  | .port .. => []
  | op => op.effects.flatMap operands

def names : Code → List Nat
  | .block xs => xs.flatMap mentioned
  | .branch l r | .seq l r => names l ++ names r
  | .loop test body => test.flatMap mentioned ++ names body
  | .exit _ => []

def bump (i : Nat) (xs : List Op) := net i (xs.flatMap ports)

/-- 检查从当前差额进入基本块，使用该名字的实际操作之前差额是否为零。 -/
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

-- 直接入口是否共享调用者的默认堆由参数和返回布局决定。
-- 通过函数值进入同一过程时仍然单独核对空帧。
def checkOne (ps : Array Procedure) (p : Procedure) : Bool :=
  check (inputs p.modes (ExitPorts.crosses p)) p.code &&
    (check (fun _ => 0) p.code || !usesEmpty ps p.name)

def audit (ps : Array Procedure) := ps.all (checkOne ps)

end PortScan
end Accord
