import Accord.IR.ReturnCheck
import Accord.IR.Access

/-! 完整路径上的 E 投影已经闭合。只需核对未在物理帧执行的 port 指令，
    无需为普通操作再维护一份槽表。按重数核对名字，允许不同只读形参同槽。 -/
namespace Accord.ExitPorts
open SHITalgebra

def parameters (keep : Passing → Bool) (i : Nat) : List Passing → List Nat
  | [] => []
  | m::ms =>
    let tail := parameters keep (i+1) ms
    if keep m then i::tail else tail

def returned (m : Passing) := m == .shared || m == .owned

def expected (p : Procedure) := parameters returned 1 p.modes ++ p.output.toList

structure State where
  plus : List Nat
  minus : List Nat := []
  fields : List Nat := []

def start (p : Procedure) : State := {plus := parameters Passing.heap 1 p.modes}

def advance (s : State) : Op → State
  | .port (.create x ..) => {s with minus := x::s.minus}
  | .port (.free x) => {s with plus := x::s.plus}
  | .port (.move x y) => {s with plus := x::s.plus, minus := y::s.minus}
  | .gather xs => {s with fields := ResultPorts.owners xs}
  | _ => s

-- 左右都可能有尚未约掉的同名收支，不能逐列比较原始列表。
def equal (a b : State) : Bool :=
  (a.plus ++ b.minus).isPerm (b.plus ++ a.minus) && a.fields.isPerm b.fields

def complete (out : List Nat) (s : State) : Bool :=
  let claims := out ++ s.fields
  s.plus.isPerm (s.minus ++ claims) && decide claims.Nodup

abbrev Result := Option (Option State)

def merge : Result → Result → Result
  | some none, b | b, some none => b
  | some (some a), some (some b) => if equal a b then some (some a) else none
  | _, _ => none

def accepts (ok : State → Bool) : Result → Bool
  | some none => true
  | some (some s) => ok s
  | none => false

-- 跳出和继续都要恢复循环入口。真正返回的路径当场核对，
-- 不要求两个分支用相同的局部名字准备结果。
def scan (out : List Nat) (base : Option State) (s : State) : Code → Result
  | .block xs => some (some (xs.foldl advance s))
  | .exit .returned => if complete out s then some none else none
  | .exit _ => if base.any (equal s) then some none else none
  | .seq a b =>
    match scan out base s a with
    | some (some mid) => scan out base mid b
    | r => r
  | .branch a b => merge (scan out base s a) (scan out base s b)
  | .loop test body =>
    if equal (test.foldl advance s) s && accepts (equal s) (scan out (some s) s body)
    then some (some s) else none

-- 无模拟实现且无可选句柄的 host 必定中断。声明仍由 E 和权限检查核对。
-- 只承认实际首先执行的操作，带句柄的清理在未激活时可能跳过。
def stops : Code → Bool
  | .block (.host s none :: _) => s.model.isEmpty
  | .seq a _ => stops a
  | _ => false

def balanced (p : Procedure) : Bool :=
  accepts (complete (expected p)) (scan (expected p) none (start p) p.code)

def crosses (p : Procedure) :=
  p.output.isSome || p.modes.any Passing.heap || (ReturnCheck.first p.code).isSome

-- 共享默认堆时 0 号名字来自调用者。port 仍可描述它，物理操作不能写它。
def protects (p : Procedure) := !crosses p || p.code.allOps (Lower.respects [] [0])

def check (p : Procedure) := protects p && (stops p.code || balanced p)

-- 独立入口可以在内部使用端口，但没有接收资源的外层调用者。
def ordinary : Op → Bool
  | .gather xs => (ResultPorts.owners xs).isEmpty
  | _ => true

def standalone (p : Procedure) :=
  (start p).plus.isEmpty && (expected p).isEmpty && p.code.allOps ordinary

def Main (ps : Array Procedure) : Prop :=
  ∃ p, ps.find? (·.name == "main") = some p ∧ standalone p

/-- 只在构造可执行程序时要求主入口。库和独立片段不受影响。 -/
def main (ps : Array Procedure) : Check (PLift (Main ps)) := do
  match found : ps.find? (·.name == "main") with
  | none => throw "缺少 main"
  | some p =>
    if valid : standalone p then return ⟨p,found,valid⟩
    else throw "MAIN_PORT: 独立入口不能接收或交出堆资源"

end Accord.ExitPorts
