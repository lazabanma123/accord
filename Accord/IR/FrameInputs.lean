import Accord.IR.Access
import Accord.IR.PortScan

/-! 记录调用、归还和装入前必须确定的两个事实。默认堆确实由调用者传入或已在
    本帧创建，普通写回实参、返回列和装入字段已经有值。端口指令本身不初始化物理帧。 -/
namespace Accord.FrameInputs

structure State where
  heap : Bool := false
  vars : Std.HashSet Nat := {}

/-- 只有每一条入口都提供堆时才可直接依赖它。闭包和主入口从独立堆开始。 -/
def grants (p : Procedure) : Op → Bool
  | .invoke t args _ fields _ =>
    t.text != p.name || fields.isSome || p.output.isSome || args.any (·.1.heap)
  | _ => true

def initial (ps : Array Procedure) (p : Procedure) : State :=
  if p.name == "main" then {} else
  {heap := !PortScan.usesEmpty ps p.name && ps.all (fun q => q.code.allOps (grants p))
   vars := .ofList ((List.range (min p.arity p.modes.length)).filterMap fun i =>
     if p.modes[i]?.any Passing.heap then none else some (i+1))}

def columns (xs : List (Nat × Ty)) :=
  xs.filterMap fun (id,ty) => if ty.resource then none else some id

def writes : Op → List Nat
  | .set x | .elements (.get _ x _) _ => [x]
  | .invoke _ _ _ cols _ => columns (cols.getD [])
  | .openCell _ cols _ => columns cols
  | .elements (.take _ x t _) _ => columns [(x,t)]
  | _ => []

-- 普通结果列使新变量可用，写回参数则可能覆盖已经记录的整数。
def updates (args : List (Passing × Nat)) :=
  args.filterMap fun (m,x) => if m == .update then some x else none

def touched : Op → List Nat
  | op@(.invoke _ args ..) => updates args ++ writes op
  | op => writes op

-- 标量必须可读。资源列即便经端口暂交，也不能占用默认堆槽。
def packable (s : State) (fields : List (Nat × Ty)) :=
  fields.all fun (x,t) => if t.resource then s.heap else s.vars.contains x

def require (s : State) : Op → Bool
  | .invoke _ args target fields _ =>
    (!(fields.isSome || target.isSome || args.any (·.1.heap)) || s.heap) &&
      args.all (fun (m,x) => m != .update || s.vars.contains x)
  | .seal _ fields => packable s fields
  | .elements (.append _ x t) _ => packable s [(x,t)]
  | .gather xs => (columns xs).all s.vars.contains
  | _ => true

def root (b : Bool) (op : Op) :=
  match op with
  | .mem (.create 0 0 _) _ => true
  | _ => b && Lower.respects [] [0] op

def advance (s : State) (op : Op) : State :=
  ⟨root s.heap op, s.vars.insertMany (writes op)⟩

def block (s : State) : List Op → Option State
  | [] => some s
  | x::xs => if require s x then block (advance s x) xs else none

-- 顺序只向后传播能继续执行的路径。循环回边和 break 都要保住入口的堆。
-- 变量表只增加绑定，循环外不依赖任何一轮创建的新变量。
abbrev Out := Option (Option State)

def merge : Out → Out → Out
  | some none, y | y, some none => y
  | some (some a), some (some b) => some (some ⟨a.heap && b.heap, a.vars ∩ b.vars⟩)
  | _, _ => none

def scan (s : State) (loopHeap : Bool) : Code → Out
  | .block xs => (block s xs).map some
  | .exit .returned => some none
  | .exit _ => if loopHeap && !s.heap then none else some none
  | .seq a b =>
    match scan s loopHeap a with
    | some (some t) => scan t loopHeap b
    | r => r
  | .branch a b => merge (scan s loopHeap a) (scan s loopHeap b)
  | .loop test body => do
    let t ← block s test
    let u ← scan t s.heap body
    if s.heap && (!t.heap || !(u.all (·.heap))) then none else some (some s)

def check (ps : Array Procedure) (p : Procedure) : Bool :=
  (scan (initial ps p) false p.code).isSome

end Accord.FrameInputs
