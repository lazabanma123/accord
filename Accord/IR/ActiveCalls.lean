import Accord.IR.ActiveArgs

/-! 从所有直接调用提出各过程可能收到的空列，从每个返回出口提出可能输出的各组列。
    推测只用于寻找候选表。逐过程复核才提供证明，递归调用也用同一张表复核。 -/
namespace Accord.Active
open Activation

structure Report where
  post : State
  calls : List Call := []
  results : List Row := []
  closed : Bool := true
  -- 只合并实际 return 处的可能空列，不拿分支汇合后的状态判断返回值。
  exits : List Nat := []

def block (table : Table) : State → List Op → Report
  | s, [] => { post := s }
  | s, op::ops =>
    let r := block table (advance table s op) ops
    {r with calls := calls s op ++ r.calls}

def combine (x y : Report) (post : State) : Report :=
  ⟨post,x.calls ++ y.calls,x.results ++ y.results,x.closed && y.closed,x.exits ++ y.exits⟩

def join (x y : State) : State :=
  {holes := (x.possible ++ y.possible).eraseDups}

def targets : Op → List Nat
  | .mem (.move _ y) _ | .duplicate _ y .. => [y]
  | op => added [] op

def allTargets : Code → List Nat
  | .block ops => ops.flatMap targets
  | .seq a b | .branch a b => allTargets a ++ allTargets b
  | .loop test b => test.flatMap targets ++ allTargets b
  | .exit _ => []

def bound (s : State) (test : List Op) (body : Code) :=
  (s.possible ++ allTargets (.loop test body)).eraseDups

def within (s : State) (limit : List Nat) := s.possible.all limit.contains

def scan (table : Table) (limit : List Nat) (s : State) : Code → Report
  | .block ops => block table s ops
  | .exit .returned => { post := s, results := [s.row], exits := s.possible }
  | .exit _ => { post := s, closed := within s limit }
  | .seq a b =>
    let x := scan table limit s a
    let y := scan table limit x.post b
    combine x y y.post
  | .branch a b =>
    let x := scan table limit (choose s true) a
    let y := scan table limit (choose s false) b
    combine x y (join x.post y.post)
  | .loop test body =>
    let xs := bound s test body
    let r := block table {holes := xs} test
    let c := scan table xs {holes := xs} body
    {post := {holes := xs}, calls := r.calls ++ c.calls, results := c.results, exits := c.exits,
     closed := c.closed && within r.post xs && within c.post xs}

def report (table : Table) (p : Procedure) :=
  scan table [] (table.start p.name) p.code

def validate (table : Table) (p : Procedure) : Bool :=
  let r := report table p
  let live := !(p.output.any r.exits.contains) ||
    (checked p && !(demand p).any (table.inputs p.name).contains)
  live &&
    r.closed && r.calls.all table.entries.contains && r.results.all (table.results p.name).contains

def generate (ps : Array Procedure) (table : Table) : Table :=
  ps.foldl (fun acc p =>
    let r := report table p
    { entries := r.calls.eraseDups ++ acc.entries,
      rows := (r.results.eraseDups.map (p.name,·)) ++ acc.rows }) {}

def propose (ps : Array Procedure) (s : Table) : Nat → Table
  | 0 => s
  | n+1 =>
    let t := generate ps s
    if t == s then s else propose ps t n

-- 一轮先传入实参，下一轮才可能回传结果。预算只限制候选搜索，
-- 到达上限仍要复核全表，绝不把超时当成证明。
def infer (ps : Array Procedure) :=
  let steps := ps.foldl (fun n p => n + 1 + p.modes.countP Passing.heap) 1
  propose ps {} (2*steps)

def check (ps : Array Procedure) : Bool :=
  let table := infer ps
  ps.all (validate table)

end Accord.Active
