import Accord.IR.ActiveArgs

/-! 从所有直接调用提出各过程可能收到的空列，从每个返回出口提出可能输出的各组列。
    推测只用于寻找候选表。逐过程复核才提供证明，递归调用也用同一张表复核。 -/
namespace Accord.Active
open Activation

-- 仅记录真正读取或改写载荷的位置。移动、复制或释放占位为合法操作。
def access : Op → Option Nat
  | .mem (.read x) _ | .mem (.write x _) _ => some x
  | _ => none

def uncertain (s : State) (op : Op) :=
  (access op).toList.filter s.possible.contains

structure Report where
  post : State
  packed : Bool := true
  calls : List Call := []
  results : List Row := []
  -- 只合并实际 return 处的可能空列，不拿分支汇合后的状态判断返回值。
  replies : List Case := []
  exits : List Nat := []
  -- 当前分析暂时无法排除占位的读写名。独立于调用和返回的验收。
  unresolved : List Nat := []

def block (table : Table) : State → List Op → Report
  | s, [] => { post := s }
  | s, op::ops =>
    let r := block table (advance table s op) ops
    {r with packed := packs table s op && r.packed, calls := calls s op ++ r.calls, unresolved := uncertain s op ++ r.unresolved}

def combine (x y : Report) (post : State) : Report :=
  ⟨post,x.packed && y.packed,x.calls ++ y.calls,x.results ++ y.results,x.replies ++ y.replies,x.exits ++ y.exits,
    x.unresolved ++ y.unresolved⟩

-- 路径合流时，原来只在某一侧成立的事实随该行移动。
def alternatives (s : State) : List Case :=
  s.cases.map fun c => ⟨(s.holes ++ c.holes).eraseDups, (s.facts ++ c.facts).eraseDups⟩

def join (x y : State) : State :=
  {cases := (alternatives x ++ alternatives y).eraseDups
   exports := (x.exports ++ y.exports).eraseDups}

-- 循环内调用只可能把摘要列出的形参写成占位。对复合结果保留所有资源列。
def issued (table : Table) (holes : List Nat) : Op → List Nat
  | .invoke t args _ fields _ => writebacks table t.text 1 args ++ ResultPorts.owners (fields.getD [])
  | op@(.openCell ..) | op@(.elements ..) => extracted table op
  | op => added holes op

def targets (table : Table) : Op → List Nat
  | .mem (.move _ y) _ | .duplicate _ y .. => [y]
  | op => issued table [] op

def collect (keys : Op → List Nat) : Code → List Nat
  | .block ops => ops.flatMap keys
  | .seq a b | .branch a b => collect keys a ++ collect keys b
  | .loop test body => test.flatMap keys ++ collect keys body
  | .exit _ => []

-- 先只列出入口和循环中直接产生的占位。如果每个移动和复制也保持这个
-- 上界，就不必把所有目标都列为空列。验证不通过时退回完整的目标集合。
def loopHoles (table : Table) (s : State) (c : Code) : List Nat :=
  let guess := (s.holes ++ collect (issued table []) c).eraseDups
  let possible := guess ++ s.cases.flatMap Case.holes
  if (collect (issued table possible) c).all guess.contains then guess
  else (s.holes ++ collect (targets table) c).eraseDups

-- 不枚举循环次数。写回或重新赋值的标签不能沿用，可能新增占位的列
-- 统一进入上界。其余列保留来自同一行的条件，包括循环外的枚举标签。
def stable (table : Table) (s : State) (c : Code) : State :=
  let out := collect FrameInputs.touched c
  {holes := loopHoles table s c
   facts := keep out s.facts
   cases := (s.cases.map fun row => {row with facts := keep out row.facts}).eraseDups}

def scan (table : Table) (s : State) : Code → Report
  | .block ops => block table s ops
  -- 出口保留应交回的列，但没有继续执行下一条语句的分支。
  | .exit .returned => { post := {cases := [], exports := []}, results := s.exports, replies := alternatives s, exits := s.possible }
  | .exit _ => { post := {cases := [], exports := []} }
  | .seq a b =>
    let x := scan table s a
    let y := scan table x.post b
    combine x y y.post
  | .branch a b =>
    let x := scan table (choose s true) a
    let y := scan table (choose s false) b
    combine x y (join x.post y.post)
  | loop@(.loop test body) =>
    let round := stable table s loop
    let r := block table round test
    let c := scan table round body
    {post := round, packed := r.packed && c.packed, calls := r.calls ++ c.calls, results := c.results, replies := c.replies, exits := c.exits,
      unresolved := r.unresolved ++ c.unresolved}

def report (table : Table) (p : Procedure) :=
  scan table (table.start p.name) p.code

def summarize (p : Procedure) (c : Case) : Case :=
  let holes := c.holes.filter fun i => i != 0 && p.modes[i-1]? == some .owned
  if holes.isEmpty then {} else
    {holes, facts := c.facts.filter fun (i,_) => i != 0 && p.modes[i-1]? == some .update}

def validate (table : Table) (p : Procedure) : Bool :=
  let r := report table p
  let live := !(p.output.any r.exits.contains) ||
    (checked p && !(demand p).any (table.inputs p.name).contains)
  let back := r.exits.all fun i => p.modes.length < i || table.writebacks.contains (p.name,i)
  let paired := r.replies.all fun c => (table.repliesFor p.name).contains (summarize p c)
  (paired && r.packed) && live && back && r.calls.all table.entries.contains &&
    r.results.all (table.results p.name).contains

def generate (ps : Array Procedure) (table : Table) : Table :=
  ps.foldl (fun acc p =>
    let r := report table p
    { bound := table.bound
      tag := table.tag
      writebacks := (r.exits.eraseDups.filter (· ≤ p.modes.length)).map (p.name,·) ++ acc.writebacks
      replies := (((r.replies.map (summarize p)).eraseDups.filter fun c => !c.holes.isEmpty).map (p.name,·)) ++ acc.replies
      entries := r.calls.eraseDups ++ acc.entries,
      rows := (r.results.eraseDups.map (p.name,·)) ++ acc.rows }) {bound := table.bound, tag := table.tag}

def propose (ps : Array Procedure) (s : Table) : Nat → Table
  | 0 => s
  | n+1 =>
    let t := generate ps s
    if t == s then s else propose ps t n

-- 一轮先传入实参，下一轮才可能回传结果。预算只限制候选搜索，
-- 到达上限仍要复核全表，绝不把超时当成证明。
def inferWith (ps : Array Procedure) (bound : Option Nat) (tag : Option Int := none) :=
  let steps := ps.foldl (fun n p => n + 1 + p.modes.countP Passing.heap) 1
  propose ps {bound,tag} (2*steps)

private def cuts : Op → List Nat
  | .openCell _ fields _ => fields.zipIdx.filterMap fun ((_,t),i) =>
    if t.resource then some (fields.length-(i+1)) else none
  | _ => []

-- 先试所有列均为值。若有未激活列，只试实际开箱时使用的前缀边界。
-- 预算耗尽时保留原来的无约束分析。每个候选仍须逐过程证明。
def infer (ps : Array Procedure) : Table := Id.run do
  let full := inferWith ps none
  if ps.all (fun p => (report full p).packed) then return full
  let ns := (ps.toList.flatMap fun p => collect cuts p.code).eraseDups.mergeSort (· ≤ ·)
  for n in ns.take 8 do
    if n == 0 then continue
    let candidate := inferWith ps (some n)
    if ps.all (fun p => (report candidate p).packed) then return candidate
  let weak := inferWith ps (some 0)
  if ps.all (fun p => (report weak p).unresolved.isEmpty) then return weak
  -- 从已有返回行提议候选。实际装箱、拆箱、追加和修改仍逐处复核。
  let tags := weak.rows.filterMap fun (_,r) => do
    let cells ← r
    if !cells.any Prod.snd then none else (← cells.head?).1
  for n in tags.eraseDups.take 8 do
    let candidate := inferWith ps (some 0) (some n)
    if ps.all (fun p => validate candidate p && (report candidate p).unresolved.isEmpty) then
      return candidate
  return weak

def check (ps : Array Procedure) : Bool :=
  let table := infer ps
  ps.all (validate table)

end Accord.Active
