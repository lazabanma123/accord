import Accord.IR.ActiveArgs

/-! 从所有直接调用提出各过程可能收到的空列，从每个返回出口提出可能输出的各组列。
    推测只用于寻找候选表。逐过程复核才提供证明，递归调用也用同一张表复核。 -/
namespace Accord.Active
open Activation

-- 仅记录真正读取或改写载荷的位置。移动、复制或释放占位为合法操作。
def access : Op → Option Nat
  | .mem (.read x) _ | .mem (.write x _) _ => some x
  | _ => none

def reads (op : Op) := (access op).toList ++ Presence.roots op

def uncertain (s : State) (op : Op) :=
  (reads op).filter s.possible.contains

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

-- 循环写集的保守上界。无法核对回边时，对复合结果保留所有资源列。
def issued (table : Table) (holes : List Nat) : Op → List Nat
  | .invoke t args _ fields _ => writebacks table t.text 1 args ++ ResultPorts.owners (fields.getD [])
  | op@(.openCell ..) | op@(.elements ..) => extracted table op
  | op => added holes op

def targets (table : Table) : Op → List Nat
  | .mem (.move _ y) _ | .duplicate _ y .. => [y]
  | op => issued table [] op

def collect (keys : Op → List α) : Code → List α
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

-- 每个回边状态须被某个入口行覆盖。入口允许的空列是上界，
-- 入口要求的已知整数是下界，两个包含方向相反。
def subsumes (s after : State) : Bool :=
  after.cases.all fun c =>
    s.cases.any fun old =>
      (after.holes ++ c.holes).all (s.holes ++ old.holes).contains &&
      (s.facts ++ old.facts).all (after.facts ++ c.facts).contains

def entryRows (s : State) (c : Code) : State :=
  let out := collect FrameInputs.touched c
  {holes := s.holes
   facts := keep out s.facts
   cases := (s.cases.map fun row => {row with facts := keep out row.facts}).eraseDups}

def coarse (table : Table) (s : State) (c : Code) :=
  {entryRows s c with holes := loopHoles table s c}

-- 只在本层试算一轮，补充入口可能缺少的行。遇到内层循环不扩充候选，
-- 留给复核时处理，避免每嵌套一层都把内层的分析次数翻倍。
def candidates (s : State) (c : Code) (preview : State → Option State) : State :=
  let e := entryRows s c
  let extra := match preview e with
    | some post => if subsumes e post then [] else alternatives post
    | none => []
  {e with cases := e.cases ++ extra}

-- 条件和回边分别复核。不能证明入口覆盖所有回边时，仍退回完整写集。
def loopEntry (table : Table) (s : State) (test : List Op) (body : Code)
    (post : State → Bool → Option State) : State :=
  let loop := Control.loop test body
  let plain := candidates s loop (fun e => post e false)
  if subsumes plain (block table plain test).post && (post plain true).any (subsumes plain)
  then plain else coarse table s loop

-- 复核时，一整个内层循环的正常出口由它自己的不变量覆盖，和 scan 相同。
-- return 没有回边。当前层的 break/continue 仍交由保守规则处理。
def roundPost (table : Table) (s : State) (c : Code) (nested := true) : Option State :=
  match c with
  | .block ops => some (block table s ops).post
  | .seq a b => (roundPost table s a nested).bind fun post => roundPost table post b nested
  | .branch a b => do
    let l ← roundPost table (choose s true) a nested
    let r ← roundPost table (choose s false) b nested
    return join l r
  | .exit .returned => some {cases := [],exports := []}
  | .exit _ => none
  | .loop test body =>
    if nested then some (loopEntry table s test body (fun e n => roundPost table e body n))
    else none

def stable (table : Table) (s : State) : Code → State
  | .loop test body => loopEntry table s test body (fun e n => roundPost table e body n)
  | c => coarse table s c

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
  let localTable := table.focus p.name
  scan localTable (localTable.start p.name) p.code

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
      rule := table.rule
      writebacks := (r.exits.eraseDups.filter (· ≤ p.modes.length)).map (p.name,·) ++ acc.writebacks
      replies := (((r.replies.map (summarize p)).eraseDups.filter fun c => !c.holes.isEmpty).map (p.name,·)) ++ acc.replies
      entries := r.calls.eraseDups ++ acc.entries,
      rows := (r.results.eraseDups.map (p.name,·)) ++ acc.rows }) {bound := table.bound, rule := table.rule}

def propose (ps : Array Procedure) (s : Table) : Nat → Table
  | 0 => s
  | n+1 =>
    let t := generate ps s
    if t == s then s else propose ps t n

-- 一轮先传入实参，下一轮才可能回传结果。预算只限制候选搜索，
-- 到达上限仍要复核全表，绝不把超时当成证明。
def inferWith (ps : Array Procedure) (bound : Option Nat) (rule : Option Run.StoredShape.Rule := none) :=
  let steps := ps.foldl (fun n p => n + 1 + p.modes.countP Passing.heap) 1
  propose ps {bound,rule} (2*steps)

private def cuts : Op → List Nat
  | .openCell _ fields _ => fields.zipIdx.filterMap fun ((_,t),i) =>
    if t.resource then some (fields.length-(i+1)) else none
  | _ => []

-- 先找能证明列保护范围的最窄上界。是否需要枚举标签另行判断。
private def shape (ps : Array Procedure) (ns : List Nat) := Id.run do
  let full := inferWith ps none
  if ps.all (fun p => (report full p).packed) then return full
  for n in ns.take 8 do
    if n == 0 then continue
    let candidate := inferWith ps (some n)
    if ps.all (fun p => (report candidate p).packed) then return candidate
  return inferWith ps (some 0)

-- 标签既可能来自返回行，也可能在过程内直接构造。除现有上界外，
-- 尝试把被开箱的资源列与其前一列视为同一枚举的载荷和标签。
-- 候选来自实际指令，每一组都必须通过全程序复核。预算到顶则保守拒绝。
private def uniform (ps : Array Procedure) : Table := Id.run do
  let ns := (ps.toList.flatMap fun p => collect cuts p.code).eraseDups.mergeSort (· ≤ ·)
  let base := shape ps ns
  if ps.all (fun p => (report base p).unresolved.isEmpty) then return base
  if base.bound == some 0 && ps.any (fun p => !(p.code.allOps fun
      | .elements (.take _ _ ty _) _ => !ty.resource
      | _ => true)) then
    let closed := inferWith ps (some 0) (some .barrier)
    if ps.all (fun p => validate closed p && (report closed p).unresolved.isEmpty) then return closed
  let tags := base.rows.filterMap fun (_,r) => do
    let cells ← r
    if !cells.any Prod.snd then none else (← cells.head?).1
  let constants := ps.toList.flatMap fun p => collect (fun | .push i => [i] | _ => []) p.code
  let bounds := (base.bound :: some 0 :: ns.map (fun n => some (n+2))).eraseDups
  for n in (tags ++ constants).eraseDups.take 8 do
    for b in bounds.take 8 do
      let candidate := inferWith ps b (some (.marker n))
      if ps.all (fun p => validate candidate p && (report candidate p).unresolved.isEmpty) then
        return candidate
  return base

-- 主入口、函数值和任务入口统一用初始规则。直接调用在 packWidth
-- 逐条核对目标，不信任候选分组算法，也不跳过未被 main 调用的过程。
def checkOne (ps : Array Procedure) (table : Table) (p : Procedure) : Bool :=
  validate table p && ((table.accepts p.name || !PortScan.usesEmpty ps p.name) &&
    (table.profiles.isEmpty || (table.profiles.lookup p.name).isSome))

private def edges (source : String) : Op → List (String × String)
  | .invoke t .. => [(source,t.text)]
  | .function name _ | .worker _ name => [("main",name)]
  | _ => []

-- 只用名字建无向调用图，每个点只展开一次。边的双向性用于返回和写回。
private def components (ps : Array Procedure) : Array (Array Procedure) := Id.run do
  let mut adj : Std.HashMap String (List String) := {}
  let mut bodies : Std.HashMap String Procedure := {}
  for p in ps do
    bodies := bodies.insert p.name p
    for (x,y) in collect (edges p.name) p.code do
      adj := adj.insert x (y :: adj.getD x [])
      adj := adj.insert y (x :: adj.getD y [])
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for start in "main" :: ps.toList.map Procedure.name do
    if seen.contains start then continue
    let mut group := #[]
    let mut todo := [start]
    seen := seen.insert start
    for _ in [:adj.size+1] do
      let name::rest := todo | break
      todo := rest
      if let some p := bodies[name]? then group := group.push p
      for next in adj.getD name [] do
        if !seen.contains next then
          seen := seen.insert next
          todo := next::todo
    if !group.isEmpty then out := out.push group
  return out

private def merge (acc : Table) (group : Array Procedure) (t : Table) : Table :=
  {acc with
    profiles := (group.toList.map (·.name,t.profile)) ++ acc.profiles
    entries := t.entries ++ acc.entries
    writebacks := t.writebacks ++ acc.writebacks
    replies := t.replies ++ acc.replies
    rows := t.rows ++ acc.rows}

def infer (ps : Array Procedure) : Table := Id.run do
  -- 只有混用封箱与缓冲区操作时才需要试分组。
  unless ps.any (fun p => !(p.code.allOps fun | .seal .. => false | _ => true)) &&
      ps.any (fun p => !(p.code.allOps fun | .elements .. => false | _ => true)) do
    return uniform ps
  let groups := components ps
  if groups.size ≤ 1 then return uniform ps
  let mut combined : Table := {}
  for group in groups do
    let t := uniform group
    if combined.profiles.isEmpty then combined := {bound := t.bound,rule := t.rule}
    combined := merge combined group t
  return combined

def check (ps : Array Procedure) : Bool :=
  ps.all (checkOne ps (infer ps))

end Accord.Active
