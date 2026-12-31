import Accord.IR.Activation
import Accord.IR.StoredShape

/-! 在复合返回值中同时保留已知整数和可能为空的资源位置。
    分支只按真实的整数比较排除与该路径矛盾的返回情况。 -/
namespace Accord.Active
open FrameInputs Activation

abbrev Fields := List (Nat × Ty)
abbrev Source := Sum Nat Int
abbrev Facts := List (Nat × Int)
abbrev Cell := Option Int × Bool
abbrev Row := Option (List Cell)

structure Case where
  holes : List Nat := []
  facts : Facts := []
  deriving BEq, ReflBEq, LawfulBEq, Repr

abbrev Call := String × Case

/-- 共享同一棵存储树的过程必须对可空列使用相同约定。 -/
structure Profile where
  bound : Option Nat
  rule : Option Run.StoredShape.Rule
  deriving BEq, ReflBEq, LawfulBEq, Repr

structure Table where
  -- 存储列的保护范围见 StoredShape.width。
  bound : Option Nat := some 0
  rule : Option Run.StoredShape.Rule := none
  -- 空表沿用统一规则。分组后为每个过程登记实际采用的约定。
  profiles : List (String × Profile) := []
  -- 返回时仍可能为空的形参，编号从 1 开始。
  writebacks : List (String × Nat) := []
  -- 独占形参写回占位时，同一出口上的整数事实。
  replies : List Call := []
  entries : List Call := []
  rows : List (String × Row) := []
  deriving BEq

def Table.tag (t : Table) := t.rule.bind Run.StoredShape.Rule.tag

def Table.profile (t : Table) : Profile := ⟨t.bound,t.rule⟩

def Table.atName (t : Table) (name : String) : Profile :=
  (t.profiles.lookup name).getD t.profile

def Table.accepts (t : Table) (name : String) := t.atName name == t.profile

def Table.focus (t : Table) (name : String) : Table :=
  if t.accepts name then t else
    let r := t.atName name
    {t with bound := r.bound, rule := r.rule}

def Table.initial (table : Table) (name : String) : List Case :=
  {} :: table.entries.filterMap fun (t,c) => if name == t then some c else none

def Table.inputs (table : Table) (name : String) :=
  (table.initial name).flatMap Case.holes

def Table.results (table : Table) (name : String) : List Row :=
  table.rows.filterMap fun (t,r) => if name == t then some r else none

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
  pushed : List Source := []
  exports : List Row := [none]

-- 以错误的规则进入过程没有任何可能的输入行。
def Table.start (table : Table) (name : String) : State :=
  {cases := if table.accepts name then table.initial name else []}

def recorded (s : State) : Op → List Source
  | .get k => .inl k :: s.pushed
  | .push n => .inr n :: s.pushed
  | _ => []

def State.possible (s : State) := s.holes ++ s.cases.flatMap Case.holes

def cell (s : State) (c : Case) (k : Nat) (t : Ty) : Cell :=
  if t.resource then (none,(s.holes ++ c.holes).contains k)
  else ((s.facts ++ c.facts).lookup k,false)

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

-- 标签可以从另一个已知变量传来。先在旧状态查询，再撤销目标上的旧值。
def forward (facts : Facts) (top : Mark) (op : Op) : Facts :=
  let rest := keep (touched op) facts
  match op with
  | .set x => match top with
    | .read y => match facts.lookup y with
      | some n => (x,n) :: rest
      | none => rest
    | _ => rest
  | _ => rest

def constants (s : State) (op : Op) : Facts :=
  let rest := forward s.facts s.top op
  match op with
  | .set x => match s.top with
    | .literal n => (x,n) :: rest
    | _ => rest
  | _ => rest

def retain : Op → Bool
  | .gather .. => false
  | _ => true

-- 原样转发另一个过程的复合结果时，每一行分别保存标签和载荷。
def rowsAfter (s : State) (op : Op) : List Row :=
  match op with
  | .gather fields => s.cases.map fun c => some (fields.map fun (x,t) => cell s c x t)
  | _ =>
    if retain op && (touched op).isEmpty && (added s.possible op).isEmpty then s.exports
    else [none]

-- 来自分支的占位只沿自己的移动和复制边传递。
def relay (before : List Nat) : Op → List Nat
  | .mem i _ => moved before i
  | .duplicate x y .. => inheritFrom before x y
  | _ => []

def regular (s : State) (op : Op) : State :=
  { holes := added s.holes op ++ s.holes
    facts := constants s op
    cases := s.cases.map fun c => ⟨relay c.holes op ++ c.holes,forward c.facts s.top op⟩
    top := mark s op
    pushed := recorded s op
    exports := rowsAfter s op }

-- 只有独占写回可以产生新的占位。共享实参最多恢复原有占位。
def writebacks (table : Table) (name : String) : Nat → List (Passing × Nat) → List Nat
  | _,[] => []
  | i,(m,x)::rest =>
    let tail := writebacks table name (i+1) rest
    if m == .owned && table.writebacks.contains (name,i) then x :: tail else tail

-- 另一组复合结果到达时，先前的标签只在被写过的位置失效。
-- 两组返回互相独立。组合过多时放弃旧行关联，保留所有可能空列。
def incoming (s : State) (op : Op) (fresh : List Case) (back : List Nat) : State :=
  if s.cases.length * fresh.length ≤ 1024 then
    { holes := back ++ s.holes
      facts := keep (touched op) s.facts
      cases := (s.cases.flatMap fun a => fresh.map fun b =>
        ⟨a.holes ++ b.holes, keep (touched op) a.facts ++ b.facts⟩).eraseDups }
  else { holes := back ++ s.possible, cases := fresh }

def Table.repliesFor (table : Table) (name : String) : List Case :=
  {} :: table.replies.filterMap fun (t,c) => if name == t then some c else none

-- 同一名字若还出现在共享位置，保留旧上界。
def touchedOwner (args : List (Passing × Nat)) (k : Nat) :=
  args.contains (.owned,k) && !args.contains (.shared,k)

-- 仅传播最后一次写回的整数，后续普通返回列也能覆盖同一个名字。
def updateFields (holes : List Nat) (facts : Facts) (output : List Nat) :
    Nat → List (Passing × Nat) → Case
  | _, [] => {}
  | i,(m,x)::args =>
    let tail := updateFields holes facts output (i+1) args
    if m == .update && !output.contains x && !(updates args).contains x then
      match facts.lookup i with
      | some v => {tail with facts := (x,v)::tail.facts}
      | none => tail
    else if m == .owned && holes.contains i then
      {tail with holes := x::tail.holes}
    else tail

def without (s : State) (owns : Nat → Bool) : State :=
  {s with
    holes := s.holes.filter fun x => !(owns x)
    cases := s.cases.map fun c => {c with holes := c.holes.filter fun x => !(owns x)}}

def replyCases (table : Table) (t : Token) (args : List (Passing × Nat)) (fs : Fields) :=
  ((table.repliesFor t.text).map fun c => updateFields c.holes c.facts (columns fs) 1 args).eraseDups

def refreshed (table : Table) (s : State) (op : Op) (t : Token) (args : List (Passing × Nat)) (fs : Fields) :=
  let fresh := if (ResultPorts.owners fs).isEmpty then [{}] else (table.results t.text).map (receive fs)
  let returned := replyCases table t args fs
  let replies := (returned.flatMap fun a => fresh.map fun b =>
    ({holes := a.holes ++ b.holes, facts := a.facts ++ b.facts} : Case)).eraseDups
  incoming (without s (touchedOwner args)) op replies []

-- 静态检查每个装入点，用同一上界解释所有取出点。交换元素时只接受
-- 对任意位置都成立的约束。这里从不按标准库名称或类型名推测存储内容。
def packWidth (table : Table) (s : State) : Op → Bool
  | .invoke t .. => table.accepts t.text
  | .seal _ xs => !(ResultPorts.owners (xs.take (Run.StoredShape.width table.bound xs.length))).any s.possible.contains
  | .elements (.append _ x t) _ =>
    (table.bound.isNone || table.bound == some 0) &&
      (table.bound == some 0 || !t.resource || !s.possible.contains x)
  | .elements (.swapLast ..) _ | .elements (.take ..) _ => table.bound.isNone || table.bound == some 0
  | _ => true

-- 只在占位实际可能出现的行上要求可空区域的首列为同一个标量。
def tagInput (b : Option Nat) (n : Int) (s : State) (fs : Fields) :=
  s.cases.all fun c =>
    !(ResultPorts.owners fs).any (s.holes ++ c.holes).contains ||
      match Run.StoredShape.tagRegion b fs with
      | (x,t)::_ => !t.resource && (s.facts ++ c.facts).contains (x,n)
      | _ => false

def endSafe (s : State) (fs : Fields) : Bool :=
  !(ResultPorts.owners fs).any s.possible.contains ||
    fs.getLast?.any (fun (_,t) => !t.resource)

def tagSafe (b : Option Nat) (r : Run.StoredShape.Rule) (s : State) : Op → Bool
  | .seal _ fs => match r with
    | .marker n => tagInput b n s fs
    | .barrier => endSafe s fs
  | .elements (.take _ _ t _) _ => r != .barrier || t.resource
  | .elements (.append _ x t) _ => !t.resource || !s.possible.contains x
  | .elements (.swapLast ..) l => l.loan && b == some 0 && r != .barrier
  | .elements (.set ..) _ => false
  | _ => true

def packs (table : Table) (s : State) (op : Op) :=
  packWidth table s op && table.rule.all (fun r => tagSafe table.bound r s op)

def extracted (table : Table) : Op → List Nat
  | .openCell _ xs _ => ResultPorts.owners (xs.drop (Run.StoredShape.width table.bound xs.length))
  | .elements (.take _ x t _) l =>
    if !l.loan && (table.bound.isSome && t.resource) && table.rule != some .barrier then [x] else []
  | _ => []

-- 循环入口可以把结果名列为可能空置。新列在交接之前还没有绑定。
-- 若同名实参被消费，则仍保留旧上界，直到有单独的写回证据。
def freshColumns (args : List (Passing × Nat)) (fs : Fields) (x : Nat) : Bool :=
  (ResultPorts.owners fs).contains x &&
    !(args.any fun | (.taken,y) => y == x | _ => false)

def openRows (tag : Option Int) (fs : Fields) (holes : List Nat) (b : Option Nat := some 0) : List Case :=
  match tag,Run.StoredShape.tagRegion b fs with
  | some n,(x,_)::rest =>
    if (rest.map Prod.fst).contains x then [{holes}] else [{},⟨holes,[(x,n)]⟩]
  | _,_ => [{holes}]

def advance (table : Table) (s : State) (op : Op) : State :=
  match op with
  | op@(.invoke t args _ fields _) =>
    let clean := without s (freshColumns args (fields.getD []))
    if args.any (fun a => a.1 == .owned) then refreshed table clean op t args (fields.getD [])
    else if (ResultPorts.owners (fields.getD [])).isEmpty then
      {regular s op with holes := writebacks table t.text 1 args ++ s.holes}
    else incoming clean op ((table.results t.text).map (receive (fields.getD []))) (writebacks table t.text 1 args)
  | op@(.mem (.move x y) _) => if x == y then regular s op else without (regular s op) (· == x)
  | op@(.mem (.free x) _) => without (regular s op) (· == x)
  | op@(.openCell _ fs _) => incoming s op (openRows table.tag fs (extracted table op) table.bound) []
  | op@(.elements ..) => {regular s op with holes := extracted table op ++ s.holes}
  | _ => regular s op

def consistent (k : Nat) (n : Int) (left : Bool) (c : Case) :=
  c.facts.all fun (x,v) => x != k || (v == n) == left

def reachable (s : State) (left : Bool) : Bool :=
  match s.top with
  | .decision x n => consistent x n left {facts := s.facts}
  | _ => true

def filtered (s : State) (left : Bool) : State :=
  match s.top with
  | .decision x n => {s with cases := s.cases.filter (consistent x n left), top := .clear, pushed := []}
  | _ => {s with top := .clear, pushed := []}

-- 常量标签与分支矛盾时，连从入口继承的空列也不会到达该分支。
def choose (s : State) (left : Bool) : State :=
  if reachable s left then filtered s left else {cases := [],exports := []}

end Accord.Active
