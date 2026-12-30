import Accord.IR.Activation
import Accord.IR.Access

/-! 每条可能的等待义务记录当前句柄名及可见借读名。调用时只传递可见端口，
    不交出的对象由子帧只读保护。推算只是候选，逐个过程、分支和循环复核。 -/
namespace Accord.TaskSafety

def keepName (op : Op) (x : Nat) : Bool :=
  match op with
  | .mem (.move a b) _ => x != a && x != b
  | .mem (.create y ..) _ | .mem (.free y) _ | .acquire y .. | .fresh y .. |
    .duplicate _ y .. | .vacant y _ | .launch y _ => x != y
  | .seal _ fs | .openCell _ fs _ => !(ResultPorts.owners fs).contains x
  | .elements (.append _ y ty) _ | .elements (.take _ y ty _) _ => !ty.resource || x != y
  | _ => true

inductive Loan where
  | none
  | input (x : Nat)
  | hidden
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

structure Link where
  handle : Nat
  loan : Loan
  active : Bool
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

abbrev State := List Link
abbrev Args := List (Passing × Nat)
abbrev Fields := Option (List (Nat × Ty))

structure Table where
  consumers : List String := []
  rows : List (String × State) := []
  deriving BEq, Inhabited

def Table.entry (t : Table) (n : String) (ms : List Passing) : State :=
  if t.consumers.contains n then
    (List.range ms.length).filterMap fun i =>
      match ms[i]? with
      | some Passing.taken => some ⟨i+1,.hidden,true⟩
      | _ => none
  else []

def Table.result (t : Table) (n : String) : State := (t.rows.lookup n).getD []

def taken (args : Args) := args.filterMap fun
  | (.taken,x) => some x
  | _ => none

def consume (table : Table) (n : String) (args : Args) : List Nat :=
  if table.consumers.contains n then taken args else []

def receivers (args : Args) (target : Option Nat) (fields : Fields) : List Nat :=
  (args.filterMap fun (m,x) => if m.heap && m.exclusive then some x else none) ++
    ResultPorts.targets target fields

-- 传入后已消费的名字只有在结果重新绑定时才能容纳句柄。
def returned (args : Args) (target : Option Nat) (fields : Fields) : List Nat :=
  (receivers args target fields).filter fun x =>
    !(taken args).contains x || (ResultPorts.targets target fields).contains x

def Loan.all (l : Loan) (pred : Nat → Bool) :=
  match l with
  | .input x => pred x
  | _ => true

def Loan.pull (l : Loan) (args : Args) : Loan :=
  match l with
  | .input i => .input (args[i-1]?.getD (.value,0)).2
  | other => other

def Link.exportable (ms : List Passing) (e : Link) :=
  Lower.canExport ms e.handle && match e.loan with
  | .none => true
  | .input x => !Lower.canWrite ms x
  | .hidden => true

def Link.permits (table : Table) (e : Link) (op : Op) : Bool :=
  match op with
  | .invoke t args target fields _ =>
    let blocked := receivers args target fields
    (e.loan.all fun x => x != 0 && !blocked.contains x) &&
      ((consume table t.text args).contains e.handle ||
       (!blocked.contains e.handle && !(Activation.added [] op).contains e.handle))
  | .mem (.move _ y) _ => e.handle != y && e.loan.all (keepName op)
  | .mem (.write x _) _ => e.handle != x && e.loan.all (· != x)
  | _ => keepName op e.handle && e.loan.all (keepName op)

def Link.step (table : Table) (op : Op) (e : Link) : Option Link :=
  match op with
  | .invoke t args .. => if (consume table t.text args).contains e.handle then none else some e
  | .mem (.move x y) _ => if x == e.handle then some {e with handle := y, active := true} else some e
  | .inactive ids => if e.active && ids.contains e.handle then none else some e
  | .host spec active =>
    if spec.sync && active.getD 1 == e.handle && (active.isNone || e.active) then none else some e
  | _ => some e

-- 透过一次调用传回任务时，恢复调用者原先的借读来源。
-- taken 形参已移交，只有实际的结果列可能重新收到句柄。
def returning (table : Table) (s : State) (n : String) (args : Args)
    (target : Option Nat) (fields : Fields) (e : Link) : State :=
  if e.loan == .hidden then
    s.flatMap fun old =>
      if (consume table n args).contains old.handle then
        (returned args target fields).map fun x => ⟨x,old.loan,true⟩
      else []
  else (returned args target fields).map fun x => ⟨x,e.loan.pull args,true⟩

def fresh (table : Table) (s : State) (op : Op) : State :=
  match op with
  | .launch h src => [⟨h,src.elim .none .input,false⟩]
  | .invoke t args target fields _ =>
    (table.result t.text).flatMap (returning table s t.text args target fields)
  | _ => []

def permits (table : Table) (s : State) (op : Op) :=
  s.all (·.permits table op) && match op with
  | .launch h _ => h != 0
  | .mem (.move _ y) _ => y != 0
  | .invoke t args target fields _ =>
    !(receivers args target fields).contains 0 &&
      (table.result t.text).all (fun e =>
        (e.loan.pull args).all fun i => !(receivers args target fields).contains i)
  | _ => true

def advance (table : Table) (s : State) (op : Op) : State :=
  s.filterMap (Link.step table op) ++ fresh table s op

structure Report where
  post : State
  exits : State := []
  safe : Bool := true
  deriving Inhabited

def Report.total (r : Report) := r.post ++ r.exits

def block (table : Table) (s : State) : List Op → Report
  | [] => {post := s}
  | op::ops =>
    let r := block table (advance table s op) ops
    {r with safe := permits table s op && r.safe}

def merge (l r : Report) (post : State) : Report :=
  ⟨post,l.exits ++ r.exits,l.safe && r.safe⟩

def scan (table : Table) (s : State) : Code → Report
  | .block ops => block table s ops
  | .exit _ => {post := [], exits := s}
  | .seq a b =>
    let l := scan table s a
    let r := scan table l.post b
    merge l r r.post
  | .branch a b =>
    let l := scan table s a
    let r := scan table s b
    merge l r (l.post ++ r.post).eraseDups
  | .loop test body =>
    let l := block table s test
    let r := scan table l.post body
    {post := s, exits := s,
     safe := l.safe && r.safe && l.post.all s.contains && r.total.all s.contains}

def report (table : Table) (p : Procedure) := scan table (table.entry p.name p.modes) p.code

-- 启动时需要独占句柄，源可以是多个任务共享的只读形参。
def ownsHandle (ms : List Passing) : Op → Bool
  | .launch h _ => Lower.canWrite ms h
  | _ => true

def validate (table : Table) (p : Procedure) : Bool :=
  let r := report table p
  r.safe && r.total.all (table.result p.name).contains && r.total.all (Link.exportable p.modes) &&
    p.code.allOps (ownsHandle p.modes)

def propose (ps : Array Procedure) (table : Table) : Nat → Table
  | 0 => table
  | n+1 =>
    let rows := ps.toList.map fun p => (p.name,(report table p).total.eraseDups)
    let next := {table with rows}
    if table == next then table else propose ps next n

-- 假设能接收某几列任务时，转调其他过程也可能需要同一假设。
-- 逐次剔除无法满足的候选，最后使用实际结果行独立复核，不信任迭代次数。
private def candidates (ps : Array Procedure) (ns : List String) : Nat → List String
  | 0 => ns
  | k+1 =>
    let seed : Table := {consumers := ns}
    let keep := ps.toList.filterMap fun p =>
      if ns.contains p.name && (report seed p).safe then some p.name else none
    if keep == ns then ns else candidates ps keep k

def infer (ps : Array Procedure) : Table :=
  if ps.all fun p => p.code.allOps (fun | .launch .. => false | _ => true) then {}
  else
    -- 等待和转交都可消费一组句柄。先试入口假设，随后仍复核整张表。
    let all := ps.toList.filter fun p => p.modes.any (fun | .taken => true | _ => false)
    let consumers := candidates ps (all.map (·.name)) all.length
    propose ps {consumers} (ps.size+1)

def check (ps : Array Procedure) : Bool :=
  let table := infer ps
  ps.all (validate table)

end Accord.TaskSafety
