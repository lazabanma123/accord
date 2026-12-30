import Accord.IR.OperandSafety

/-! 对普通参数、回调和返回值的可执行过程摘要。先提出一组候选，再按真实调用点逐一复核。
    猜测次数只影响能接受的程序，不是证明的前提。 -/
namespace Accord.OperandSafety.Calls

def pick (ps : Array Procedure) (name : String) := ps.find? (·.name == name)

-- 真实栈序是最后一项在上。闭包中的旧实参排在新增实参之前。
def target (s : Row) (n : Nat) : Mark := s.stack[n]?.getD .opaque

def captures (s : Row) (n : Nat) : List CaptureMark :=
  (s.stack.take n).reverse.map Mark.capture

def callback (t : Table) (ps : Array Procedure) (name : String) : Bool :=
  match pick ps name with
  | some p => p.arity == 1 && (claim t p.name).result == .scalar &&
      (claim t p.name).params.all fun arg => arg.2 == .scalar
  | none => false

def applied (ps : Array Procedure) (t : Table) (s : Row) (n : Nat) : Mark :=
  match target s n with
  | .worker => if n == 1 then .scalar else .opaque
  | .closure name bound =>
    match pick ps name with
    | some p =>
      let args := bound ++ captures s n
      if args.length < p.arity then .closure name args else (claim t p.name).result
    | none => .opaque
  | _ => .opaque

def returned (ps : Array Procedure) (t : Table) (name : String)
    (cols : Option (List (Nat × Ty))) : Mark :=
  match pick ps name with
  | some p => if cols.isNone && p.output.isNone then (claim t p.name).result else .opaque
  | none => .opaque

def push (ps : Array Procedure) (t : Table) (s : Row) : Op → List Mark
  | .push _ | .available | .mem (.read _) _ => .scalar :: s.stack
  | .get i => (s.vars.lookup i).getD .opaque :: s.stack
  | .set _ | .mem (.write ..) _ | .mem (.create ..) _ | .fresh .. | .acquire .. => s.stack.tail
  | .binary _ k _ => if k == .addOverflow then [] else [.scalar]
  | .field i => if t.fields.contains i then [.scalar] else []
  | .floating _ (.binary _) => .scalar :: s.stack.drop 2
  | .floating .. => .scalar :: s.stack.tail
  | .function name n =>
    if n ≤ s.stack.length then .closure name (captures s n) :: s.stack.drop n else []
  | .worker _ name => if callback t ps name then [.worker] else []
  | .apply _ n => applied ps t s n :: s.stack.drop (n+1)
  | .invoke tk _ _ cols _ => [returned ps t tk.text cols]
  | .storage k => List.replicate (stored k) .scalar
  | .elements (.relocate ..) _ => [.scalar,.scalar]
  | .elements .. => [.scalar]
  | .mem (.free _) _ => s.stack
  | _ => []

def guard (t : Table) (s : Row) (op : Op) : Option (Nat × Nat) :=
  match op with
  | .invoke tk _ _ (some ((x,a)::(y,b)::tail)) _ =>
    if (claim t tk.text).branch && !a.resource && !b.resource && x != y &&
        !(FrameInputs.columns tail).contains x && !(FrameInputs.columns tail).contains y
      then some (x,y) else none
  | _ => s.guarded.filter fun pair =>
      !(FrameInputs.touched op).contains pair.1 && !(FrameInputs.touched op).contains pair.2

def current (s : Row) : Active.State := { top := s.test, facts := s.facts }

def advance (ps : Array Procedure) (t : Table) (s : Row) (op : Op) : Row :=
  let keep := s.vars.filter fun x => !(FrameInputs.touched op).contains x.1
  { stack := push ps t s op
    vars := match op with | .set i => (i,s.top) :: keep | _ => keep
    entry := match op with | .push _ => s.entry | _ => false
    fresh := match op with | .gather _ => false | _ => s.fresh
    test := Active.mark (current s) op
    facts := Active.constants (current s) op
    guarded := guard t s op }

def selected (t : Table) (s : Row) (side : Bool) : Row :=
  let vars := match s.test,s.guarded with
    | .decision x n,some (k,y) =>
      if side && x == k && n == t.tag then (y,.scalar)::s.vars else s.vars
    | _,_ => s.vars
  {vars,stack := s.stack.tail,fresh := s.fresh}

def need (s : Row) : Op → Bool
  | .mem (.create x ..) _ => x == 0 && s.entry && s.top == .scalar
  | .mem (.write ..) _ | .fresh .. | .acquire .. => s.top == .scalar
  | _ => true

abbrev Site := Row × Op

def sent (s : Row) (args : List (Passing × Nat)) (i : Nat) : Mark :=
  if i = 0 then .opaque else
  match args[i-1]? with
  | some (.value,_) => s.stack[(args.drop i).countP (·.1 == .value)]?.getD .opaque
  | _ => .opaque

def supports (ps : Array Procedure) (p : Procedure) (param : Nat × Mark) (site : Site) : Bool :=
  let s := site.1
  match site.2 with
  | .invoke tk args .. => tk.text != p.name || sent s args param.1 == param.2
  | .apply _ n =>
    !PortScan.usesEmpty ps p.name ||
    match target s n with
    | .worker => n == 1 && s.top == .scalar
    | .closure name bound =>
      let args := bound ++ captures s n
      name != p.name || args.length != p.arity ||
        (param.1 != 0 && (args[param.1-1]?.map CaptureMark.resume) == some param.2)
    | _ => false
  | _ => true

structure Report where
  post : Option Row
  sites : List Site

def block (ps : Array Procedure) (t : Table) (s : Row) : List Op → Report
  | [] => ⟨some s,[]⟩
  | op :: ops =>
    let tail := block ps t (advance ps t s op) ops
    ⟨tail.post,(s,op)::tail.sites⟩

-- 对齐正常出口的局部值。不同分支只有共同成立的事实可以继续使用。
def common (a b : Names) := a.filter b.contains

def merge : Option Row → Option Row → Option Row
  | none, r => r
  | l, none => l
  | some l, some r => some {vars := common l.vars r.vars, fresh := l.fresh && r.fresh}

-- 外层 none 表示这一轮无法用普通顺序出口描述。内层 none 是提前返回。
-- 单独计算候选出口，避免嵌套循环反复扫描整个子树。
def preview (ps : Array Procedure) (t : Table) (s : Row) : Code → Option (Option Row)
  | .block ops => some (block ps t s ops).post
  | .seq a b => (preview ps t s a).bind fun post => preview ps t (post.getD {}) b
  | .branch a b => do
    let l ← preview ps t (selected t s true) a
    let r ← preview ps t (selected t s false) b
    return merge l r
  | .exit .returned => some none
  | _ => none

def retains (names : Names) (post : Option Row) :=
  post.all fun row => names.all row.vars.contains

-- 不跨轮传播临时栈、入口堆状态或分支标签。入口已有的局部值种类
-- 同时经受测试和回边的核对，失败时按未知处理。
def header (ps : Array Procedure) (t : Table) (s : Row) (test : List Op) (body : Code) : Row :=
  let row : Row := {vars := s.vars}
  if retains s.vars (block ps t row test).post &&
      (preview ps t row body).any (retains s.vars) then row else {}

def scan (ps : Array Procedure) (t : Table) (s : Row) : Code → Report
  | .block ops => block ps t s ops
  | .seq a b =>
    let l := scan ps t s a
    let r := scan ps t (l.post.getD {}) b
    ⟨r.post,l.sites ++ r.sites⟩
  | .branch a b =>
    let l := scan ps t (selected t s true) a
    let r := scan ps t (selected t s false) b
    ⟨merge l.post r.post,l.sites ++ r.sites⟩
  | .loop test body =>
    let row := header ps t s test body
    ⟨some row,(block ps t row test).sites ++ (scan ps t row body).sites⟩
  | .exit _ => ⟨none,[]⟩

def sites (ps : Array Procedure) (t : Table) (p : Procedure) :=
  (scan ps t (starts t p) p.code).sites

def delivers (m : Mark) : Site → Bool
  | (s,.ret) => m == .opaque || s.top == m
  | _ => true

-- 对每个实际 pack 验证被选字段。短记录没有该字段，成功 field 已排除越界。
def protects (i : Nat) : Site → Bool
  | (s,.pack n) => if i < n then s.stack[n-1-i]? == some .scalar else true
  | _ => true

-- 第一列等于选中标签时第二列为标量。只从实际 gather 建议这一关系。
-- 交接尚未发生时可改写局部值，之后的任何覆盖都会使该候选失效。
def gives (t : Table) (site : Site) : Bool :=
  match site.2 with
  | .gather ((x,_)::(y,_)::_) =>
    site.1.vars.lookup y == some .scalar || (site.1.facts.lookup x).any (· != t.tag)
  | .gather _ => true
  | op => site.1.fresh || (FrameInputs.touched op).isEmpty

def valid (ps : Array Procedure) (t : Table) : Bool :=
  let all := ps.toList.flatMap (sites ps t)
  all.all (fun site => need site.1 site.2 && t.fields.all (fun i => protects i site)) &&
    ps.all fun p =>
    let c := claim t p.name
    (sites ps t p).all (delivers c.result) &&
    (!c.branch || (sites ps t p).all (gives t)) &&
    c.params.all (fun param => param.2 != .opaque && all.all (supports ps p param))

private def seed (p : Procedure) : Claim :=
  let calls := !p.code.allOps (fun | .apply .. => false | _ => true)
  let params := (List.range p.arity).map fun i =>
    (i+1, if calls && i == 0 && p.modes.any (·.heap) then Mark.worker else .scalar)
  {params, result := .scalar, branch := true}

-- 从实参提出函数值候选。部分应用也能提供线索，验收仍看每个完整调用。
private def suggest (p : Procedure) (i : Nat) : Site → Option Mark
  | (s,.apply _ n) => do
    let .closure name bound := target s n | none
    if name != p.name then none else (bound ++ captures s n)[i-1]?.map CaptureMark.resume
  | (s,.invoke tk args ..) => if tk.text == p.name then some (sent s args i) else none
  | _ => none

private def proposal (xs : List Site) : Mark :=
  let value := (xs.findSome? fun (s,op) =>
    match op with | .ret => some s.top | _ => none).getD .opaque
  if xs.all (delivers value) then value else .opaque

def revise (ps : Array Procedure) (t : Table) (propose : Bool := false) : Table :=
  let all := ps.toList.flatMap (sites ps t)
  let claims := ps.toList.map fun p =>
    let xs := sites ps t p
    let params := (seed p).params.filterMap fun (i,m) =>
      let value := (all.findSome? (suggest p i)).getD m
      if value != .opaque && (propose || all.all (supports ps p (i,value))) then some (i,value) else none
    (p.name,{ result := proposal xs, branch := xs.all (gives t), params })
  {t with claims,fields := t.fields.filter (fun i => all.all (protects i))}

def infer (ps : Array Procedure) (tag : Int) : Table := Id.run do
  let fields := ps.toList.flatMap fun p =>
    Active.collect (fun | .field i => [i] | _ => []) p.code
  let mut t : Table := ⟨ps.toList.map (fun p => (p.name,seed p)),fields.eraseDups,tag⟩
  -- 先填充形参中的函数名，否则未解析的间接调用会同时抹掉所有候选。
  t := revise ps t true
  for _ in [:ps.size+1] do
    let u := revise ps t
    if u == t then break
    t := u
  return t

def guess (ps : Array Procedure) := infer ps 0

def check (ps : Array Procedure) : Bool := valid ps (guess ps)

end Accord.OperandSafety.Calls
