import Accord.IR.OperandSafety

/-! 对普通参数、回调和返回值的可执行过程摘要。先提出一组候选，再按真实调用点逐一复核。
    猜测次数只影响能接受的程序，不是证明的前提。 -/
namespace Accord.OperandSafety.Calls

def pick (ps : Array Procedure) (name : String) := ps.find? (·.name == name)

/-- 部分应用只保留已核实为标量的捕获。普通 apply 不从任意闭包猜测目标。 -/
def target (s : Row) (n : Nat) : Mark :=
  if n == 1 && s.top == .scalar then s.stack[1]?.getD .opaque else .opaque

def callback (t : Table) (ps : Array Procedure) (name : String) : Bool :=
  match pick ps name with
  | some p => p.arity == 1 && (claim t p.name).scalar &&
      (claim t p.name).params.all fun arg => arg.2 == .scalar
  | none => false

def applied (ps : Array Procedure) (t : Table) (s : Row) (n : Nat) : Mark :=
  match target s n with
  | .worker => .scalar
  | .closure name k =>
    match pick ps name with
    | some p =>
      if k+1 < p.arity then .closure name (k+1) else
      if (claim t p.name).scalar then .scalar else .opaque
    | none => .opaque
  | _ => .opaque

def returned (ps : Array Procedure) (t : Table) (name : String)
    (cols : Option (List (Nat × Ty))) : Mark :=
  match pick ps name with
  | some p => if cols.isNone && p.output.isNone && (claim t p.name).scalar then .scalar else .opaque
  | none => .opaque

def push (ps : Array Procedure) (t : Table) (s : Row) : Op → List Mark
  | .push _ | .available | .mem (.read _) _ => .scalar :: s.stack
  | .get i => (s.vars.lookup i).getD .opaque :: s.stack
  | .set _ | .mem (.write ..) _ | .mem (.create ..) _ | .fresh .. | .acquire .. => s.stack.tail
  | .binary _ k _ => if k == .addOverflow then [] else [.scalar]
  | .field i => if t.fields.contains i then [.scalar] else []
  | .function name 0 => [.closure name 0]
  | .worker _ name => if callback t ps name then [.worker] else []
  | .apply _ n => [applied ps t s n]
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

def supports (p : Procedure) (param : Nat × Mark) (site : Site) : Bool :=
  let s := site.1
  match site.2 with
  | .invoke tk args .. => tk.text != p.name || sent s args param.1 == param.2
  | .apply _ n =>
    match (if n == 0 then s.top else target s n) with
    | .worker => n == 1
    | .closure name _ => name != p.name || param.2 == .scalar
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

def merge : Option Row → Option Row → Option Row
  | none, r => r
  | l, none => l
  | some l, some r => some {fresh := l.fresh && r.fresh}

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
    ⟨some {},(block ps t {} test).sites ++ (scan ps t {} body).sites⟩
  | .exit _ => ⟨none,[]⟩

def sites (ps : Array Procedure) (t : Table) (p : Procedure) :=
  (scan ps t (starts t p) p.code).sites

def scalarRet : Site → Bool
  | (s,.ret) => s.top == .scalar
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
    (!c.scalar || (sites ps t p).all scalarRet) &&
    (!c.branch || (sites ps t p).all (gives t)) &&
    c.params.all (fun param => param.2 != .opaque && all.all (supports p param))

private def seed (p : Procedure) : Claim :=
  let calls := !p.code.allOps (fun | .apply .. => false | _ => true)
  let params := (List.range p.arity).map fun i =>
    (i+1, if calls && i == 0 && p.modes.any (·.heap) then Mark.worker else .scalar)
  {params, scalar := true, branch := true}

def revise (ps : Array Procedure) (t : Table) : Table :=
  let all := ps.toList.flatMap (sites ps t)
  let claims := ps.toList.map fun p =>
    let c := claim t p.name
    (p.name,{ scalar := c.scalar && (sites ps t p).all scalarRet
              branch := c.branch && (sites ps t p).all (gives t)
              params := c.params.filter (fun param => all.all (supports p param)) })
  {t with claims,fields := t.fields.filter (fun i => all.all (protects i))}

def infer (ps : Array Procedure) (tag : Int) : Table := Id.run do
  let fields := ps.toList.flatMap fun p =>
    Active.collect (fun | .field i => [i] | _ => []) p.code
  let mut t : Table := ⟨ps.toList.map (fun p => (p.name,seed p)),fields.eraseDups,tag⟩
  for _ in [:ps.size+1] do
    let u := revise ps t
    if u == t then break
    t := u
  return t

def guess (ps : Array Procedure) := infer ps 0

def check (ps : Array Procedure) : Bool := valid ps (guess ps)

end Accord.OperandSafety.Calls
