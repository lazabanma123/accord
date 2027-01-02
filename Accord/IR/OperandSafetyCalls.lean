import Std.Data.HashSet.Lemmas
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

-- 同一过程的全部形参、全部 apply 位置共用同一个空帧判定。
def supportsAt (empty : Bool) (p : Procedure) (param : Nat × Mark) (site : Site) : Bool :=
  let s := site.1
  match site.2 with
  | .invoke tk args .. => tk.text != p.name || sent s args param.1 == param.2
  | .apply _ n =>
    !empty ||
    match target s n with
    | .worker => n == 1 && s.top == .scalar
    | .closure name bound =>
      let args := bound ++ captures s n
      name != p.name || args.length != p.arity ||
        (param.1 != 0 && (args[param.1-1]?.map CaptureMark.resume) == some param.2)
    | _ => false
  | _ => true

def supports (ps : Array Procedure) (p : Procedure) (param : Nat × Mark) (site : Site) : Bool :=
  supportsAt (PortScan.usesEmpty ps p.name) p param site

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

private def validSites (t : Table) (all : List Site) :=
  all.all fun site => need site.1 site.2 && t.fields.all (fun i => protects i site)

private def validClaim (t : Table) (calls : List Site) (empty : Bool)
    (p : Procedure) (xs : List Site) : Bool :=
  let c := claim t p.name
  xs.all (delivers c.result) &&
  (!c.branch || xs.all (gives t)) &&
  c.params.all (fun param => param.2 != .opaque && calls.all (supportsAt empty p param))

def valid (ps : Array Procedure) (t : Table) : Bool :=
  let all := ps.toList.flatMap (sites ps t)
  validSites t all && ps.all fun p =>
    validClaim t all (PortScan.usesEmpty ps p.name) p (sites ps t p)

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

private def reviseClaim (t : Table) (propose : Bool) (calls : List Site) (empty : Bool)
    (p : Procedure) (xs : List Site) : String × Claim :=
  let params := (seed p).params.filterMap fun (i,m) =>
    let value := (calls.findSome? (suggest p i)).getD m
    if value != .opaque && (propose || calls.all (supportsAt empty p (i,value))) then
      some (i,value) else none
  (p.name,{result := proposal xs, branch := xs.all (gives t), params})

private def updateClaims (t : Table) (all : List Site) (claims : List (String × Claim)) : Table :=
  {t with claims,fields := t.fields.filter (fun i => all.all (protects i))}

def revise (ps : Array Procedure) (t : Table) (propose : Bool := false) : Table :=
  let all := ps.toList.flatMap (sites ps t)
  updateClaims t all <| ps.toList.map fun p =>
    reviseClaim t propose all (PortScan.usesEmpty ps p.name) p (sites ps t p)

-- 过程表在一次检查内不变。函数值和任务目标只依赖指令本身，
-- 不随当前候选表的标量、闭包和返回值标记改变。
private def callbacks : Op → List String
  | .function n _ | .worker _ n => [n]
  | _ => []

private def avoids (name : String) : Op → Bool
  | .function n _ | .worker _ n => n != name
  | _ => true

private def emptyTargets (ps : Array Procedure) : Std.HashSet String :=
  Std.HashSet.ofList (ps.toList.flatMap fun p => Active.collect callbacks p.code)

private def usesEmptyIn (xs : Std.HashSet String) (name : String) :=
  name == "main" || xs.contains name

private theorem usesEmptyIn_eq (ps : Array Procedure) (name : String) :
    usesEmptyIn (emptyTargets ps) name = PortScan.usesEmpty ps name := by
  have single (op : Op) : (callbacks op).contains name = !(avoids name op) := by
    cases op <;> simp only [callbacks, avoids, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.not_true, bne, Bool.not_not, BEq.comm]
  have deMorgan (a b : Bool) : (!(a && b)) = (!a || !b) := by cases a <;> cases b <;> rfl
  have blk (ops : List Op) : (ops.flatMap callbacks).contains name = !(ops.all (avoids name)) := by
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      simp only [List.flatMap_cons, List.contains_append, List.all_cons, deMorgan, single, ih]
  have code (c : Code) : (Active.collect callbacks c).contains name = !(c.allOps (avoids name)) := by
    induction c <;> simp only [Active.collect, Control.allOps, List.contains_append,
      List.contains_nil, Bool.not_true, *]
  have procs (xs : List Procedure) :
      (xs.flatMap fun p => Active.collect callbacks p.code).contains name =
        (xs.any fun p => !(p.code.allOps (avoids name))) := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.contains_append, List.any_cons, code, ih]
  unfold usesEmptyIn emptyTargets
  rw [Std.HashSet.contains_ofList, procs, Array.any_toList]
  rfl

-- 只在查找和核对实参时缩小扫描范围。保持调用点的原顺序，
-- 因为部分应用也能给出首个候选。字段、返回值和整槽操作仍需全部指令。
private def isArgumentSite (s : Site) : Bool :=
  match s.2 with
  | .invoke .. | .apply .. => true
  | _ => false

private theorem supports_filter (empty : Bool) (p : Procedure)
    (a : Nat × Mark) (xs : List Site) :
    (xs.filter isArgumentSite).all (supportsAt empty p a) = xs.all (supportsAt empty p a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : isArgumentSite x = true
    · simp [h, ih]
    · have yes : supportsAt empty p a x = true := by
        rcases x with ⟨s, op⟩
        cases op <;> first | rfl | exact False.elim (h rfl)
      simp [h, yes, ih]

private theorem suggest_filter (p : Procedure) (i : Nat) (xs : List Site) :
    (xs.filter isArgumentSite).findSome? (suggest p i) = xs.findSome? (suggest p i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : isArgumentSite x = true
    · simp [List.findSome?_cons, h, ih]
    · have no : suggest p i x = none := by
        rcases x with ⟨s, op⟩
        cases op <;> first | rfl | exact False.elim (h rfl)
      simp [h, no, ih]

-- 每个过程每轮只计算一遍指令前的栈状态。完整列表用于全局条件，
-- 分过程列表用于返回值和分支，调用点列表用于形参。
private def reports (ps : Array Procedure) (t : Table) :=
  ps.toList.map fun p => (p, sites ps t p)

def validFast (ps : Array Procedure) (t : Table) : Bool :=
  let targets := emptyTargets ps
  let rows := reports ps t
  let all := rows.flatMap Prod.snd
  let calls := all.filter isArgumentSite
  validSites t all && rows.all fun (p,xs) =>
    validClaim t calls (usesEmptyIn targets p.name) p xs

private def reviseFrom (ps : Array Procedure) (targets : Std.HashSet String)
    (t : Table) (propose : Bool) : Table :=
  let rows := reports ps t
  let all := rows.flatMap Prod.snd
  let calls := all.filter isArgumentSite
  updateClaims t all <| rows.map fun (p,xs) =>
    reviseClaim t propose calls (usesEmptyIn targets p.name) p xs

def reviseFast (ps : Array Procedure) : Table → Bool → Table :=
  reviseFrom ps (emptyTargets ps)

@[csimp] theorem valid_eq_fast : @valid = @validFast := by
  funext ps t
  simp only [valid, validFast, reports, List.flatMap_map, List.all_map, Array.all_toList,
    Function.comp_def, validClaim, usesEmptyIn_eq, supports_filter]

@[csimp] theorem revise_eq_fast : @revise = @reviseFast := by
  funext ps t propose
  simp only [revise, reviseFast, reviseFrom, reports, List.flatMap_map, List.map_map,
    Function.comp_def, reviseClaim, usesEmptyIn_eq, suggest_filter, supports_filter]

private def iterateClaims (ps : Array Procedure) (tag : Int)
    (step : Table → Bool → Table) : Table := Id.run do
  let fields := ps.toList.flatMap fun p =>
    Active.collect (fun | .field i => [i] | _ => []) p.code
  let mut t : Table := ⟨ps.toList.map (fun p => (p.name,seed p)),fields.eraseDups,tag⟩
  -- 先填充形参中的函数名，否则未解析的间接调用会同时抹掉所有候选。
  t := step t true
  for _ in [:ps.size+1] do
    let u := step t false
    if u == t then break
    t := u
  return t

def infer (ps : Array Procedure) (tag : Int) : Table :=
  iterateClaims ps tag (@revise ps)

-- 同一份过程表只有一组空帧入口。先建集合，再交给所有轮次共用。
def inferFast (ps : Array Procedure) (tag : Int) : Table :=
  let targets := emptyTargets ps
  iterateClaims ps tag (reviseFrom ps targets)

@[csimp] theorem infer_eq_fast : @infer = @inferFast := by
  funext ps tag
  rw [infer, revise_eq_fast]
  rfl

def guess (ps : Array Procedure) := infer ps 0

def check (ps : Array Procedure) : Bool := valid ps (guess ps)

end Accord.OperandSafety.Calls
