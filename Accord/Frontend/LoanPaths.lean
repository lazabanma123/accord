import Accord.Frontend.Surface

/-! 借用出口在数据特化后分解成静态字段路径和动态下标。
    参数、资源和地址都不进入选择结果。调用者只能在原实参上重建局部借用。 -/
namespace Accord.LoanPaths

abbrev Checked := Except String

def renamed (p : Token) (n : String) : Token := {p with text := n, postfixCall := false}

-- 把路径和根分开。根的身份由词法环境决定，不根据字段类型或名字相等推断。
inductive Step where
  | field (keys : String)
  | slot (element : Ty)
  deriving Inhabited, BEq, Repr

structure Path where
  steps : Array Step := #[]
  indices : Array Token := #[]
  deriving Inhabited

def Path.field (r : Path) (name : String) : Path :=
  {r with steps := r.steps.push (.field name)}

def Path.slot (r : Path) (ty : Ty) (i : Token) : Path :=
  {steps := r.steps.push (.slot ty), indices := r.indices.push i}

def slots (steps : Array Step) := (steps.toList.filter (· matches .slot _)).length

def Path.join (base tail : Path) : Path :=
  ⟨base.steps ++ tail.steps, base.indices ++ tail.indices⟩

-- 登记静态路径，不把任何实参值、下标或模块私有名字放进动态选择器的标签。
def register (table : Array (Array Step)) (steps : Array Step) : Nat × Array (Array Step) :=
  match table.findIdx? (· == steps) with
  | some tag => (tag,table)
  | none => (table.size,table.push steps)

def Path.columns (path : Path) (site : Token) (tag : Nat) : Array Expr :=
  #[Expr.num site tag] ++ path.indices.map Expr.var

def pad (site : Token) (width : Nat) (xs : Array Expr) : Array Expr :=
  xs ++ Array.replicate (width + 1 - xs.size) (Expr.num site 0)

inductive Origin where
  | first (mode : Intent) (path : Path)
  | other
  deriving Inhabited

def Origin.extend (src : Origin) (mode : Intent) (tail : Path) : Origin :=
  match src with
  | .first m p =>
    if m == mode then .first m (p.join tail) else .other
  | .other => .other

def Origin.accept (src : Origin) (mode : Intent) : Option Path :=
  match src with
  | .first m path => if m == mode && slots path.steps == path.indices.size then some path else none
  | .other => none

-- 外层载体由已链接的标准库身份确定。普通同名枚举不能得到借用权限。
structure Signature where
  result : LoanResult
  host : Token
  hostTy : Ty
  payload : Ty
  wrapper : Option EnumDef
  pathName : Token
  choiceName : Token
  arity : Nat
  captures : Nat
  deriving Inhabited

def Signature.good (s : Signature) := if s.result.carrier == .optional then "Some" else "Ok"
def Signature.bad (s : Signature) := if s.result.carrier == .optional then "None" else "Err"

def signature (m : Module) (f : Func) (result : LoanResult) (id : Nat) : Checked Signature := do
  let p := f.name
  let some (host,hostTy) := f.params[f.captures]?
    | throw (p.error "PROJECTION_SOURCE: 缺少显式宿主")
  if result.mode == .byValue || f.intents.lookup host.text != some result.mode then
    throw (p.error "PROJECTION_SOURCE: 投影必须与首个显式形参同权限")
  if f.ffi.isSome || f.parentSource.isSome || f.total || !f.clauses.isEmpty ||
      f.isRelease || p.text == "main" then
    throw (p.error "PROJECTION: 借用出口只适用于普通运行期函数")
  let base : Signature := {
    result, host, hostTy, payload := f.result, wrapper := none
    pathName := renamed p s!"#path{id}", choiceName := renamed p s!"#choice{id}"
    arity := f.params.size - f.captures, captures := f.captures }
  if result.carrier == .direct then return base
  let .named n := f.result | throw (p.error "PROJECTION: 需要已特化的标准枚举")
  let family := (n.splitOn "[").headD n
  let err := p.error "PROJECTION: 需要标准库 Option 或 Result 的成功载荷"
  unless m.carrier? family == some result.carrier do throw err
  let some d := m.enums.find? (·.name.text == n) | throw err
  let some (_,ty) := d.variants.find? (·.1.text == base.good) | throw err
  unless d.variants.size == 2 && d.variants.any (·.1.text == base.bad) &&
      !d.nullary.contains base.good && d.nullary.contains base.bad == (result.carrier == .optional) do
    throw err
  return {base with payload := ty, wrapper := some d}

def Signature.resultTy (s : Signature) : Ty :=
  .named (if s.wrapper.isSome then s.choiceName.text else s.pathName.text)

def Signature.choice? (s : Signature) : Option EnumDef :=
  s.wrapper.map fun d => {d with name := s.choiceName, variants := d.variants.map fun (k,a) =>
    (k,if k.text == s.good then .named s.pathName.text else a)}

def Signature.constructor (s : Signature) (p : Token) (ok : Bool) : Token :=
  renamed p (s.choiceName.text ++ "." ++ (if ok then s.good else s.bad))

def Signature.original (s : Signature) (ok : Bool) : String :=
  (s.wrapper.map (·.name.text) |>.getD "") ++ "." ++ (if ok then s.good else s.bad)

-- 同一静态路径共用分支编号，动态下标只求值一次，沿结果列传回。
structure Plan where
  sig : Signature
  routes : Array (Array Step)
  width : Nat
  deriving Inhabited

def Plan.record (plan : Plan) : RecordDef := Id.run do
  let n := plan.sig.pathName
  let mut fields := #[(renamed n "branch",Ty.integer .usize)]
  for i in [:plan.width] do fields := fields.push (renamed n s!"index{i}",.integer .usize)
  return {name := n, copyable := false, fields}

-- 统一各个出口的返回宽度。未用列是普通整数，绝不构造空置的资源。
partial def Plan.finish (plan : Plan) (body : Array Stmt) : Array Stmt :=
  body.map fun st =>
    let sub := plan.finish
    match st with
    | .ret p (.call k xs) =>
      if k.text != "#publish" then st else
        let value := Expr.call (renamed p plan.sig.pathName.text) (pad p plan.width xs)
        .ret p (if plan.sig.wrapper.isSome then .call (plan.sig.constructor p true) #[value] else value)
    | .scope p b => .scope p (sub b)
    | .branch p e a b => .branch p e (sub a) (sub b)
    | .loop p e b => .loop p e (sub b)
    | .attempt p e x a b => .attempt p e x (sub a) (sub b)
    | .cases p x arms => .cases p x (arms.map fun (k,v,b) => (k,v,sub b))
    | _ => st

end Accord.LoanPaths
