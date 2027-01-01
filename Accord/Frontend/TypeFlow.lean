import Accord.IR.Demand
import Accord.Frontend.Interfaces

/-! 类型位置的局部求值。未知的条件留在候选上，不能把尚未查明的实现当成否定。 -/
namespace Accord.Stage.TypeFlow

abbrev Bindings := List (String × Ty)

def function? (m : Module) (name : String) : Option Func :=
  m.funcs.find? fun f => f.name.text == name && f.result == typeTy &&
    !f.params.isEmpty && f.params.all (·.2 == typeTy)

def atom (n : String) : Ty := (Ty.builtin? n).getD (.named n)

private def applyTy (n : String) (args : List Ty) : Ty :=
  if n == Stdlib.cellName then
    if let [a] := args then Ty.owned a else .applied n args
  else .applied n args

partial def subst (env : Bindings) : Ty → Ty
  | .named n => (env.lookup n).getD (.named n)
  | .applied n args => applyTy n (args.map (subst env))
  | .arrow ps r => .arrow (ps.map (subst env)) (subst env r)
  | a => a

-- 类型函数内的自由名字在定义处解析。不能意外捕获调用者的同名形参。
partial def term (m : Module) (env : Bindings) (p : Token) (e : Expr) : Check Ty := do
  match e with
  | .unit => return .unit
  | .var t =>
    if let some a := env.lookup t.text then return a
    let a := atom t.text
    if let .named n := a then
      unless (Interfaces.params? m n).any List.isEmpty do
        throw (t.error s!"TYPE: 未知类型或缺少类型实参 {n}")
    return a
  | .call t args =>
    let n := if t.text == "#ownedType" then Stdlib.cellName else t.text
    let arity := if n == Stdlib.cellName then some 1
      else ((function? m n).map (·.params.size)).orElse fun _ => (Interfaces.params? m n).map List.length
    let some count := arity | throw (t.error s!"TYPE: 未知类型构造器 {n}")
    unless args.size == count do throw (t.error s!"ARITY: {n} 需要 {count} 个类型实参")
    return applyTy n (← args.toList.mapM (term m env t))
  | _ => throw (p.error "L2: 这里需要类型表达式")

inductive Predicate where
  | equal (a b : Ty)
  | implements (a : Ty) (name : String)
  | neg (a : Predicate)
  | both (a b : Predicate)
  | either (a b : Predicate)
  deriving Inhabited

private partial def predicate (m : Module) (env : Bindings) (p : Token) (e : Expr) :
    Check Predicate := do
  let go := predicate m env p
  match e with
  | .binary k (.bool neg false) a =>
    -- 解析器把 not P 写成 false == P，保留 not 的词元。
    unless k.text == "==" && neg.text == "not" do throw (k.error "L2: 需要类型条件")
    return .neg (← go a)
  | .binary k a b | .call k #[a,b] =>
    match k.text with
    | "implements" =>
      let .var i := b | throw (k.error "INTERFACE: 需要接口名")
      unless i.text == "Copy" || m.interfaces.any (·.name.text == i.text) do
        throw (i.error s!"INTERFACE: 未声明的接口 {i.text}")
      return .implements (← term m env k a) i.text
    | "equal" => return .equal (← term m env k a) (← term m env k b)
    | "and" => return .both (← go a) (← go b)
    | "or" => return .either (← go a) (← go b)
    | _ => throw (k.error "L2: 不支持的类型条件")
  | .call k #[a] =>
    unless k.text == "not" do throw (k.error "L2: 需要 not")
    return .neg (← go a)
  | _ => throw (p.error "L2: 需要类型条件")

structure Candidate where
  ty : Ty
  guards : List Predicate := []
  deriving Inhabited

private abbrev Eval := StateT Nat (Except String)

private def tick (p : Token) : Eval Unit := do
  let n ← get
  if n == 0 then throw (p.error "LIMIT: 类型计算或分支展开超出预算")
  set (n-1)

-- 输入表只含已知的替换。未知名称由调用点的类型形参显式列出。
private structure Context where
  m : Module
  p : Token
  unknown : List String
  path : List String := []

mutual
  private partial def expand (ctx : Context) (a : Ty) : Eval (List Candidate) := do
    if let .named n := a then
      unless ctx.unknown.contains n || (Interfaces.params? ctx.m n).any List.isEmpty do
        throw (ctx.p.error s!"TYPE: 未知类型或缺少类型实参 {n}")
    let .applied name args := a | return [⟨a,[]⟩]
    tick ctx.p
    let mut rows : List (List Ty × List Predicate) := [([],[])]
    for arg in args do
      let choices ← expand ctx arg
      let mut next := []
      for (ts,gs) in rows do
        for c in choices do
          tick ctx.p
          next := (c.ty :: ts,c.guards ++ gs) :: next
      rows := next
    let mut out := []
    for (rev,gs) in rows do
      let ts := rev.reverse
      if let some f := function? ctx.m name then
        if ctx.path.contains name then throw (ctx.p.error s!"LIMIT: 类型函数递归 {name}")
        unless f.params.size == ts.length do throw (ctx.p.error s!"ARITY: {name} 需要 {f.params.size} 个类型实参")
        let env := (f.params.toList.map (·.1.text)).zip ts
        let child := {ctx with path := name :: ctx.path}
        out := (← body child env gs f.body.toList []) ++ out
      else
        unless name == Stdlib.cellName || (Interfaces.params? ctx.m name).any (·.length == ts.length) do
          throw (ctx.p.error s!"TYPE: 类型构造器 {name} 或实参数量无效")
        out := ⟨applyTy name ts,gs⟩ :: out
    return out

  private partial def test (ctx : Context) (env : Bindings) (g : Predicate) :
      Eval (Option Bool) := do
    tick ctx.p
    let known : Ty → Eval (Option Ty) := fun t => do
      let a := subst env t
      if a.inputNames.any ctx.unknown.contains then return none
      let [c] ← expand ctx a | throw (ctx.p.error "TYPE: 条件中的类型不唯一")
      return some c.ty
    match g with
    | .equal a b => do
      let x ← known a
      let y ← known b
      return x.bind fun u => y.map (u == ·)
    | .implements a n => return (← known a).map fun t => Interfaces.satisfies ctx.m n t
    | .neg a => return (← test ctx env a).map (!·)
    | .both a b =>
      let x ← test ctx env a
      if x == some false then return some false
      let y ← test ctx env b
      return if y == some false then some false else x.bind fun _ => y
    | .either a b =>
      let x ← test ctx env a
      if x == some true then return some true
      let y ← test ctx env b
      return if y == some true then some true else x.bind fun _ => y

  private partial def body (ctx : Context) (env : Bindings) (gs : List Predicate)
      (code : List Stmt) (resume : List (Bindings × List Stmt)) : Eval (List Candidate) := do
    tick ctx.p
    match code with
    | [] =>
      let (outer,rest) :: more := resume | throw (ctx.p.error "L2: 类型函数缺少返回值")
      body ctx outer gs rest more
    | .ret p e :: _ =>
      let rows ← expand ctx (← ofExcept (term ctx.m env p e))
      return rows.map fun c => {c with guards := c.guards ++ gs}
    | .bind x ann e :: rest =>
      unless ann.isNone || ann == some typeTy do throw (x.error "TYPE: 这里需要 Type")
      let a ← ofExcept (term ctx.m env x e)
      let mut out := []
      for c in ← expand ctx a do
        out := (← body ctx ((x.text,c.ty) :: env) (c.guards ++ gs) rest resume) ++ out
      return out
    | .branch p e yes no :: rest =>
      let g ← ofExcept (predicate ctx.m env p e)
      let v ← test ctx [] g
      let mut out := []
      if v != some false then
        out ← body ctx env (if v.isNone then g :: gs else gs) yes.toList ((env,rest) :: resume)
      if v != some true then
        out := (← body ctx env (if v.isNone then .neg g :: gs else gs) no.toList ((env,rest) :: resume)) ++ out
      return out
    | _ => throw (ctx.p.error "L2: 类型函数需要 let、条件和完整的类型返回值")
end

def candidates (m : Module) (p : Token) (vars : List String) (ty : Ty)
    (budget : Nat) : Check (List Candidate × Nat) :=
  (expand ⟨m,p,vars,[]⟩ ty).run budget

def decide (m : Module) (p : Token) (env : Bindings) (vars : List String)
    (gs : List Predicate) (budget : Nat) : Check (Option Bool × Nat) :=
  (go gs).run budget
where
  go (guards : List Predicate) : Eval (Option Bool) := do
    let mut result := some true
    for g in guards do
      let v ← test ⟨m,p,vars,[]⟩ env g
      if v == some false then return some false
      if v.isNone then result := none
    return result
end Accord.Stage.TypeFlow
