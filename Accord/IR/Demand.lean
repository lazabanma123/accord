import Accord.IR.Lower
import Accord.Interpreter.Runtime
import Accord.Frontend.Syntax

/-! 静态需求只从类型位置出发，在当前块内向前找到绑定，再沿直接调用传播到形参。 -/
namespace Accord.Stage

abbrev Needs := List (String × List Nat)

-- 保留要求静态实参的调用位置，穿过中间绑定后仍能解释提升原因。
structure Demand where
  sites : List (String × Token) := []
  bindings : List (List Nat × Token) := []
  deriving Inhabited

def Demand.names (s : Demand) := s.sites.map Prod.fst

private def Demand.merge (a b : Demand) : Demand :=
  ⟨a.sites ++ b.sites, a.bindings ++ b.bindings⟩

private def Demand.hide (s : Demand) (x : Token) : Demand :=
  {s with sites := s.sites.filter (·.1 != x.text)}

-- all 也用于收集独立 L2 调用所需的普通过程。
private partial def sitesOf (needs : Needs) (all : Bool) (e : Expr) (site : Option Token := none) :
    List (String × Token) := Id.run do
  match e with
  | .var t | .read t | .clone t | .field t _ => return if all then [(t.text,site.getD t)] else []
  | .alloc _ v => return sitesOf needs all v site
  | .binary _ a b => return sitesOf needs all a site ++ sitesOf needs all b site
  | .call t args =>
    if t.text == "type_of" then return []
    let ns := (needs.lookup t.text).getD []
    let mut xs := if all then [(t.text,site.getD t)] else []
    for a in args, i in [:args.size] do
      let origin := if !all && ns.contains i then some t else site
      xs := sitesOf needs (all || ns.contains i) a origin ++ xs
    return xs
  | _ => return []

def uses (needs : Needs) (all : Bool) (e : Expr) := (sitesOf needs all e).map Prod.fst

partial def scan (needs : Needs) (body : Array Stmt) (path : List Nat := [])
    (all := false) (direct : Option (Expr → List (String × Token)) := none) : Demand := Id.run do
  let visit := direct.getD (fun e => sitesOf needs all e)
  let mut s : Demand := {}
  for k in [:body.size] do
    let i := body.size - 1 - k
    let here := i :: path
    let sub := fun j b => scan needs b (j :: here) all direct
    let add := fun e => s.merge {sites := visit e}
    match body[i]! with
    | .bind x _ e =>
      if let some p := if all || direct.isSome then none else s.sites.lookup x.text then
        s := (s.hide x).merge {sites := sitesOf needs true e (some p), bindings := [(here,p)]}
      else s := (if all then s else s.hide x).merge {sites := visit e}
    | .bindMatch _ x _ e =>
      -- 成功载荷由运行期控制流产生，不能把它当作普通静态绑定求值。
      s := (if all then s else s.hide x).merge {sites := visit e}
    | .assign _ e | .ret _ e | .discard _ e | .write _ e => s := add e
    | .scope _ b => s := s.merge (sub 0 b)
    | .branch _ e a b => s := ((add e).merge (sub 0 a)).merge (sub 1 b)
    | .loop _ e b => s := (add e).merge (sub 0 b)
    | .attempt _ e t a b =>
      let ok := sub 0 a
      s := ((add e).merge (if all then ok else ok.hide t)).merge (sub 1 b)
    | .cases _ _ arms =>
      for (_,x,b) in arms, j in [:arms.size] do
        let a := sub j b
        s := s.merge (if all then a else (x.map a.hide).getD a)
    | _ => pure ()
  return s

def typeTy := Ty.named "Type"
def ctorTy := Ty.arrow [typeTy] typeTy

def inferNeeds (fs : Array Func) : Needs := Id.run do
  let base := [("Array",[1])]
  let mut prev := base
  -- 每个位置最多加入一次。
  for _ in [:(fs.foldl (fun n f => n + f.params.size) 2)] do
    let mut next := base
    for f in fs do
      let s := scan prev f.body
      let mut ns := []
      for (x,a) in f.params, i in [:f.params.size] do
        if a == typeTy || a == ctorTy || f.result == typeTy || s.names.contains x.text then
          ns := i :: ns
      if !ns.isEmpty then next := (f.name.text,ns.reverse) :: next
    if prev == next then break
    prev := next
  return prev

-- 只复制可达的普通过程。独立 main 不共享目标程序的资源、栈或预算。
def evaluate (m : Module) (needs : Needs) (site : Token) (ty : Ty)
    (e : Expr) (bindings : Array Stmt) (fuel heap : Nat) : Check (Int × Nat) := do
  unless ty.intKind?.isSome do throw (site.error "L2: 跨阶段值需要整数类型")
  let mut names := uses [] true e
  let mut helpers := #[]
  for _ in [:m.funcs.size+1] do
    let mut changed := false
    for f in m.funcs do
      if !names.contains f.name.text || helpers.any (fun (g : Func) => g.name.text == f.name.text) then
        continue
      if f.ffi.isSome then throw (f.name.error s!"L2: 静态值依赖外部函数 {f.name.text}，禁止编译期执行")
      if f.name.text == "main" || (needs.lookup f.name.text).isSome ||
          f.needsTypes || f.result == typeTy then
        throw (f.name.error "L2: 此处需要独立的普通辅助函数")
      helpers := helpers.push f
      let predicates := f.clauses.flatMap fun cl => uses [] true cl.expr
      names := (names ++ (scan [] f.body [] true).names ++ predicates).eraseDups
      changed := true
    if !changed then break
  let entry : Func := {
    name := {site with text := "main"}, exported := false,
    groups := [[]], result := ty, body := bindings.push (.ret site e)}
  -- 保留不透明类型的清理声明以验证类型完整性。L2 没有宿主执行权限。
  let closers := m.funcs.filter fun f => m.handles.any (·.release.text == f.name.text)
  let ps ← compile {m with funcs := (helpers ++ closers).push entry} false
  let some p := ps.find? (·.name == "main") | throw "L2: 缺少求值入口"
  let exec := Run.Execution.mk (some heap) fuel none none none
  let f ← Run.executeCode ps 1 p.code {exec}
  let .scalar n ← Run.finish f | throw "L2: 需要整数结果"
  if f.exec.remaining != some heap then throw "LEAK: L2 分配预算未恢复"
  return (n,f.exec.fuel)

end Accord.Stage
