import Accord.IR.Lower.Context

/-! 只读槽位跨普通函数时，仍共享整棵资源树。下标作为普通 usize 实参传递，
    静态列号留在特化的函数体中。两个下标值不同的调用共用同一个过程。 -/
namespace Accord.Lower.Views

private abbrev Path := List (Token × Option Nat)
private abbrev Env := List (String × Path)
private abbrev Key := String × List (List (Option Nat))

private structure State where
  funcs : Array Func
  modes : Modes
  cache : List (Key × String) := []

private abbrev Gen := StateT State (Except String)

private def pathOf (env : Env) (x : Token) : Path := (env.lookup x.text).getD []

private def declare (env : Env) (x : Token) (ty : Option Ty) (e : Expr) : Env := Id.run do
  if let .call k args := e then
    if let #[.var root,.var i,.num _ col] := args then
      if k.text == "#view" && ty.any Ty.resource then
        let field := if col == 0 then none else some (col.toNat - 1)
        return (x.text,pathOf env root ++ [(i,field)]) :: env
    if k.loan? == some .readOnly then
      if let #[.var src] := args then return (x.text,pathOf env src) :: env
  return (x.text,[]) :: env

-- 先注册再展开函数体，递归复用相同的路径形状。改变形状的递归受特化预算限制。
private def specialize (site : Token) (f : Func) (modes : List Passing)
    (paths : List Path) : Gen String := do
  let key : Key := (f.name.text,paths.map fun p => p.map Prod.snd)
  let s ← get
  if let some name := s.cache.lookup key then return name
  if s.cache.length >= 256 then throw (site.error "LIMIT: 槽位路径特化过多")
  if f.ffi.isSome then throw (site.error "LOAN: 不能向外部函数传递容器内部的借用")
  let name := {f.name with text := s!"#view{s.cache.length}.{f.name.text}"}
  let mut args := #[]
  let mut viewParams := []
  for (arg,_) in f.params, path in paths do
    if path.isEmpty then continue
    let mut steps := #[]
    for (_,col) in path do
      let i := {arg with text := s!"#indexArg{args.size}"}
      args := args.push (i,Ty.integer .usize)
      steps := steps.push (i,col)
    viewParams := (arg.text,steps.toList) :: viewParams
  let widths := if f.widths.isEmpty then [] else f.widths ++ List.replicate args.size 1
  let copy := {f with name, exported := false, widths, viewParams, groups := [(f.params ++ args).toList]}
  let contract := modes ++ List.replicate args.size .value
  set {s with funcs := s.funcs.push copy, modes := (name.text,contract) :: s.modes,
              cache := (key,name.text) :: s.cache}
  return name.text

private def call (env : Env) (site : Token) (args : Array Expr) : Gen (Token × Array Expr) := do
  if env.isEmpty then return (site,args)
  let paths := args.toList.map fun a => match a with
    | .var x => pathOf env x
    | _ => []
  if paths.all List.isEmpty then return (site,args)
  let s ← get
  let some modes := s.modes.lookup site.text | return (site,args)
  let some f := s.funcs.find? (·.name.text == site.text) | return (site,args)
  unless modes.length == args.size do throw (site.error "ARITY: 借读需要完整实参")
  for p in paths, m in modes do
    unless p.isEmpty || m == .shared do
      throw (site.error "LOAN_READONLY: 容器子资源只能传给 ref 形参")
  let name ← specialize site f modes paths
  let indices := paths.flatten.map fun (i,_) => Expr.var i
  return ({site with text := name},args ++ indices.toArray)

private partial def expr (env : Env) : Expr → Gen Expr
  | .call t args => do
    let (k,xs) ← call env t (← args.mapM (expr env))
    return .call k xs
  | .binary t a b => return .binary t (← expr env a) (← expr env b)
  | .alloc t e => return .alloc t (← expr env e)
  | e => pure e

private partial def block (start : Env) (stmts : Array Stmt) : Gen (Array Stmt) := do
  let mut env := start
  let mut out := #[]
  for stmt in stmts do
    let map := expr env
    let mut next := stmt
    match stmt with
    | .bind x a e =>
      next := .bind x a (← map e)
      env := declare env x a e
    | .scatter t args fields fill =>
      let (k,xs) ← call env t (← args.mapM map)
      next := .scatter k xs fields fill
      if !env.isEmpty then
        for (x,_) in fields do env := (x.text,[]) :: env
    | .assign x e => next := .assign x (← map e)
    | .write x e => next := .write x (← map e)
    | .discard t e => next := .discard t (← map e)
    | .ret t e => next := .ret t (← map e)
    | .attempt t e x a b =>
      next := .attempt t (← map e) x (← block ((x.text,[]) :: env) a) (← block env b)
    | .scope t body => next := .scope t (← block env body)
    | .branch t e a b => next := .branch t (← map e) (← block env a) (← block env b)
    | .loop t e body => next := .loop t (← map e) (← block env body)
    | _ => pure ()
    out := out.push next
  return out

private partial def usesView (stmts : Array Stmt) : Bool :=
  stmts.any fun
    | .bind _ _ (.call k _) => k.text == "#view"
    | .scope _ b | .loop _ _ b => usesView b
    | .branch _ _ a b | .attempt _ _ _ a b => usesView a || usesView b
    | _ => false

def run (m : Module) (ms : Modes) : Check (Module × Modes) := do
  let mut state : State := {funcs := m.funcs, modes := ms}
  let mut index := 0
  while index < state.funcs.size do
    let f := state.funcs[index]!
    if !f.viewParams.isEmpty || usesView f.body then
      let (body,s) ← (block f.viewParams f.body).run state
      state := {s with funcs := s.funcs.set! index {f with body}}
    index := index + 1
  return ({m with funcs := state.funcs},state.modes)

end Accord.Lower.Views
