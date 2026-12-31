import Accord.Frontend.Generators

/-! import! 在宏展开前收集字面路径，展开后按词法作用域绑定。
模块参数按模块身份特化，普通的调用、资源交接与代码生成仍走同一条路径。 -/
namespace Accord.LocalModules

structure Bindings where
  top : Array (Token × Token × Bool) := #[]
  qualified : List String := []
  libraries : Array Token := #[]
  active : Bool := false
  deriving Inhabited

structure Part where
  key : String
  direct : List String
  libs : List String
  ast : Module
  -- 依赖包的模块即使只通过普通 import 打开，也拥有独立的声明身份。
  isolated : Bool := false
  bindings : Bindings := {}
  -- import! 只授予已选择的限定成员，不能顺带开放短方法名。
  selectedLocals : List String := []
  selectedLibs : List String := []
  -- 未经模块选择的自由名字仍须在普通导入环境可见。
  freeNames : Array Token := #[]
  deriving Inhabited

namespace Values

private def marker := "__#import#"

-- 文件顶层只允许静态绑定。块内保留 let 的位置，由后面的 AST 遍历决定其作用域。
def extract (ts : Array Token) (scope : Package.Scope) : Except String (Bindings × Array Token) := do
  let mut info : Bindings := {}
  let mut out := #[]
  let mut i := 0
  let mut depth := 0
  let word := fun (j : Nat) => (ts[j]?.map Token.text).getD ""
  while i < ts.size do
    let t := ts[i]!
    if t.text == "{" then depth := depth+1
    if t.text == "}" then depth := depth-1
    if t.text == "Module" then info := {info with active := true}
    let ann := word (i+2) == ":" && word (i+3) == "Module"
    let eq := if ann then i+4 else i+2
    let request ← Imports.binding? ts i
    if t.text != "let" || (depth > 0 && request.isNone) || word eq != "=" then
      out := out.push t
      i := i+1
      continue
    let x := ts[i+1]!
    unless Parse.isName x.text do throw (x.error "MODULE: 需要绑定名")
    info := {info with active := true}
    let mut rhs := ts[eq+1]!
    let mut stop := eq+2
    if let some (std,k,last) := request then
      let path := if std then (if k.text.isEmpty then "std" else "std." ++ k.text)
                  else (scope.resolve k.text).key
      if std then
        if !k.text.isEmpty then info := {info with libraries := info.libraries.push k}
      else info := {info with qualified := path :: info.qualified}
      rhs := {k with text := marker ++ path}
      stop := last
    else
      unless Parse.isName rhs.text do throw (rhs.error "MODULE: 顶层 let 需要模块或成员")
      while word stop == "." && Parse.isName (word (stop+1)) do
        rhs := {rhs with text := rhs.text ++ "." ++ word (stop+1)}
        stop := stop+2
      unless word stop == ";" do throw (rhs.error "MODULE: 顶层 let 只绑定模块或成员")
    if depth == 0 then
      info := {info with top := info.top.push (x,rhs,ann)}
    else out := out ++ ts.extract i (eq+1) ++ #[rhs,ts[stop]!]
    i := stop+1
  return (info,out)

-- 普通源码标识符不能含 #。路径的分段仍可区分 a.b 与 a_b。
private def identityOf (path name : String) :=
  if path.isEmpty then name else name ++ "#mod#" ++ path.replace "." "#"

private structure Member where
  canonical : String
  visible : Bool
  deriving Inhabited

private abbrev Members := Std.HashMap String Member

private structure Space where
  members : Members := {}
  deriving Inhabited

private def describe (part : Part) (isolated : Bool) : Except String Space := do
  let m := part.ast
  let idOf := fun n => identityOf (if isolated then part.key else "") n
  let mut members : Members := {}
  for f in m.funcs do
    if f.name.text == "main" && !part.key.isEmpty then
      throw (f.name.error "IMPORT: 只有入口文件可以声明 main")
    -- 宿主符号原样保留，不能改写外部 ABI。
    let key := if f.ffi.isSome then f.name.text else
      match f.name.text.splitOn "." with
      | [owner,k] =>
        -- 同一类型经模块别名、类型别名或直接路径调用，都指向同一个声明。
        let headName := match f.method, f.receiver? with
          | some _, some (.named n) | some _, some (.applied n _) => s!"#method[{idOf n}]"
          | _, _ => idOf owner
        headName ++ "." ++ k
      | _ => idOf f.name.text
    members := members.insert f.name.text ⟨key,f.exported⟩
  for r in m.records do
    members := members.insert r.name.text ⟨idOf r.name.text,m.publicTypes.contains r.name.text⟩
  for d in m.enums do
    let pub := m.publicTypes.contains d.name.text
    members := members.insert d.name.text ⟨idOf d.name.text,pub⟩
    for (k,_) in d.variants do
      members := members.insert k.text ⟨idOf k.text,pub⟩
      members := members.insert (d.name.text ++ "." ++ k.text) ⟨idOf d.name.text ++ "." ++ idOf k.text,pub⟩
  for d in m.interfaces do
    let pub := m.publicTypes.contains d.name.text
    members := members.insert d.name.text ⟨idOf d.name.text,pub⟩
    for (k,_) in d.methods do
      members := members.insert (d.name.text ++ "." ++ k.text) ⟨idOf d.name.text ++ "." ++ k.text,pub⟩
  return {members}

private inductive Value where
  | mod (path : String)
  | decl (name : String)
  | localVar
  deriving Inhabited, BEq

private abbrev Env := List (String × Value)

private structure Context where
  spaces : Std.HashMap String Space
  templates : Std.HashMap String (Nat × Func)
  target : IntTarget
  rename : Std.HashSet String := {}
  parentHandler : Option Token := none
  deriving Inhabited

private structure Job where
  owner : Nat
  f : Func
  args : Env

private structure State where
  std : Std.HashMap String Space := {}
  imports : Array Token := #[]
  jobs : Array Job := #[]
  keys : Std.HashSet String := {}
  remaining : Nat
  -- 各文件只接收真正选过的模块。其声明身份不能由源代码拼出。
  dependencies : List String := []
  libraries : List String := []
  freeNames : Std.HashMap String Token := {}
  captures : Std.HashSet String := {}

private abbrev Resolve := StateT State (Except String)

private def standard (ctx : Context) (t : Token) (lib : String) : Resolve Space := do
  if let some s := (← get).std[lib]? then return s
  let k := {t with text := lib}
  let platforms ← ofExcept (Stdlib.platformsFor #[k] ctx.target)
  let (m,scopes) ← ofExcept (Stdlib.link #[k] platforms {target := ctx.target} true)
  let some scope := scopes.find? (·.name == lib) | throw (t.error s!"MODULE: std.{lib} 不能作为普通模块")
  let mut members : Members := {}
  for n in scope.symbols do
    let f := m.funcs.find? (·.name.text == n)
    let visible := !f.any (·.libraryPrivate)
    let name := (n.dropPrefix (Stdlib.stem lib ++ ".")).toString
    members := members.insert name ⟨n,visible⟩
  let s : Space := {members}
  modify fun st => {st with std := st.std.insert lib s, imports := st.imports.push k}
  return s

private def space (ctx : Context) (t : Token) (path : String) : Resolve Space := do
  if path == "std" then return {}
  if path.startsWith "std." then return ← standard ctx t (path.drop 4).toString
  let some s := ctx.spaces[path]? | throw (t.error s!"IMPORT: 未加载模块 {path}")
  return s

private partial def member (ctx : Context) (t : Token) (path n : String) : Resolve Value := do
  if path == "std" then
    -- 从根选择模块时，按完整登记路径分开模块与成员，不把目录当模块。
    let mut parts := n.splitOn "."
    let mut key := ""
    while let part :: rest := parts do
      key := if key.isEmpty then part else key ++ "." ++ part
      if Stdlib.isModule key then
        let sub := "std." ++ key
        if rest.isEmpty then
          discard (standard ctx t key)
          return .mod sub
        return ← member ctx t sub (String.intercalate "." rest)
      parts := rest
    throw (t.error s!"IMPORT: 未知标准库 std.{n}")
  let s ← space ctx t path
  let some decl := s.members[n]? | throw (t.error s!"MODULE: {path} 没有成员 {n}")
  unless decl.visible do throw (t.error s!"PRIVATE: {path}.{n} 未公开")
  if path.startsWith "std." then
    let lib := (path.drop 4).toString
    modify fun st => if st.libraries.contains lib then st else {st with libraries := lib :: st.libraries}
  else
    modify fun st => if st.dependencies.contains path then st else {st with dependencies := path :: st.dependencies}
  return .decl decl.canonical

private def lookup (ctx : Context) (env : Env) (t : Token) : Resolve (Option Value) := do
  if t.text.startsWith marker then
    let path := (t.text.drop marker.length).toString
    discard (space ctx t path)
    return some (.mod path)
  let root :: rest := t.text.splitOn "." | return none
  let some v := env.lookup root | return none
  if rest.isEmpty then return some v
  match v with
  | .localVar => return none
  | .mod path => return some (← member ctx t path (String.intercalate "." rest))
  | .decl n =>
    let suffix := String.intercalate "." rest
    if let some (.decl tag) := env.lookup t.text then return some (.decl tag)
    return some (.decl (n ++ "." ++ suffix))

-- 有些标准库入口（如 runtime_id）在链接后保留裸名，不能被同名局部变量捕获。
private def binder (ctx : Context) (x : Token) : Token :=
  if ctx.rename.contains x.text then {x with text := x.text ++ "#local"} else x

private def resolveName (ctx : Context) (env : Env) (t : Token) (contextual := false) : Resolve Token := do
  match ← lookup ctx env t with
  | some (.mod _) => throw (t.error "MODULE: 模块只能在编译期绑定、选取成员或作为 Module 实参")
  | some (.decl n) =>
    if env.lookup n == some .localVar && !ctx.rename.contains n then
      modify fun st => {st with captures := st.captures.insert n}
    return {t with text := n}
  | some .localVar => return binder ctx t
  | none =>
    let root := (t.text.splitOn ".").headD ""
    if ctx.rename.contains root && env.lookup root == some .localVar then
      return {t with text := root ++ "#local" ++ (t.text.drop root.length).toString}
    unless contextual || (env.lookup root).isSome do
      modify fun st => {st with freeNames := st.freeNames.insert t.text t}
    return t

private partial def resolveTy (ctx : Context) (env : Env) (t : Token) (ty : Ty) : Resolve Ty := do
  let visit := resolveTy ctx env t
  let name := fun n => resolveName ctx env {t with text := n}
  match ty with
  | .named "Module" => throw (t.error "MODULE: 只允许静态形参或模块绑定使用 Module")
  | .named n => return .named (← name n).text
  | .applied n args => return .applied (← name n).text (← args.mapM visit)
  | .arrow ps r => return .arrow (← ps.mapM visit) (← visit r)
  | .cell a => return .cell (← visit a)
  | _ => return ty

private def refToken : Expr → Option Token
  | .var t => some t
  | .field x k => some {x with text := x.text ++ "." ++ k.text}
  | _ => none

private def staticValue (ctx : Context) (env : Env) (e : Expr) : Resolve (Option Value) := do
  let some t := refToken e | return none
  lookup ctx env t

-- 递归回边先命中已登记的实例，别名和导入位置不参与键。
private def schedule (ctx : Context) (env : Env) (site : Token) (owner : Nat)
    (f : Func) (args : Array Expr) : Resolve (Token × Array Expr) := do
  unless args.size == f.params.size do throw (site.error "ARITY: Module 特化需要完整实参")
  let mut names := #[]
  let mut bindings := []
  let mut runtime := #[]
  for (x,a) in f.params, arg in args do
    if a != .named "Module" then
      runtime := runtime.push arg
      continue
    let some (.mod path) ← staticValue ctx env arg | throw (site.error s!"MODULE: {x.text} 需要静态模块实参")
    bindings := (x.text,Value.mod path) :: bindings
    names := names.push path
  let key := site.text ++ "#modules#" ++ (String.intercalate "," names.toList).replace "." "#"
  let st ← get
  unless st.keys.contains key do
    if st.remaining == 0 then throw (site.error "LIMIT: L2 模块特化实例数超限")
    let g := {f with name.text := key, instantiatedAt := some site}
    set {st with keys := st.keys.insert key, remaining := st.remaining - 1,
                 jobs := st.jobs.push ⟨owner,g,bindings⟩}
  return ({site with text := key},runtime)

private partial def expression (ctx : Context) (env : Env) (e : Expr) : Resolve Expr := do
  let visit := expression ctx env
  match e with
  | .var _ | .field .. =>
    if let .field x k := e then
      if env.lookup x.text == some .localVar then return .field (binder ctx x) k
    let some t := refToken e | return e
    let k ← resolveName ctx env t
    if ctx.templates.contains k.text && env.lookup t.text != some .localVar then
      throw (t.error "MODULE: 模块模板需要静态实参")
    if k.text == t.text then return e
    return .var k
  | .call t args =>
    -- 后缀的短方法名由接收者决定，不跟随模块中的普通函数重命名。
    if t.postfixCall then return .call t (← args.mapM visit)
    -- 仅处理 Release 中唯一的归还调用，按实现所在模块解析函数名。
    if let some handler := ctx.parentHandler.filter (fun h => t.text == "parent." ++ h.text) then
      let target ← resolveName ctx env handler
      return .call {t with text := "parent." ++ target.text} (← args.mapM visit)
    let k ← resolveName ctx env t
    let template := if env.lookup t.text == some .localVar then none else ctx.templates[k.text]?
    let (k,args) ← if let some (i,f) := template then
        schedule ctx env k i f args
      else pure (k,args)
    return .call k (← args.mapM visit)
  | .binary op l r => return .binary op (← visit l) (← visit r)
  | .alloc t init => return .alloc t (← visit init)
  | .clone x => return .clone (← resolveName ctx env x)
  | .read x => return .read (← resolveName ctx env x)
  | _ => return e

private def hide (env : Env) (xs : List Token) : Env :=
  xs.foldl (fun acc x => (x.text,.localVar) :: acc) env

private partial def block (ctx : Context) (outer : Env) (body : Array Stmt)
    (parameters : List String := []) : Resolve (Array Stmt) := do
  let mut env := outer
  let mut names := parameters
  let mut erased := []
  let mut out := #[]
  for stmt in body do
    let expr := expression ctx env
    let name := fun t => resolveName ctx env t
    let nested := fun code => block ctx env code []
    match stmt with
    | .bind x ann rhs | .bindMatch _ x ann rhs =>
      let ok := stmt matches .bindMatch ..
      let value ← staticValue ctx env rhs
      let aliasMember := match refToken rhs with
        | some t => (env.lookup ((t.text.splitOn ".").headD "")).any (· matches .mod ..)
        | _ => false
      if (value.any (· matches .mod ..)) || (aliasMember && ann.isNone && !ok) then
        if names.contains x.text then throw (x.error s!"DUPLICATE: {x.text} 重名")
        if ok || ann.any (· != .named "Module") then throw (x.error "MODULE: 模块不能绑定为运行期值")
        let some v := value | throw (x.error "MODULE: 缺少静态成员")
        env := (x.text,v) :: env
        erased := x.text :: erased
      else
        if erased.contains x.text then throw (x.error s!"DUPLICATE: {x.text} 重名")
        let ann ← ann.mapM (resolveTy ctx env x)
        let rhs ← expr rhs
        if let .bindMatch pat .. := stmt then
          let family ← pat.family.mapM name
          let keep ← resolveName ctx env pat.keep true
          let stop ← resolveName ctx env pat.stop true
          let target ← resolveName ctx env pat.target true
          out := out.push (.bindMatch {pat with family,keep,stop,target} (binder ctx x) ann rhs)
        else out := out.push (.bind (binder ctx x) ann rhs)
        env := (x.text,.localVar) :: env
      names := x.text :: names
    | .cases p src arms =>
      let arms ← arms.mapM fun (tag,arg,body) => do
        return (← resolveName ctx env tag true,arg.map (binder ctx),← block ctx (hide env arg.toList) body [])
      out := out.push (.cases p (← name src) arms)
    | .unpack ctor xs src =>
      out := out.push (.unpack (← name ctor) (xs.map (binder ctx)) (← name src))
      env := hide env xs.toList
      names := xs.toList.map (·.text) ++ names
    | .scope p code => out := out.push (.scope p (← nested code))
    | .loop p cond code => out := out.push (.loop p (← expr cond) (← nested code))
    | .branch p cond yes no => out := out.push (.branch p (← expr cond) (← nested yes) (← nested no))
    | .attempt p init x yes no =>
      out := out.push (.attempt p (← expr init) (binder ctx x) (← block ctx (hide env [x]) yes []) (← nested no))
    | .ret p e => out := out.push (.ret p (← expr e))
    | .discard p e => out := out.push (.discard p (← expr e))
    | .assign x e => out := out.push (.assign (← name x) (← expr e))
    | .write x e => out := out.push (.write (← name x) (← expr e))
    | .jump _ => out := out.push stmt
    | _ => throw "MODULE: 模块绑定必须先于资源交接展开"
  return out

private def isTemplate (f : Func) : Bool := f.params.any (·.2 == .named "Module")

private def rewriteFunction (ctx : Context) (outer : Env) (f : Func) (args : Env) : Resolve Func := do
  let vars := f.inferred ++ (f.params.toList.filterMap fun (x,_) =>
    if f.declaresType x.text then some x else none)
  let types := args ++ hide outer vars
  let mut groups := #[]
  for group in f.groups do
    let mut ps := #[]
    for (x,ty) in group do
      if ty == .named "Module" then
        if (args.lookup x.text).isNone then throw (x.error "MODULE: 此处不支持静态模块形参")
        continue
      ps := ps.push (binder ctx x,← resolveTy ctx types x ty)
    if !ps.isEmpty then groups := groups.push ps.toList
  let params := f.params.toList.map (·.1)
  let env := args ++ hide types params
  let clauses ← f.clauses.mapM fun c => do
    return {c with expr := ← expression {ctx with parentHandler := none} (("out",.localVar) :: env) c.expr}
  let constraints ← f.constraints.mapM fun (k,t) => do return (← resolveName ctx types k,t)
  let body ← block ctx env f.body (params.map (·.text))
  let intents := (f.intents.filter fun (n,_) => (args.lookup n).isNone).map fun (n,i) =>
    ((binder ctx {f.name with text := n}).text,i)
  return {f with groups := if groups.isEmpty then [[]] else groups.toList,
                 parentSource := f.parentSource.map (binder ctx),
                 intents, clauses, constraints, body, result := ← resolveTy ctx types f.name f.result}

private def function (ctx : Context) (outer : Env) (f : Func) (args : Env := []) : Resolve Func := do
  let start ← get
  let result ← rewriteFunction ctx outer f args
  let rename := (← get).captures
  if rename.isEmpty then return result
  -- 只重写实际发生捕获的函数。恢复队列和预算，使一次特化仍只计一次。
  set start
  rewriteFunction {ctx with rename} outer f args

private def fileEnv (ctx : Context) (part : Part) : Resolve Env := do
  let mut env : Env := []
  for path in part.direct ++ [part.key] do
    let some s := ctx.spaces[path]? | throw s!"IMPORT: 缺少模块 {path}"
    for (n,d) in s.members do
      if path != part.key && !d.visible then continue
      if (env.lookup n).isSome then throw s!"IMPORT: {part.key} 中的 {n} 重名，请用 import! 分别绑定"
      env := (n,.decl d.canonical) :: env
  for (x,rhs,ann) in part.bindings.top do
    if (env.lookup x.text).isSome then throw (x.error s!"DUPLICATE: {x.text} 重名")
    let some v ← lookup ctx env rhs | throw (rhs.error "MODULE: 需要已绑定的模块或成员")
    if ann && !(v matches .mod ..) then throw (x.error "MODULE: 该成员不是模块")
    env := (x.text,v) :: env
  return env

private def translate (ctx : Context) (env : Env) (m : Module) : Resolve Module := do
  let name := fun t => resolveName ctx env t
  let mut funcs := #[]
  for f in m.funcs do
    if isTemplate f then continue
    let some (.decl canonical) := env.lookup f.name.text
      | throw (f.name.error "MODULE: 函数不在所属模块中")
    funcs := funcs.push (← function ctx env {f with name.text := canonical})
  let records ← m.records.mapM fun d => do
    let fields ← d.fields.mapM fun (k,t) => do return (k,← resolveTy ctx (hide env d.parameters) k t)
    return {d with name := ← name d.name, fields}
  let enums ← m.enums.mapM fun d => do
    let variants ← d.variants.mapM fun (k,t) => do return (← name k,← resolveTy ctx (hide env d.parameters) k t)
    let nullary ← d.nullary.mapM fun n => do return (← name {d.name with text := n}).text
    return {d with name := ← name d.name, variants, nullary}
  let interfaces ← m.interfaces.mapM fun d => do
    -- 只限定接口身份。方法、权限表及 impl 中的对应项保留同一短名。
    let methods ← d.methods.mapM fun (k,t) => do return (k,← resolveTy ctx env k t)
    return {d with name := ← name d.name, methods}
  let implementations ← m.implementations.mapM fun imp => do
    let methods ← imp.methods.mapM fun f => do
      let parentHandler := if imp.name.text == "Release" then f.parentHandler? else none
      function {ctx with parentHandler} env f
    let constraints ← imp.constraints.mapM fun (k,t) => do return (← name k,t)
    return {imp with name := ← name imp.name, receiver := ← resolveTy ctx env imp.name imp.receiver,
                     methods, constraints}
  let publicTypes ← m.publicTypes.mapM fun n => do return (← name {text := n, line := 0, col := 0}).text
  let privateFields ← m.privateFields.mapM fun (n,key) => do
    return ((← name {text := n, line := 0, col := 0}).text,key)
  let layouts ← m.layouts.mapM fun (n,size,align) => do
    return ((← name {text := n, line := 0, col := 0}).text,size,align)
  return {m with funcs,records,enums,interfaces,implementations,publicTypes,privateFields,layouts}

private def finish (p : Part) (ast : Module) : Resolve Part := do
  let st ← get
  set {st with dependencies := [], libraries := [], freeNames := {}}
  return {p with ast, selectedLocals := st.dependencies ++ p.selectedLocals,
                 selectedLibs := st.libraries ++ p.selectedLibs,
                 freeNames := p.freeNames ++ st.freeNames.toArray.map Prod.snd}

private def process (ctx : Context) (parts : Array Part) : Resolve (Array Part) := do
  let mut result := #[]
  let mut envs := #[]
  for part in parts do
    let env ← fileEnv ctx part
    envs := envs.push env
    result := result.push (← finish part (← translate ctx env part.ast))
  let mut i := 0
  while let some job := (← get).jobs[i]? do
    let p := result[job.owner]!
    let f ← function ctx envs[job.owner]! job.f job.args
    -- 依赖的 pub 用来检查模块间调用。入口的静态模板没有可导出的 C 签名。
    let f := if p.key.isEmpty then {f with exported := false} else f
    let m := {p.ast with funcs := p.ast.funcs.push f}
    result := result.set! job.owner (← finish p m)
    i := i+1
  return result

def lower (parts : Array Part) (target : IntTarget) (limits : Stage.Limits) :
    Except String (Array Part × Array Token × Stage.Limits) := do
  if !parts.any (fun p => p.isolated || p.bindings.active) then return (parts,#[],limits)
  let qualified := parts.toList.flatMap (·.bindings.qualified)
  let mut spaces : Std.HashMap String Space := {}
  let mut templates : Std.HashMap String (Nat × Func) := {}
  for p in parts, i in [:parts.size] do
    let s ← describe p (p.isolated || qualified.contains p.key)
    spaces := spaces.insert p.key s
    let mut seen : Std.HashSet String := {}
    for f in p.ast.funcs do
      if seen.contains f.name.text then throw (f.name.error "DUPLICATE: 函数重名")
      seen := seen.insert f.name.text
      if !isTemplate f then continue
      if f.ffi.isSome || f.name.text == "main" then throw (f.name.error "MODULE: 运行时入口不能接收模块")
      let params := f.params.toList.map (·.1.text)
      if params.eraseDups.length != params.length then throw (f.name.error "DUPLICATE: 模板形参重名")
      let key := s.members[f.name.text]!.canonical
      if templates.contains key then throw (f.name.error "IMPORT: 模块模板重名")
      templates := templates.insert key (i,f)
  let (out,st) ← (process {spaces,templates,target} parts).run {remaining := limits.instances}
  return (out,st.imports,{limits with instances := st.remaining})

end Values
end Accord.LocalModules
