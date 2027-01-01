import Accord.Frontend.ModuleValues

/-! 本地模块各自展开、解析和检查名字，再进入同一次特化与资源检查。 -/
namespace Accord.LocalModules

private structure Symbol where
  owner : String
  visible : Bool
  token : Token

private abbrev Index := Std.HashMap String Symbol

private def declarations (m : Module) : Array (Token × Bool) := Id.run do
  let mut names := m.funcs.map (fun f => (f.name,f.exported))
  for h in m.handles do names := names.push (h.name,false)
  for r in m.records do names := names.push (r.name,m.publicTypes.contains r.name.text)
  for d in m.enums do
    let exported := m.publicTypes.contains d.name.text
    names := names.push (d.name,exported) ++ d.variants.map (fun (t,_) => (t,exported))
    for (tag,_) in d.variants do
      names := names.push ({tag with text := d.name.text ++ "." ++ tag.text},exported)
  for d in m.interfaces do
    let exported := m.publicTypes.contains d.name.text
    names := names.push (d.name,exported)
    for (k,_) in d.methods do
      names := names.push ({k with text := d.name.text ++ "." ++ k.text},exported)
  return names

private def index (parts : Array Part) : Except String Index := do
  let mut table : Index := {}
  for part in parts do
    for (t,visible) in declarations part.ast do
      if !part.key.isEmpty && t.text == "main" then
        throw (t.error "IMPORT: 只有入口文件可以声明 main")
      if let some prev := table[t.text]? then
        if prev.owner != part.key then
          let here := if part.key.isEmpty then "入口" else part.key
          throw (t.error s!"IMPORT: {here} 的 {t.text} 与 {prev.owner} 在 {prev.token.location} 的声明重名")
      table := table.insert t.text ⟨part.key,visible,t⟩
  return table

-- 标准库沿用原本的依赖闭包。本地模块只开放直接导入的 pub 名字。
private structure Access where
  part : Part
  table : Index
  visibleLibs : List String
  hidden : Std.HashMap String String
  typeVars : List String := []

private def accessFor (part : Part) (table : Index) (scopes : Array Stdlib.Scope) : Access := Id.run do
  let seen := Stdlib.dependencyClosure scopes part.libs
  let mut hidden : Std.HashMap String String := {}
  for s in scopes do
    if !seen.contains s.name then
      for n in s.symbols do hidden := hidden.insert n s.name
  return {part,table,hidden,visibleLibs := seen}

private def Access.check (a : Access) (t : Token) (n : String) (api := false) : Except String Unit := do
  if let some decl := a.table[n]? then
    if decl.owner == a.part.key then
      if api && !decl.visible then throw (t.error s!"PRIVATE: 公开签名不能使用私有名字 {n}")
    else if !decl.visible then
      throw (t.error s!"PRIVATE: {n} 未在 {decl.token.location} 公开")
    else if !a.part.direct.contains decl.owner && !a.part.selectedLocals.contains decl.owner then
      throw (t.error s!"PRIVATE: 使用 {n} 需要直接 import {decl.owner};")
  else if let some lib := a.hidden[n]? then
    throw (t.error s!"PRIVATE: 使用 {n} 需要 import std.{lib};")

private partial def Access.ty (a : Access) (site : Token) (bound : List String) (api : Bool)
    (t : Ty) : Except String Unit := do
  let visit := a.ty site bound api
  match t with
  | .named n | .handle n _ => unless bound.contains n do a.check site n api
  | .applied n args =>
    unless bound.contains n do a.check site n api
    for arg in args do visit arg
  | .arrow ps r =>
    for p in ps do visit p
    visit r
  | .cell payload => visit payload
  | _ => pure ()

-- 跟踪词法绑定，避免把局部变量和字段当作跨模块的自由名字。
private partial def Access.expr (a : Access) (bound : List String) (e : Expr) : Except String Unit := do
  let visit := a.expr bound
  match e with
  | .var x => unless bound.contains x.text do a.check x x.text
  | .field x k => a.check x (x.text ++ "." ++ k.text)
  | .call t args =>
    -- x.foo() 和 make().foo() 的 foo 不会访问同名普通函数。
    -- 限定名 I.foo / T.foo 仍按整个名字检查，点调用在特化时核对 methodScopes。
    unless t.postfixCall || bound.contains t.text do a.check t t.text
    if let [x,"try_new"] := t.text.splitOn "." then
      if (x == "heap" || bound.contains x) && a.hidden["try_new"]? == some "memory.owned" then
        a.check t "try_new"
    for arg in args do visit arg
  | .alloc _ init => visit init
  | .binary _ x y => visit x; visit y
  | .clone _ | .read _ | .unit | .num .. | .byte .. | .real .. | .str .. | .bool .. => pure ()

private partial def Access.block (a : Access) (outer : List String) (body : Array Stmt) :
    Except String Unit := do
  let mut bound := outer
  for stmt in body do
    match stmt with
    | .bind x ann rhs | .bindMatch _ x ann rhs =>
      if let some t := ann then a.ty x a.typeVars false t
      if let .bindMatch pat .. := stmt then
        if let some family := pat.family then a.check family family.text
        for tag in [pat.keep,pat.stop,pat.target] do a.check tag tag.text
      a.expr bound rhs
      bound := x.text :: bound
    | .unpack ctor names _ =>
      a.check ctor ctor.text
      bound := names.toList.map (·.text) ++ bound
    | .cases _ _ arms =>
      for (tag,arg,code) in arms do
        a.check tag tag.text
        a.block (arg.toList.map (·.text) ++ bound) code
    | .branch _ cond yes no =>
      a.expr bound cond
      a.block bound yes
      a.block bound no
    | .attempt _ init x yes no =>
      a.expr bound init
      a.block (x.text :: bound) yes
      a.block bound no
    | .loop _ cond code => a.expr bound cond; a.block bound code
    | .scope _ code => a.block bound code
    | .discard _ e | .assign _ e | .write _ e | .ret _ e => a.expr bound e
    | .jump _ => pure ()
    | _ => throw "IMPORT: 解析阶段出现了内部交接指令"

private def Access.func (a : Access) (f : Func) : Except String Unit := do
  let api := f.exported && !a.part.key.isEmpty
  let vars := f.inferred.map (·.text) ++ (f.params.toList.filterMap fun (x,_) =>
    if f.declaresType x.text then some x.text else none)
  for (k,_) in f.constraints do a.check k k.text api
  for (x,t) in f.params do a.ty x vars api t
  a.ty f.name vars api f.result
  let bound := vars ++ f.params.toList.map (·.1.text)
  for c in f.clauses do a.expr ("result" :: bound) c.expr
  Access.block {a with typeVars := vars} bound f.body

private def Access.validate (a : Access) : Except String Unit := do
  let m := a.part.ast
  let api := fun (n : Token) => !a.part.key.isEmpty && m.publicTypes.contains n.text
  for r in m.records do
    let visible := api r.name && (m.opaqueOwner? r.name.text).isNone
    for (k,t) in r.fields do a.ty k (r.parameters.map (·.text)) visible t
  for d in m.enums do
    for (k,t) in d.variants do a.ty k (d.parameters.map (·.text)) (api d.name) t
  for d in m.interfaces do
    for (k,t) in d.methods do a.ty k ["Self"] (api d.name) t
  for imp in m.implementations do
    a.check imp.name imp.name.text
    a.ty imp.name [] false imp.receiver
    Interfaces.requireResourceOwner imp fun n => a.table[n]?.any (·.owner != a.part.key)
    for (k,_) in imp.constraints do a.check k k.text
    for f in imp.methods do
      if imp.name.text == "Release" then
        if let some handler := f.parentHandler? then a.check handler handler.text
      a.func f
  for f in m.funcs do a.func f

-- 普通 import 可见的完整声明身份。import! 的限定访问独立检查，
-- 不会把整个依赖（或另一个文件的 import）变成当前作用域的扩展。
private def Access.methods (a : Access) (parts : Array Part) (scopes : Array Stdlib.Scope) :
    List String := Id.run do
  let mut names := []
  for p in parts do
    let here := p.key == a.part.key
    let opened := here || a.part.direct.contains p.key
    if !opened && !a.part.selectedLocals.contains p.key then continue
    -- 限定导入的类型仍有公开固有方法，扩展只随普通导入进入作用域。
    if opened then
      for d in p.ast.interfaces do
        if here || p.ast.publicTypes.contains d.name.text then names := d.name.text :: names
    for f in p.ast.funcs do
      if f.method.isSome && (here || f.exported) then names := f.name.text :: names
  let selected := Stdlib.dependencyClosure scopes a.part.selectedLibs
  return Stdlib.methodNames scopes a.visibleLibs selected ++ names

-- 点调用可能需要在知道接收者的词法绑定后才能决定目标。
private def hasDotCall (ts : Array Token) : Bool :=
  ts.zipIdx.any fun (t,i) => t.text == "." && ts[i+2]?.any (·.text == "(")

-- 依赖的 pub 只服务于本次名字解析。对外的契约摘要和 C 导出仍属于入口。
private def merge (m : Module) (part : Part) : Module :=
  let p := part.ast
  let here := Module.localKey part.key
  let own := fun (f : Func) => {f with modulePath := part.key}
  {m with
    publicTypes := p.publicTypes
    privateFields := p.privateFields.map (fun (n,_) => (n,here)) ++ m.privateFields
    funcs := m.funcs ++ p.funcs.map fun f => {own f with exported := part.key.isEmpty && f.exported}
    handles := m.handles ++ p.handles
    layouts := m.layouts ++ p.layouts
    records := m.records ++ p.records
    enums := m.enums ++ p.enums
    interfaces := m.interfaces ++ p.interfaces
    implementations := m.implementations ++ p.implementations.map fun imp =>
      {imp with methods := imp.methods.map own}}

open Stage

-- 只向直接 import 的文件公开类型名和声明宏。缓存命中也必须比较宏体。
private structure Exports where
  names : List String
  concrete : List Token
  generators : Array Token
  deriving BEq

private def publicPart (m : Module) (generators : Array Token) : Exports := Id.run do
  let mut concrete := []
  for d in m.records do
    if d.parameters.isEmpty && m.publicTypes.contains d.name.text then concrete := d.name :: concrete
  for d in m.enums do
    if d.parameters.isEmpty && m.publicTypes.contains d.name.text then concrete := d.name :: concrete
  return ⟨m.publicTypes,concrete,generators⟩

-- 只缓存模块自身的解析结果。绑定、可见性、全局特化和权限仍按当前依赖闭包检查。
private structure Parsed where
  source : SourceUnit
  part : Part
  exports : Exports
  imported : List Exports
  ordinary : Array Token
  expanded : Array Token
  dotCalls : Bool
  before : Limits
  after : Limits

-- 同一缓存只能交给生成它的宏特化函数，策略随类型参数擦除。
structure Cache (specialize : Stage.Reflect.Prepare) where
  private mk ::
  private files : Std.HashMap String Parsed

def Cache.empty {specialize : Stage.Reflect.Prepare} : Cache specialize := ⟨{}⟩

private def parsePart (specialize : Stage.Reflect.Prepare) (source : SourceUnit) (key : String)
    (available : Std.HashMap String Exports) (target : IntTarget) (before : Limits)
    (entry : Array Token) : Check Parsed := do
  let (locals,libs,body) ← Imports.split (← if key.isEmpty then pure entry else Parse.lexSource source)
  let (bindings,body) ← Values.extract body source.scope
  let mut known := bindings.top.toList.map (·.1.text)
  let mut imported := #[]
  let mut direct := #[]
  for k in locals do
    let resolved := (source.scope.resolve k.text).key
    let some ex := available[resolved]? | throw (k.error s!"IMPORT: 尚未加载 {k.text}")
    if direct.contains resolved then throw (k.error s!"IMPORT: 重复导入 {k.text}")
    direct := direct.push resolved
    imported := imported.push ex
    known := ex.names ++ known
  let (ts,ordinary,after,exposed) ← Stage.Reflect.expand specialize libs body target before
    (imported.flatMap (·.generators)) (imported.toList.flatMap (·.concrete))
  let platforms ← Stdlib.platformsFor (ordinary ++ bindings.libraries) target
  let m ← Parse.tokens ts target none (platforms.flatMap (·.2.handles)) known
  let localLibs := ordinary.toList.map (·.text)
  let part : Part := {key, direct := direct.toList, libs := localLibs, ast := m, bindings,
                      isolated := !source.scope.name.isEmpty}
  return ⟨source,part,publicPart m exposed,imported.toList,ordinary,ts,hasDotCall ts,before,after⟩

private def prepareCore (specialize : Stage.Reflect.Prepare) (src : SourceText) (target : IntTarget)
    (limits : Limits) (old : Option (Cache specialize)) :
    Check ((Module × Array Token × Limits × Bool) × Cache specialize × Nat) := do
  let entry ← Parse.lexSource src.toSourceUnit
  if src.modules.isEmpty && !(entry.zipIdx.any fun (t,i) =>
      t.text == "Module" || (t.text == "import" && entry[i+1]?.any (·.text == "!"))) then
    let (imports,body) ← Stdlib.split entry
    let (ts,libs,left,_) ← Stage.Reflect.expand specialize imports body target limits
    let m ← Stdlib.parseWithImports libs ts target
    return ((m, ts, left, hasDotCall ts),Cache.empty,0)
  let mut fresh : Std.HashMap String Parsed := {}
  let mut reused := 0
  let mut parts : Array Part := #[]
  let mut available : Std.HashMap String Exports := {}
  let mut imports : Array Token := #[]
  let mut tokens := #[]
  let mut left := limits
  let mut methods := false
  for (key,source) in src.modules.push ("",src.toSourceUnit) do
    -- 相同词元在新的公开类型名下能有不同的解析。L2 预算沿导入顺序传递。
    let cached := (old.bind fun c => c.files[key]?).filter fun p =>
      p.source == source && p.before == left &&
        p.part.direct.map (fun n => available[n]?) == p.imported.map some
    let p ← match cached with
      | some p => pure p
      | none => parsePart specialize source key available target left entry
    if cached.isSome then reused := reused + 1
    if old.isSome then fresh := fresh.insert key p
    left := p.after
    methods := methods || p.dotCalls
    available := available.insert key p.exports
    parts := parts.push p.part
    for lib in p.ordinary do
      if !imports.any (·.text == lib.text) then imports := imports.push lib
    tokens := tokens ++ p.expanded
  let (resolved,extra,budget) ← Values.lower parts target left
  for lib in extra do
    if !imports.any (·.text == lib.text) then imports := imports.push lib
  let table ← index resolved
  let user := resolved.foldl merge {target}
  let (m,scopes) ← Stdlib.link imports (← Stdlib.platformsFor imports target) user true
  let mut methodScopes := m.methodScopes
  for part in resolved do
    let opened := accessFor part table scopes
    methodScopes := (part.key,opened.methods resolved scopes) :: methodScopes
    if part.selectedLibs.isEmpty then opened.validate
    else
      -- 限定使用标准库成员不能让同文件的其他作用域获得裸名。
      for t in part.freeNames do opened.check t t.text
      (accessFor {part with libs := part.selectedLibs ++ part.libs} table scopes).validate
  return (({m with methodScopes},tokens,budget,methods),⟨fresh⟩,reused)

def prepare (specialize : Stage.Reflect.Prepare) (src : SourceText) (target : IntTarget)
    (limits : Limits) : Check (Module × Array Token × Limits × Bool) := do
  return (← prepareCore specialize src target limits none).1

-- 常驻 CLI 的目标固定为宿主默认宽度。自定义目标走独立的无缓存入口。
def prepareCached (specialize : Stage.Reflect.Prepare) (src : SourceText) (limits : Limits) (old : Cache specialize) :
    Check ((Module × Array Token × Limits × Bool) × Cache specialize × Nat) :=
  prepareCore specialize src {} limits (some old)

end Accord.LocalModules
