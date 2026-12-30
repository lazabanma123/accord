import Accord.Frontend.StdSources
import Accord.Frontend.Interfaces
import Accord.Frontend.Syntax
import Accord.Frontend.Imports
import Accord.IR.ByteView

/-! 仅解析文件头的标准库导入。库源码随解释器构建，不按用户输入查找文件。 -/
namespace Accord.Stdlib
open Parse

def split (ts : Array Token) : Except String (Array Token × Array Token) := do
  let (locals,libs,body) ← Imports.split ts
  if let some k := locals[0]? then throw (k.error s!"IMPORT: 本地模块 {k.text} 需要文件入口")
  return (libs,body)

-- 语法库只给显式导入它的模块提供模板。用户和各个库分别展开。
def withTemplates (imports body : Array Token) : Except String (Array Token × Array Token) := do
  let mut prefixTokens := #[]
  let mut libs := #[]
  for t in imports do
    if let some src := templates? t.text then
      let ts ← (lex src).mapError fun e => s!"std.{t.text}:{e}"
      prefixTokens := prefixTokens ++ ts.pop
    else libs := libs.push t
  return (libs,prefixTokens ++ body)

private def topNames (m : Module) : Array Token :=
  m.funcs.map (·.name) ++ m.records.map (·.name) ++ m.handles.map (·.name) ++
  m.enums.map (·.name) ++
  m.interfaces.flatMap (fun d => #[d.name] ++ d.methods.map fun (k,_) =>
    {k with text := d.name.text ++ "." ++ k.text})

private def variants (m : Module) := m.enums.flatMap (fun d => d.variants.map Prod.fst)

private def checkNames (m part : Module) (name : String) (primitives : List String := []) :
    Except String Unit := do
  for imp in m.implementations do
    Interfaces.requireResourceOwner imp fun n => part.records.any (·.name.text == n)
  let reserved := (topNames part).toList.map (·.text) ++ primitives
  for n in topNames m do
    if reserved.contains n.text || (variants part).any (·.text == n.text) then
      throw (n.error s!"IMPORT: {n.text} 与 std.{name} 的声明或原语重名")
  for n in variants m do
    if reserved.contains n.text then
      throw (n.error s!"IMPORT: {n.text} 与 std.{name} 的声明或原语重名")

-- 多文件检查需要知道哪些标准库名字属于哪条导入链。复用解析结果，不重复加载库。
structure Scope where
  name : String
  deps : List String
  symbols : List String
  -- 只供点调用与接口查找使用。普通函数的形参不会产生方法。
  methods : List String
  interfaces : List String

-- 本地文件和库源码共用同一条导入闭包规则，特化时保留定义位置的作用域。
def dependencyClosure (scopes : Array Scope) (roots : List String) : List String := Id.run do
  let mut pending := roots
  let mut seen := []
  while let lib :: rest := pending do
    pending := rest
    if seen.contains lib then continue
    seen := lib :: seen
    if let some s := scopes.find? (·.name == lib) then pending := s.deps ++ pending
  return seen

def methodNames (scopes : Array Scope) (libs : List String) (selected : List String := []) : List String :=
  scopes.toList.flatMap fun s =>
    if libs.contains s.name then s.methods ++ s.interfaces
    else if selected.contains s.name then s.methods
    else []

private def scopeOf (name : String) (part : Module) (deps primitives : List String := [])
    (track := true) : Scope :=
  let tags := part.enums.toList.flatMap fun d =>
    d.variants.toList.map fun (tag,_) => d.name.text ++ "." ++ tag.text
  -- 带类型的任务调用由特化阶段识别，没有对应的外部函数声明。
  let extra := if name == "concurrency.task" then ["task.spawn","task.spawn_owned","task.result"] else []
  let interfaces := part.interfaces.toList.map (·.name.text)
  let methods := part.funcs.toList.filterMap fun f =>
    if f.method.isSome && f.exported then some f.name.text else none
  {name, deps, methods, interfaces, symbols := if track then
      ((topNames part ++ variants part).toList.map (·.text)) ++ tags ++ primitives ++ extra
    else []}

-- 库与用户代码分开解析，避免用户语法模板改写库体。合并后共同特化、检查和执行。
private def attachParts (imports : Array Token) (user : Module) (track : Bool) :
    Except String (Module × Array Scope) := do
  let mut scopes := #[]
  let mut m := user
  let mut pending := imports.toList
  let mut seen := []
  while !pending.isEmpty do
    let t :: rest := pending | break
    pending := rest
    if seen.contains t.text then continue
    seen := t.text :: seen
    let some lib := library? t.text | throw (t.error s!"IMPORT: 未知标准库 std.{t.text}")
    let origin := fun (e : String) => s!"std.{t.text}:{e}"
    let (deps,body) ← (lex lib.source >>= split).mapError origin
    let (deps,body) ← (withTemplates deps body).mapError origin
    let body ← (Stage.Syntax.expand body {}).mapError origin
    pending := pending ++ deps.toList.map (fun dep => {t with text := dep.text})
    let handles := match t.text with
      | "platform.io" => m.handles.filter (fun h => ["ProcessFile","ProcessPath"].contains h.name.text)
      | "platform.dir" => m.handles.filter (fun h => h.name.text == "DirCursor")
      | _ => #[]
    let part ← (tokens body m.target (some t.text) handles).mapError origin
    unless part.handles.isEmpty && part.layouts.isEmpty && part.funcs.all (·.ffi.isNone) do
      throw (t.error s!"IMPORT: std.{t.text} 不能引入外部声明")
    checkNames m part t.text lib.primitives
    let names := deps.toList.map (·.text)
    let names := match t.text with
      | "platform.io" => "platform.process" :: names
      | "platform.dir" => "platform.dir_host" :: names
      | _ => names
    scopes := scopes.push (scopeOf t.text part names lib.primitives track)
    m := {m with
      privateFields := lib.privateFields.map (·,t.text) ++ m.privateFields
      privateClone := if lib.privateClone then t.text :: m.privateClone else m.privateClone
      funcs := m.funcs ++ part.funcs.map fun f =>
        {f with exported := false, library := some t.text, libraryPrivate := !f.exported}
      interfaces := m.interfaces ++ part.interfaces
      implementations := m.implementations ++ part.implementations.map fun imp =>
        {imp with methods := imp.methods.map fun f => {f with library := some t.text}}
      enums := m.enums ++ part.enums
      records := m.records ++ part.records}
  let mut methodScopes := m.methodScopes
  for s in scopes do
    let visible := methodNames scopes (dependencyClosure scopes [s.name])
    let own := m.funcs.toList.filterMap fun f =>
      if f.library == some s.name && f.libraryPrivate && f.method.isSome then some f.name.text else none
    methodScopes := ("std." ++ s.name,own ++ visible) :: methodScopes
  return ({m with libraries := seen,methodScopes},if track then scopes else #[])

def attach (imports : Array Token) (user : Module) : Except String Module := do
  return (← attachParts imports user false).1

-- 只有内置平台声明可引入 FFI。先解析句柄，让用户签名和反射快照都认识它们。
-- 导入只引入契约，不授予能力。平台源码也不经过用户宏。
def platformsFor (imports : Array Token) (target : IntTarget) : Except String (Array (String × Module)) := do
  let mut platforms := #[]
  let needsDir := imports.any (fun t => ["platform.dir","platform.fs"].contains t.text)
  for (key,src) in platformSources do
    let implicitProcess := key == "platform.process" && (needsDir || imports.any (·.text == "platform.io"))
    unless implicitProcess || imports.any (·.text == key) do continue
    if key == "platform.bytes" then
      let handles := #[ByteView.handle]
      let part ← tokens (← lex src) target (imported := handles)
      platforms := platforms.push (key, {part with handles})
    else
      platforms := platforms.push (key, ← program src target)
    if key == "platform.process" && needsDir then
      platforms := platforms.push ("platform.dir_host", ← program (include_str "../../stdlib/platform/dir_host.ac") target)
  return platforms

def link (imports : Array Token) (platforms : Array (String × Module)) (user : Module)
    (track := false) : Except String (Module × Array Scope) := do
  let mut m := user
  for (lib,part) in platforms do
    checkNames m part lib
    m := {m with
      handles := m.handles ++ part.handles
      records := m.records ++ part.records
      layouts := m.layouts ++ part.layouts
      implementations := m.implementations ++ part.implementations
      funcs := m.funcs ++ part.funcs.map fun f => {f with exported := false, library := some lib}}
  -- 平台依赖中也有内部文件，不能用同批导入绕过公开入口检查。
  let names := platforms.toList.map Prod.fst
  for t in imports do
    if names.contains t.text && !isModule t.text then
      throw (t.error s!"IMPORT: 未知标准库 std.{t.text}")
  let (linked,scopes) ← attachParts (imports.filter fun t => !names.contains t.text) m track
  let scopes := if track then scopes ++ platforms.map (fun (n,p) => scopeOf n p) else scopes
  return ({linked with libraries := names ++ linked.libraries},scopes)

def parseWithImports (imports ts : Array Token) (target : IntTarget) : Except String Module := do
  let platforms ← platformsFor imports target
  let m ← tokens ts target (imported := platforms.flatMap (·.2.handles))
  return (← link imports platforms m).1

end Accord.Stdlib
