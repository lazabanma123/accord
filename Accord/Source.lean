import Accord.Frontend.Imports

/-! 每个文件独立选择最近的源码前缀。本地模块只在入口确定的源码根内查找。 -/
namespace Accord.SourceText
open System

-- 只把缺失当作继续查找的理由，读不到的文件和断链不能让父目录前缀生效。
private def present (p : FilePath) : IO Bool := do
  try
    discard p.symlinkMetadata
    return true
  catch e =>
    if e matches .noFileOrDirectory .. then return false
    throw e

private def ancestors (dir : FilePath) : Array FilePath := Id.run do
  let mut dirs := #[dir]
  let mut current := dir
  while let some parent := current.parent do
    dirs := dirs.push parent
    current := parent
  return dirs

private def projectAt (dir : FilePath) : IO Bool := do
  if ← present (dir / "accord.toml") then return true
  present (dir / ".git")

-- 默认选择最近的 src 或项目标记。独立文件不向任意父目录继承源码。
private def sourceRoot (dirs : Array FilePath) (root : Option FilePath) : IO FilePath := do
  let explicit ← root.mapM fun requested => do
    let resolved := (← IO.FS.realPath requested).normalize
    unless dirs.contains resolved do
      throw (IO.userError s!"SOURCE_ROOT: 源文件不在 {requested} 之内")
    return resolved
  for d in dirs do
    -- 显式根可以改变 src 约定，但仍在子项目处停止。
    if explicit == some d || (explicit.isNone && d.fileName == some "src") then return d
    if ← projectAt d then return d
  let cwd := (← IO.FS.realPath (← IO.currentDir)).normalize
  return if dirs.contains cwd then cwd else dirs[0]!

private structure Root where
  dir : FilePath
  explicit : Bool

private def Root.checkChild (root : Root) (d : FilePath) : IO Unit := do
  if (!root.explicit && d.fileName == some "src") || (← projectAt d) then
    throw (IO.userError s!"SOURCE_ROOT: 不允许从 {root.dir} 跨入项目 {d}")

-- 检查实际目录而非字符串前缀。解析链接后也不能越出入口的项目。
private def Root.check (root : Root) (dir : FilePath) : IO Unit := do
  let dirs := ancestors dir
  unless dirs.contains root.dir do
    throw (IO.userError s!"SOURCE_ROOT: {dir} 在源码根 {root.dir} 之外")
  for d in dirs do
    if d == root.dir then break
    root.checkChild d

private def readUnit (root : Root) (path : FilePath) (file : String) : IO SourceUnit := do
  let some dir := path.parent | throw (IO.userError s!"需要源码文件 {file}")
  let source : SourceUnit := {file, body := ← IO.FS.readFile path}
  -- 直接检查前缀时不能再把它拼到自己前面。
  if path.extension == some "ach" then return source
  for d in ancestors dir do
    let candidate := d / "default.ach"
    if ← present candidate then
      let header := (← IO.FS.realPath candidate).normalize
      if header != candidate then
        let some target := header.parent | throw (IO.userError s!"SOURCE_ROOT: 无效的前缀 {candidate}")
        root.check target
      return {source with header := some (candidate.toString,← IO.FS.readFile header)}
    if d == root.dir then break
  return source

-- 词法和导入语法错误由纯解析入口原样报告，不当作文件系统异常。
private def dependencies (src : SourceUnit) : List Token := Id.run do
  let .ok (locals,_,body) := Parse.lexSource src >>= Imports.split | return []
  -- 只收集依赖，不改写原词元。绑定的作用域和可见性留给纯编译阶段检查。
  let mut pending := locals
  for i in [:body.size] do
    if body[i]!.text != "let" then continue
    if let .ok (some (false,t,_)) := Imports.binding? body i then
      pending := pending.push t
  return pending.toList

private def atImport {α} (t : Token) (action : IO α) : IO α := do
  try action catch e =>
    let kind := match e with
      | .noFileOrDirectory .. => "MISSING"
      | .userError msg => if msg.startsWith "SOURCE_ROOT" then "ROOT" else "IO"
      | _ => "IO"
    throw (IO.userError s!"IMPORT: {kind}: {t.location}: {t.text}: {e}")

private def resolve (root : Root) (t : Token) : IO FilePath := atImport t do
  -- 模块路径仅接受以点分隔的标识符。逐段解析，不能经子项目的链接绕回入口。
  let parts := t.text.splitOn "."
  let mut dir := root.dir
  for part in parts.dropLast do
    let candidate := dir / part
    dir := (← IO.FS.realPath candidate).normalize
    if dir == candidate then root.checkChild dir else root.check dir
  let candidate := dir / (parts.getLast! ++ ".ac")
  let path := (← IO.FS.realPath candidate).normalize
  if path != candidate then
    let some target := path.parent | throw (IO.userError s!"SOURCE_ROOT: 无效的模块路径 {path}")
    root.check target
  unless (← path.metadata).type == .file do
    throw (IO.userError s!"模块必须是普通文件 {path}")
  return path

private structure Frame where
  name : String
  source : SourceUnit
  pending : List Token

-- 每次重选实际路径和最近的前缀。旧结果只省去内容完全相同的依赖扫描。
structure ImportsCache where
  private mk ::
  private entries : Std.HashMap String (SourceUnit × List Token)

def ImportsCache.empty : ImportsCache := ⟨{}⟩

private def scan (old : Option ImportsCache) (src : SourceUnit) : List Token :=
  match old.bind (fun cache => cache.entries[src.file]?) with
  | some (before,ts) => if before == src then ts else dependencies src
  | none => dependencies src

private def loadCore (file : FilePath) (root : Option FilePath) (old : Option ImportsCache) :
    IO (SourceText × ImportsCache) := do
  let path := (← IO.FS.realPath file).normalize
  let some dir := path.parent | throw (IO.userError s!"需要源码文件 {file}")
  let base : Root := ⟨← sourceRoot (ancestors dir) root, root.isSome⟩
  let entry ← readUnit base path file.toString
  let mut modules := #[]
  let initial := scan old entry
  let mut fresh := ImportsCache.empty.entries
  if old.isSome then fresh := fresh.insert entry.file (entry,initial)
  let mut stack : Array Frame := #[⟨"", entry, initial⟩]
  let mut names : Std.HashMap FilePath String := {}
  let mut done : Std.HashSet String := {}
  -- 按导入顺序深度优先。已登记且未完成的模块恰好在当前路径上。
  while let some top := stack.back? do
    stack := stack.pop
    let t :: rest := top.pending | do
      if !top.name.isEmpty then
        modules := modules.push (top.name,top.source)
        done := done.insert top.name
      continue
    stack := stack.push {top with pending := rest}
    if done.contains t.text then continue
    let next ← resolve base t
    if next == path || names[next]? == some t.text then
      let chain := stack.toList.map fun f => if f.name.isEmpty then entry.file else f.name
      let cycle := String.intercalate " -> " (chain ++ [t.text])
      throw (IO.userError s!"IMPORT: CYCLE: {t.location}: {cycle} ({next})")
    if let some other := names[next]? then
      throw (IO.userError s!"IMPORT: ALIAS: {t.location}: {other} 和 {t.text} 指向同一文件 {next}")
    names := names.insert next t.text
    let src ← atImport t (readUnit base next next.toString)
    let pending := scan old src
    if old.isSome then fresh := fresh.insert src.file (src,pending)
    stack := stack.push ⟨t.text, src, pending⟩
  return ({toSourceUnit := entry, modules}, ⟨fresh⟩)

def load (file : FilePath) (root : Option FilePath := none) : IO SourceText := do
  return (← loadCore file root none).1

def loadCached (file : FilePath) (root : Option FilePath) (old : ImportsCache) :
    IO (SourceText × ImportsCache) :=
  loadCore file root (some old)

end Accord.SourceText
