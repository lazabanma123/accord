import Accord.Package.Manifest

/-! 先从每份清单所在目录解析直接依赖，再由文件加载器按需读取 .ac。
同一实际目录只展开一次。包之间互相引用清单时，即使还没导入具体文件也报错。 -/
namespace Accord.Package
open System

-- 只把缺失当作继续查找的理由。权限错误和断链不能让父目录的规则生效。
def present (p : FilePath) : IO Bool := do
  try
    discard p.symlinkMetadata
    return true
  catch e =>
    if e matches .noFileOrDirectory .. then return false
    throw e

def projectAt (dir : FilePath) : IO Bool := do
  if ← present (dir / "accord.toml") then return true
  present (dir / ".git")

-- src 是前缀和模块查找边界。仅清单可从它的直接上层读取，不能穿过嵌套项目。
private def manifestDir? (src : FilePath) : IO (Option FilePath) := do
  if ← present (src / "accord.toml") then return some src
  if src.fileName == some "src" && !(← present (src / ".git")) then
    if let some dir := src.parent then
      if ← present (dir / "accord.toml") then return some dir
  return none

structure Project where
  src : FilePath
  scope : Scope := {}
  deriving Inhabited

abbrev Graph := Std.HashMap String Project

private structure Frame where
  dir : FilePath
  project : Project
  pending : List Dependency

private def start (dir src : FilePath) (name : String) : IO Frame := do
  let file := dir / "accord.toml"
  let pending ← readManifest file
  for dep in pending do
    if (← present (src / dep.alias)) || (← present (src / (dep.alias ++ ".ac"))) then
      throw (IO.userError s!"IMPORT: PACKAGE: {file}: 依赖 {dep.alias} 与 {src} 下的本地模块或目录重名，请更换别名")
  return ⟨dir,{src, scope := {name}},pending⟩

private def dependencyDir (parent : FilePath) (dep : Dependency) : IO FilePath := do
  let path := parent / dep.path
  try
    let dir := (← IO.FS.realPath path).normalize
    unless ← present (dir / "accord.toml") do throw (IO.userError "缺少 accord.toml")
    return dir
  catch e =>
    throw (IO.userError s!"IMPORT: PACKAGE: {parent / "accord.toml"}: {dep.alias} -> {path}: {e}")

private def sourceDir (dir : FilePath) : IO FilePath := do
  let src := dir / "src"
  unless ← src.isDir do throw (IO.userError s!"IMPORT: PACKAGE: {dir / "accord.toml"} 缺少源码目录 {src}")
  unless (← IO.FS.realPath src).normalize == src && !(← projectAt src) do
    throw (IO.userError s!"IMPORT: PACKAGE: {dir / "accord.toml"} 需要包内独立的源码目录 {src}")
  return src

/-- 每次请求重新读取本地清单。空清单和没有清单的入口保留单项目语义。 -/
def load (src : FilePath) : IO Graph := do
  let some root ← manifestDir? src | return ({} : Graph).insert "" {src}
  let mut graph : Graph := {}
  let mut names : Std.HashMap FilePath String := ({} : Std.HashMap FilePath String).insert root ""
  let mut stack := #[← start root src ""]
  while let some frame := stack.back? do
    stack := stack.pop
    let parent := frame.project
    let dep :: rest := frame.pending | do
      graph := graph.insert parent.scope.name parent
      continue
    let dir ← dependencyDir frame.dir dep
    let known := names[dir]?
    let name := known.getD (parent.scope.name ++ "@" ++ dep.alias)
    if known.isSome && !graph.contains name then
      let chain := stack.toList.map (·.dir.toString) ++ [frame.dir.toString,dir.toString]
      throw (IO.userError s!"IMPORT: PACKAGE: CYCLE: {String.intercalate " -> " chain}")
    let scope := {parent.scope with aliases := (dep.alias,name) :: parent.scope.aliases}
    stack := stack.push {frame with project := {parent with scope}, pending := rest}
    if known.isNone then
      names := names.insert dir name
      stack := stack.push (← start dir (← sourceDir dir) name)
  return graph

end Accord.Package
