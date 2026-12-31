import Accord.Frontend.Parser
import Lake.Toml.Load

/-! 只读取本地路径依赖。TOML 的引号、注释、重复键和位置诊断交给 Lean 工具链。 -/
namespace Accord.Package
open System Lake.Toml

structure Dependency where
  alias : String
  path : FilePath

private def decode (doc : Table) : Except String (List Dependency) := do
  let some value := doc.find? `dependencies | return []
  let .table _ deps := value | throw "[dependencies] 必须是一张表"
  let mut result := []
  for (key,spec) in deps.items do
    let .str .anonymous name := key | throw s!"无效的依赖名 {key}"
    unless name != "std" && Parse.isName name && name.toList.all Parse.ident do
      throw s!"依赖名 {name} 必须是 std 以外的 Accord 标识符"
    let .table _ fields := spec | throw (name ++ " 需要本地路径表，例如 { path = \"../lib\" }")
    let some (.string _ path) := fields.find? `path | throw s!"{name} 缺少字符串 path"
    unless fields.size == 1 do throw s!"{name} 目前只支持 path"
    if path.trimAscii.isEmpty || path.contains '\x00' || !(FilePath.mk path).isRelative then
      throw s!"{name} 的 path 必须是相对于清单目录的非空路径"
    result := {alias := name, path := ⟨path⟩} :: result
  -- 菱形依赖的首次到达顺序决定内部身份，不让清单里的书写顺序影响它。
  return result.mergeSort (fun a b => a.alias <= b.alias)

def readManifest (file : FilePath) : IO (List Dependency) := do
  let input ← try IO.FS.readFile file catch e =>
    throw (IO.userError s!"IMPORT: PACKAGE: {file}: {e}")
  let ctx := Lean.Parser.mkInputContext input file.toString
  match ← (loadToml ctx).toBaseIO with
  | .error log =>
    let messages ← log.toList.mapM fun msg => msg.toString
    throw (IO.userError ("IMPORT: PACKAGE: " ++ (String.join messages).trimAscii.toString))
  | .ok doc => IO.ofExcept ((decode doc).mapError fun e => s!"IMPORT: PACKAGE: {file}: {e}")

end Accord.Package
