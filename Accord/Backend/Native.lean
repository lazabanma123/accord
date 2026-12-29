import Std

/-! 用真实工具链编译独立的 C11 翻译单元。CLI 和对照测试共用相同的编译、链接参数。 -/
namespace Accord.Native
open System

inductive Toolchain where
  | clang
  | winClang (root : FilePath)
  | msvc

def clang : IO Toolchain := do
  if !Platform.isWindows then return .clang
  let dir ← IO.Process.run {cmd := "lean", args := #["--print-prefix"]}
  return .winClang ⟨dir.trimAscii.toString⟩

private def runTool (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output {cmd,args,cwd := some dir}
  unless out.exitCode == 0 do
    let hint := if Platform.isWindows then
      "\n请在已安装 Windows SDK 和 C++ 工具的 x64 Developer PowerShell 中执行。" else ""
    throw (IO.userError s!"{cmd} ({out.exitCode}): {out.stdout}{out.stderr}{hint}")

-- 只指定 PE32+ 的栈预留大小。省略时不传链接选项，初始提交量始终由链接器决定。
private def stackFlags (tool : Toolchain) (reserve : Option UInt64) : Except String (Array String) := do
  let some bytes := reserve | return #[]
  unless Platform.isWindows && (tool matches .winClang _) do
    throw "--stack-reserve 仅支持 Windows x64 Clang"
  if bytes == 0 then throw "--stack-reserve 需要正整数个字节"
  return #[s!"/stack:{bytes}"]

#guard (stackFlags (.winClang ⟨"."⟩) none).toOption == some #[]
#guard (stackFlags .clang (some 65536)).toOption.isNone
#guard (stackFlags .msvc (some 65536)).toOption.isNone

-- 只向工具传固定的相对文件名。即便路径含空格或以 - 开头，也不会成为驱动选项。
def compile (tool : Toolchain) (dir : FilePath) (code : String) (audit := false)
    (stackReserve : Option UInt64 := none) : IO FilePath := do
  let stack ← IO.ofExcept (stackFlags tool stackReserve)
  IO.FS.writeFile (dir / "main.c") code
  let flags := #["-std=c11","-pedantic-errors","-Wall","-Wextra","-Werror","-O2"]
  let flags := if audit then flags.push "-DACCORD_AUDIT" else flags
  match tool with
  | .clang =>
    let flags := if code.contains "#define AC_WITH_TASKS 1" then flags.push "-pthread" else flags
    runTool dir "clang" (flags ++ #["main.c","-o","main"])
  | .winClang root =>
    runTool dir (root / "bin" / "clang.exe").toString (flags ++ #[
      "--target=x86_64-pc-windows-msvc","-isystem",(root / "include" / "clang").toString,
      "-c","main.c","-o","main.obj"])
    runTool dir (root / "bin" / "lld.exe").toString (#[
      "-flavor","link","/nologo","/out:main.exe","/defaultlib:libcmt","/defaultlib:oldnames","main.obj"] ++ stack)
  | .msvc =>
    let flags := #["/nologo","/std:c11","/W3","/WX","/O2"]
    let flags := if audit then flags.push "/DACCORD_AUDIT" else flags
    runTool dir "cl.exe" (flags.push "main.c")
  return dir / (if Platform.isWindows then "main.exe" else "main")

def run (code : String) (args : Array String := #[]) (stackReserve : Option UInt64 := none) :
    IO UInt32 := IO.FS.withTempDir fun dir => do
  let exe ← compile (← clang) dir code (stackReserve := stackReserve)
  let child ← IO.Process.spawn {cmd := exe.toString,args}
  child.wait

private def publish (exe dest : FilePath) : IO Unit := do
  try IO.FS.hardLink exe dest
  catch e =>
    throw (IO.userError s!"无法创建 {dest}，请指定与临时目录同卷且尚不存在的文件。\n{e}")

/-- 链接成功后才创建输出。硬链接要求同卷，在目标已存在时原子失败。 -/
def build (code : String) (dest : FilePath) (stackReserve : Option UInt64 := none) :
    IO Unit := IO.FS.withTempDir fun dir => do
  let exe ← compile (← clang) dir code (stackReserve := stackReserve)
  publish exe dest

/-- 只在会话持有相同 C 且工具链环境固定时复用 Windows 可执行文件。
    发布新副本，避免已交给调用方的文件成为缓存输入。 -/
def buildCached (code : String) (dest : FilePath) (stackReserve : Option UInt64)
    (keep : Bool) (cached : Option ByteArray) : IO (Option ByteArray) := do
  unless keep && Platform.isWindows do
    build code dest stackReserve
    return none
  IO.FS.withTempDir fun dir => do
    let bytes ← match cached with
      | some bytes => pure bytes
      | none => do
        let exe ← compile (← clang) dir code (stackReserve := stackReserve)
        IO.FS.readBinFile exe
    let out := dir / "publish.exe"
    IO.FS.writeBinFile out bytes
    publish out dest
    return some bytes

end Accord.Native
