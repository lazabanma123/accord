import Accord.Backend.Native

/-! 先在仓库根目录下运行 lake build accord。进程的输出可能包含无效 UTF-8，按字节核对。 -/
open System Accord.Native

private def accord := FilePath.mk ".lake" / "build" / "bin" /
  (if Platform.isWindows then "accord.exe" else "accord")
private def copySrc := "Tests/fixtures/process-copy.ac"
private def argsSrc := "Tests/fixtures/process-args.ac"
private def ioGrant := #["--allow","IO"]
private def binary : ByteArray := ⟨#[0,255,10,26,128,13,10,65,0,254]⟩

private def cli (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {cmd := accord.toString, args}

private def emit (src : String) : IO String := do
  let out ← cli (ioGrant ++ #["--emit-c",src])
  unless out.exitCode == 0 && !out.stdout.isEmpty do
    throw (IO.userError s!"{src}: 生成失败 {out.exitCode} {out.stderr}")
  return out.stdout

private def expect (exe : FilePath) (args : Array String) (status : UInt32)
    (stdout stderr input : ByteArray := .empty) : IO Unit := do
  -- 写完短输入立即关闭管道，确保读到真正的 EOF。并行排空两条输出流。
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := exe.toString, args, stdin := .piped, stdout := .piped, stderr := .piped
    }).takeStdin
    if !input.isEmpty then
      stdin.write input
      stdin.flush
    pure child
  let reader ← IO.asTask child.stdout.readBinToEnd Task.Priority.dedicated
  let err ← child.stderr.readBinToEnd
  let code ← child.wait
  let out ← IO.ofExcept reader.get
  unless code == status && out == stdout && err == stderr do
    throw (IO.userError s!"{exe} {args}: 预期 {status} {stdout.data} {stderr.data}，实际 {code} {out.data} {err.data}")

private def streams (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "输入 文件.bin"
  IO.FS.writeBinFile file binary
  let source ← emit copySrc
  let exe ← compile tool dir source
  expect exe #[] 0 (input := binary) (stdout := binary)
  expect exe #[] 0
  expect exe #[file.toString] 0 binary
  expect exe #[(dir / "缺失.bin").toString] 2
  expect exe #["a","b"] 64

  -- 同一份生成代码，只给测试副本附加故障注入。C 表示 fclose 成功，! 表示读错。
  let header ← IO.FS.readFile "Tests/fixtures/process-read-error.h"
  let audited ← compile tool dir (header ++ "\n" ++ source)
  expect audited #[file.toString] 2 (binary.extract 0 5) "!C".toUTF8
  let short := binary.extract 0 4
  IO.FS.writeBinFile file short
  expect audited #[file.toString] 0 short "C".toUTF8

  -- 从 stdin 逐字节构建路径，越过初始容量，检查错误后不能打开被截断的前缀。
  let long := dir / "路径带空格 并超过一次分配的长度 012345678901234567890123456789.bin"
  IO.FS.writeBinFile long ⟨#[255]⟩
  let path ← compile tool dir (← emit "Tests/fixtures/process-path.ac")
  expect path #[] 0 (input := long.toString.toUTF8)
  expect path #[] 2

private def ranges (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "区间 文件.bin"
  let source ← emit "Tests/fixtures/process-range.ac"
  let exe ← compile tool dir source
  expect exe #[] 2
  expect exe #[file.toString] 2
  -- 非法区间不能提前输出前缀。再检查跨块读取和短尾块。
  let larger : ByteArray := ⟨(Array.range 2050).map Nat.toUInt8⟩
  IO.FS.writeBinFile file larger
  expect exe #[file.toString] 0 (larger.extract 1 (larger.size - 1))
  IO.FS.writeBinFile file binary
  expect exe #[file.toString] 0 (binary.extract 1 (binary.size - 1))
  -- 分块读取在第六个字节报错，前五个字节也不应交付。
  let header ← IO.FS.readFile "Tests/fixtures/process-read-error.h"
  let audited ← compile tool dir (header ++ "\n" ++ source)
  expect audited #[file.toString] 2 .empty "!C".toUTF8

private def chunks (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let fixture := "Tests/fixtures/process-read-some.ac"
  let file := dir / "批量读取.bin"
  let args := #[file.toString]
  for mode in ["--check","--emit-c"] do
    let denied ← cli #[mode,fixture]
    unless denied.exitCode == 1 && denied.stdout.isEmpty && denied.stderr.contains "CAPABILITY:" do
      throw (IO.userError s!"{mode}: 分块读取需要 IO，实际 {denied.stderr}")
  let code ← emit fixture
  let exe ← compile tool dir code
  let bytes : ByteArray := ⟨(Array.range 4099).map Nat.toUInt8⟩
  for n in [0,1,1023,1024,1025,2048,bytes.size] do
    let input := bytes.extract 0 n
    IO.FS.writeBinFile file input
    expect exe args 0 input

  -- 正数短读后仍有数据。每次只交付 7 字节，末尾还会得到一个更短的块。
  let read := "size_t n = fread(block.bytes, 1, sizeof block.bytes, file->stream);"
  unless (code.splitOn read).length == 2 do throw (IO.userError "找不到唯一的分块读取入口")
  let short ← compile tool dir (code.replace read "size_t n = fread(block.bytes, 1, 7, file->stream);")
  expect short args 0 bytes

  -- 已放入第一个字节时扩容失败。撤回本块，保留原来的哨兵，清理文件和向量。
  let alloc := "static inline ac_cell *ac_try_cell(void) {"
  unless (code.splitOn alloc).length == 2 do throw (IO.userError "找不到唯一的预留入口")
  let fault := code.replace alloc (alloc ++ "\n    if (ac_allocations == 2) return NULL;")
  let oom ← compile tool dir fault (audit := true)
  expect oom args 67 .empty "alloc=2 free=2\n".toUTF8
  let header ← IO.FS.readFile "Tests/fixtures/process-read-error.h"
  let failed ← compile tool dir (header ++ "\n" ++ code)
  expect failed args 70 .empty "!C".toUTF8

private def arguments (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let exe ← compile tool dir (← emit argsSrc)
  let name := "测试 参数 🍻"
  let option := "--选项"
  expect exe #[name,option] 0 name.toUTF8 option.toUTF8
  expect exe #["",name] 0 .empty name.toUTF8
  expect exe #[name] 64
  -- 显式导入本身决定入口，即使没有调用任何进程函数也应返回退出码。
  let simple ← compile tool dir (← emit "Tests/fixtures/process-exit.ac")
  expect simple #[] 64

private def commands : IO Unit := IO.FS.withTempDir fun dir => do
  let exe := dir / (if Platform.isWindows then "copy bytes.exe" else "copy bytes")
  let build := #["--build",exe.toString,copySrc]
  let denied ← cli build
  unless denied.exitCode == 1 && denied.stdout.isEmpty && denied.stderr.contains "CAPABILITY:" &&
      !(← exe.pathExists) do
    throw (IO.userError s!"未授权的构建应被拒绝 {denied.exitCode} {denied.stderr}")
  let forged ← cli (ioGrant ++ #["--emit-c","Tests/fixtures/process-forged.ac"])
  unless forged.exitCode == 1 && forged.stdout.isEmpty && forged.stderr.contains "C11:" do
    throw (IO.userError s!"同名外部声明不应获得平台实现 {forged.exitCode} {forged.stderr}")
  let saved ← cli (ioGrant ++ build)
  unless saved.exitCode == 0 && saved.stdout.isEmpty do throw (IO.userError saved.stderr)
  expect exe #[] 0 (input := binary) (stdout := binary)
  expect accord (ioGrant ++ #["--native",argsSrc,"--","--allow","值 2"]) 0
    "--allow".toUTF8 "值 2".toUTF8
  expect accord (ioGrant ++ #["--native",copySrc,"--","x","y"]) 64
  let old ← cli #["--native","examples/move.ac"]
  unless old.exitCode == 0 && old.stdout.trimAscii == "42" && old.stderr.isEmpty do
    throw (IO.userError s!"未导入 std.platform.process 时应保持普通入口 {old.exitCode} {old.stdout}{old.stderr}")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => do
      unless Platform.isWindows do throw (IO.userError "--msvc requires Windows")
      pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckProcess.lean [--msvc]")
  streams tool
  ranges tool
  chunks tool
  arguments tool
  if args.isEmpty then commands
  IO.println s!"Process OK ({if args.isEmpty then "Clang + CLI" else "MSVC"}): binary I/O, ranges, argv, exit, cleanup"
