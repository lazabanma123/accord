import Lean.Data.Json

/-! 先在仓库根目录下运行 lake build accord。每次成功都直接执行刚发布的文件。 -/
open System Lean

private abbrev Request := String → IO Json

private def session (args : Array String) (test : Request → IO Unit) : IO Unit := do
  let exe := FilePath.mk ".lake" / "build" / "bin" / (if Platform.isWindows then "accord.exe" else "accord")
  let child ← IO.Process.spawn {
    cmd := exe.toString, args := #["--incremental"] ++ args, stdin := .piped, stdout := .piped }
  let send := fun (cmd : String) => do
    child.stdin.putStrLn cmd
    child.stdin.flush
  let run : IO Unit := do
    test fun cmd => do
      send cmd
      IO.ofExcept (Json.parse (← child.stdout.getLine))
    send "quit"
    unless (← child.wait) == 0 do throw (IO.userError "增量构建进程异常退出")
  try
    let deadline := (← IO.monoMsNow) + 120000
    let task ← IO.asTask run Task.Priority.dedicated
    while !(← IO.hasFinished task) do
      if (← IO.monoMsNow) > deadline then throw (IO.userError s!"构建超时 {args}")
      IO.sleep 10
    IO.ofExcept task.get
  catch e =>
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait
    throw e

private def build (request : Request) (file : FilePath) (value : Nat)
    (hit := false) (nativeHit := false) (useDefault := false) : IO Unit := do
  let reply ← request (if useDefault then "build" else "build " ++ file.toString)
  unless (reply.getObjValAs? Bool "ok").toOption == some true &&
      (reply.getObjValAs? String "output").toOption == some file.toString &&
      (reply.getObjValAs? Bool "hit").toOption == some hit &&
      (reply.getObjValAs? Bool "nativeHit").toOption == some nativeHit do
    throw (IO.userError s!"{file} 预期 hit={hit} nativeHit={nativeHit}，实际 {reply.compress.take 500}")
  let out ← IO.Process.output {cmd := file.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == toString value && out.stderr.isEmpty do
    throw (IO.userError s!"{file} 预期 {value}，实际 {out.exitCode} {out.stdout}{out.stderr}")

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let src := dir / "main.ac"
  let first := dir / "default.exe"
  let next := dir / "second build.exe"
  IO.FS.writeFile src "fn main = () -> i32 { 41 }"
  session #["--build",first.toString,src.toString] fun request => do
    build request first 41 (useDefault := true)
    let bytes ← IO.FS.readBinFile first
    -- 上一次输出已被用户改写。重建不得覆盖它，新路径也不能引用被改过的字节。
    IO.FS.writeFile first "keep"
    let failed ← request "build"
    unless (failed.getObjValAs? Bool "ok").toOption == some false &&
        (failed.getObjValAs? String "error").toOption.any (·.contains "default.exe") &&
        (← IO.FS.readFile first) == "keep" do throw (IO.userError "未保护已有目标")
    build request next 41 (hit := true) (nativeHit := Platform.isWindows)
    if Platform.isWindows && (← IO.FS.readBinFile next) != bytes then
      throw (IO.userError "复用的 EXE 字节不同")
    IO.FS.writeFile src "fn main = () -> i32 { 41 }\n"
    build request (dir / "unchanged C.exe") 41 (nativeHit := Platform.isWindows)
    IO.FS.writeFile src "fn main = () -> i32 { 42 }"
    build request (dir / "changed.exe") 42
    unless (← request "reset") == Json.mkObj [("ok",.bool true)] do throw (IO.userError "reset 失败")
    build request (dir / "reset.exe") 42
  -- 适配器文本和 Accord 源码均未变化，外部头文件仍会改变原生结果。
  let header := dir / "value.h"
  let host := dir / "adapter.c"
  let target := dir / "host.exe"
  IO.FS.writeFile header "#define VALUE 11\n"
  IO.FS.writeFile host ("#include \"" ++ header.toString.replace "\\" "/" ++
    "\"\nint32_t accord_host_read_input(void) { return VALUE; }\n")
  session #["--allow","IO","--host",host.toString,"--build",target.toString,"examples/ffi-generated.ac"] fun request => do
    build request target 11 (useDefault := true)
    IO.FS.writeFile header "#define VALUE 12\n"
    build request (dir / "new host.exe") 12 (hit := true)
  IO.println "Incremental build OK: publication, recovery, native reuse, edits, reset, host includes"
