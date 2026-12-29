import Accord.Backend.Native

/-! 在仓库根目录构建 accord 后运行 lake env lean --run Tests/Checks/CheckParallel.lean。 -/
open System Accord.Native

private def fixture (name : String) := s!"Tests/fixtures/parallel88-{name}.ac"

private def cli (mode path : String) (allow := true) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  let grants := if allow then #["--allow","Thread"] else #[]
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args := grants ++ #[mode,path] }

private def reject (path code : String) (allow := true) : IO Unit := do
  for mode in ["--check","--emit-c"] do
    let out ← cli mode path allow
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains code do
      throw (IO.userError s!"{path} {mode} 应拒绝 {code}，实际 {out.exitCode} {out.stdout}{out.stderr}")

-- 只修改测试用的 C 副本。单整数工作函数走 adapter，具名任务走带类型的入口。
private def inject (src marker replacement : String) (copies := 1) : IO String := do
  unless (src.splitOn marker).length == copies + 1 do
    throw (IO.userError s!"预期 {copies} 个插入点 {marker}")
  return src.replace marker replacement

private def probe (src : String) (pair : Bool) : IO String := do
  let gate ← IO.FS.readFile "Tests/fixtures/task-gate.h"
  let task := "static inline void ac_task_run(void *context) {"
  let entry := "int main(void) {"
  let worker := if pair then "(ac_value *args) {" else "(struct ac_task *job, ac_cell *out) {"
  let wait := "if (!ac_thread_join(&job->thread)) ac_fail(\"TASK_JOIN\");"
  let src ← inject src task (gate ++ "\n" ++ task)
  let src ← inject src entry (entry ++ "\n    remember_parent();")
  let src ← inject src worker (worker ++ "\n    meet(); fputs(\"worker\\n\", stderr);")
    (if pair then 2 else 1)
  inject src wait (wait ++ "\n    fputs(\"joined\\n\", stderr);")

private def expect (tool : Toolchain) (name : String) (batches : List Nat)
    (automatic slots : Nat) : IO Unit := do
  let path := fixture name
  let trace ← cli "--trace" path
  let events := trace.stderr.lines.toList.map (·.trimAscii.toString)
  let actual := events.filterMap fun line =>
    if line.startsWith "Start task " then some true
    else if line.startsWith "Join task " then some false else none
  let expected := batches.flatMap fun n => List.replicate n true ++ List.replicate n false
  unless trace.exitCode == 0 && trace.stdout.trimAscii == "42" && actual == expected &&
      events.count "FFI wait_task" == automatic do
    throw (IO.userError s!"{path} 任务批次或自动等待不符\n{trace.stdout}{trace.stderr}")
  let c ← cli "--emit-c" path
  unless c.exitCode == 0 do throw (IO.userError s!"{path} {c.stderr}")
  let code ← probe c.stdout (name == "group")
  let run ← IO.FS.withTempDir fun dir => do
    let exe ← compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  let lines := run.stderr.lines.toList.map (·.trimAscii.toString)
  let count := batches.sum
  unless run.exitCode == 0 && run.stdout.trimAscii == "42" &&
      lines.count "worker" == count && lines.count "joined" == count &&
      lines.length == 2 * count + 1 && lines.getLast? == some s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"{path} 原生执行不符 {run.exitCode} {run.stdout}{run.stderr}")

def main : IO Unit := do
  let tool ← clang
  expect tool "group" [2,2] 2 5
  expect tool "fold" [2,1,2,2,1,1] 0 10
  -- 成功、左侧失败、右侧失败、尾段失败。只在左侧失败时自动等待右侧。
  expect tool "map" [2,1,2,2,2,1] 1 16
  reject (fixture "busy") "TASK_BUSY"
  reject (fixture "group") "CAPABILITY" false
  IO.FS.withTempDir fun dir => do
    let src ← IO.FS.readFile (fixture "group")
    let bad ← inject src "source.write(answer);" "let again = gather(moved); source.write(answer);"
    let file := dir / "twice.ac"
    IO.FS.writeFile file bad
    reject file.toString "MOVED"
  IO.println "Parallel OK: batch order, worker overlap, joins, cleanup and rejections"
