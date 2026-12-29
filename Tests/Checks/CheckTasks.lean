import Accord.Backend.Native

/-! 在 --emit-c 的测试副本里观察工作线程与等待次数。先在仓库根目录运行 lake build accord。 -/
open System Accord.Native

private def emit (file : String) (host : Option String := none) : IO String := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  let extra := host.map (fun h => #["--host",h]) |>.getD #[]
  let out ← IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args := #["--allow","Thread"] ++ extra ++ #["--emit-c",file]}
  unless out.exitCode == 0 && out.stdout.contains "int main(void)" do
    throw (IO.userError s!"{file}: {out.exitCode} {out.stderr}")
  return out.stdout

-- 插入点随生成器改变时须更新测试，不能悄悄跳过探针。
private def inject (src marker replacement : String) : IO String := do
  unless (src.splitOn marker).length == 2 do
    throw (IO.userError s!"找不到唯一的插入点 {marker}")
  return src.replace marker replacement

private def run (tool : Toolchain) (src : String) : IO IO.Process.Output :=
  IO.FS.withTempDir fun dir => do
    let exe ← compile tool dir src (audit := true)
    IO.Process.output {cmd := exe.toString}

private def expect (tool : Toolchain) (label src : String) (value slots joins : Nat)
    (workers := 0) : IO Unit := do
  let marker := "if (!ac_thread_join(&job->thread)) ac_fail(\"TASK_JOIN\");"
  let out ← run tool (← inject src marker (marker ++ "\n    fputs(\"joined\\n\", stderr);"))
  let lines := out.stderr.lines.toList.map (·.trimAscii.toString)
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == toString value &&
      lines.count "joined" == joins && lines.count "worker" == workers &&
      lines.length == joins + workers + 1 &&
      lines.getLast? == some s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"{label}: {out.exitCode} {out.stdout}{out.stderr}")

private def expectError (tool : Toolchain) (src why : String) : IO Unit := do
  let out ← run tool src
  unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.trimAscii.toString == why do
    throw (IO.userError s!"预期 {why}，实际 {out.exitCode} {out.stdout}{out.stderr}")

-- 第一个到达者等第二个进入同一函数。即使串行回放得到相同结果，也会在此超时。
private def overlap (src : String) : IO String := do
  let gate ← IO.FS.readFile "Tests/fixtures/task-gate.h"
  -- 受控程序只有工作函数使用适配入口。把探针放进入口，
  -- 即使线程只负责发送预先算好的结果，也无法通过。
  let worker := "(ac_value *args) {"
  let main := "int main(void) {"
  let src ← inject src "static inline void ac_task_run(void *context) {"
    (gate ++ "static inline void ac_task_run(void *context) {")
  let src := src.replace worker (worker ++ "\n    meet();\n    fputs(\"worker\\n\", stderr);")
  inject src main (main ++ "\n    remember_parent();")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => do
      unless Platform.isWindows do throw (IO.userError "--msvc requires Windows")
      pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckTasks.lean [--msvc]")
  let par ← emit "examples/par.ac"
  expect tool "par" (← overlap par) 42 3 2 2
  expect tool "parallel pool" (← overlap (← emit "examples/parallel-pool.ac")) 42 6 2 2
  -- 平台启动失败是致命错误，和 can_start 主动拒绝后正常清理走不同路径。
  let start := "if (!ac_thread_start(&job->thread, ac_task_run, job)) {"
  let force := "volatile int fail_start = 1;\n    if (fail_start || !ac_thread_start(&job->thread, ac_task_run, job)) {"
  expectError tool (← inject par start force) "TASK_START"
  let admission := "examples/task-failure.ac"
  expect tool "admit" (← emit admission (some "examples/hosts/admission.c")) 42 3 2
  IO.FS.withTempDir fun dir => do
    let deny := dir / "deny.c"
    IO.FS.writeFile deny "int32_t accord_host_can_start(void) { return 0; }\n"
    expect tool "deny" (← emit admission (some deny.toString)) 41 2 1
    let file := dir / "worker.ac"
    -- 仅有空的任务槽。存在条件清理指令，不能生成无调用方的启动函数。
    IO.FS.writeFile file "import std.concurrency.task; import std.core.option;
      fn main = () -> i32 { let t: Option(Task) = None; 42 }"
    let empty ← emit file.toString
    if empty.contains "ac_thread_start(" then throw (IO.userError "空任务槽引入了启动代码")
    expect tool "inactive" empty 42 0 0
    IO.FS.writeFile file "import std.concurrency.task;
      fn work = x: i32 -> i32 { x }
      fn main = () -> i32 {
          let a = heap.new(1);
          let t = spawn(work, a);
          join(t);
          a.write(42);
          a.read()
      }"
    expect tool "early join" (← emit file.toString) 42 2 1
    -- 两个工作线程各建一个局部槽，合并计数后包括输入、两个任务和两个局部槽。
    IO.FS.writeFile file "import std.concurrency.task;
      fn worker = x: i32 -> i32 { let local = heap.new(x); add(local.read(), 1) }
      fn main = () -> i32 {
          let data = heap.new(20);
          let a = spawn(worker, data);
          let b = spawn(worker, data);
          let x = result(a);
          let y = result(b);
          add(x, y)
      }"
    expect tool "worker heap" (← overlap (← emit file.toString)) 42 5 2 2
    IO.FS.writeFile file "import std.concurrency.task;
      fn worker = x: i32 -> i32 { div(1, x) }
      fn main = () -> i32 { let data = heap.new(0); let a = spawn(worker, data); result(a) }"
    expectError tool (← emit file.toString) "DIV_ZERO"
  IO.println "Native tasks OK: overlap, join counts, admission, start failure, worker heap and error"
