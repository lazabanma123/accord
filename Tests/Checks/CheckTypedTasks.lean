import Accord.Backend.Native

/-! 具名工作函数的任务走实际 CLI。测试副本只在 join 后读取结果布局，在递归释放时记录子槽。 -/
open System Accord.Native

private def fixture (name : String) : FilePath :=
  FilePath.mk "Tests" / "fixtures" / s!"typed-task-{name}.ac"

private def cli (mode : String) (path : FilePath) (allow := true) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  let grants := if allow then #["--allow","Thread"] else #[]
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args := grants ++ #[mode,path.toString]}

private def change (src key replacement : String) : IO String := do
  unless (src.splitOn key).length == 2 do
    throw (IO.userError s!"应有且只有一个插入点 {key}")
  return src.replace key replacement

private def probe := r#"
    if (!job->typed) ac_fail("EXPECTED_TYPED_JOB");
    size_t resources = 0;
    for (size_t i = 0; i < cell->length; ++i)
        if (cell->items[i].r) ++resources;
    fprintf(stderr, "joined %zu\n", resources);
"#

private def expect (tool : Toolchain) (name : String) (slots : Nat)
    (payloads : List Nat) (children : Nat) : IO Unit := do
  let file := fixture name
  let interp ← cli "--trace" file
  unless interp.exitCode == 0 && interp.stdout.trimAscii.toString == "42" do
    throw (IO.userError s!"{file} 解释器 {interp.exitCode} {interp.stdout}{interp.stderr}")
  let emitted ← cli "--emit-c" file
  unless emitted.exitCode == 0 && emitted.stdout.contains "int main(void)" do
    throw (IO.userError s!"{file} 生成 C 失败 {emitted.exitCode} {emitted.stderr}")
  let join := "if (!ac_thread_join(&job->thread)) ac_fail(\"TASK_JOIN\");"
  let code ← change emitted.stdout join (join ++ probe)
  let child := "if (item.r) {"
  let code ← change code child (child ++ "\n                fputs(\"child\\n\", stderr);")
  IO.FS.withTempDir fun dir => do
    let exe ← compile tool dir code (audit := true)
    let out ← IO.Process.output {cmd := exe.toString}
    let events := out.stderr.lines.toList.map (·.trimAscii.toString)
    let expected := (payloads.map (fun n => s!"joined {n}")) ++ List.replicate children "child"
    unless out.exitCode == 0 && out.stdout.trimAscii.toString == "42" &&
        events.dropLast.mergeSort == expected.mergeSort &&
        events.getLast? == some s!"alloc={slots} free={slots}" do
      throw (IO.userError s!"{file} 预期值 42 事件 {expected} 槽 {slots}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def rejected (path : FilePath) (why : String) (allow := true) : IO Unit := do
  for mode in ["--check","--emit-c"] do
    let out ← cli mode path allow
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains (why ++ ":") do
      throw (IO.userError s!"{mode} 应拒绝 {why}，实际 {out.exitCode} {out.stdout.take 160} {out.stderr}")

private def rejectCases : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "negative.ac"
  let shared ← IO.FS.readFile (fixture "shared")
  let mixed ← IO.FS.readFile (fixture "mixed")
  let reject := fun src key replacement why => do
    IO.FS.writeFile file (← change src key replacement)
    rejected file why
  rejected (fixture "shared") "CAPABILITY" false
  let arena ← IO.FS.readFile (fixture "arena")
  reject arena "let n = task.result(job);\n    pool = another;"
    "pool = another;\n    let n = task.result(job);" "ARENA_ESCAPE"
  -- 已经等待 y，还需等待改名后的 x，两个借读输入必须分别受保护。
  let take := "let one = task.result(moved);"
  for input in ["left","right"] do
    reject shared take (s!"let conflict = vec.set({input}, 0, 1); " ++ take) "TASK_BUSY"
  reject shared take (take ++ " let again = task.result(moved);") "MOVED"
  reject shared "weighted = (a: ref" "weighted = (a: mut" "TASK_MODE"
  reject mixed "task.spawn_owned(pair, left," "task.spawn(pair, left," "TASK_MODE"
  let get := "let res = task.result(job);"
  reject mixed get ("let conflict = vec.set(bias, 0, 0); " ++ get) "TASK_BUSY"
  for input in ["left","right"] do
    reject mixed get (get ++ s!" let after = first({input});") "MOVED"
  let external := "extern \"C\" fn paint: i32 -> i32 with MainThread mock identity;\n"
  let ffi ← change shared "fn weighted =" (external ++ "fn weighted =")
  reject ffi "let x = read_at(a, i);" "let x = paint(read_at(a, i));" "TASK_CAPABILITY"

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckTypedTasks.lean [--msvc]")
  -- 两次 join，返回标量，两个输入缓冲区由父作用域释放。
  expect tool "shared" 4 [0,0] 0
  -- 五个 Vec、两个任务、两份工作侧局部资源，只有无人领取的 Pair 递归释放两个槽。
  expect tool "mixed" 9 [2,2] 2
  -- 两个 Ok、两个 Err，各领取一份。未领取的 Err 没有活跃子槽。
  expect tool "result" 7 [1,0,1,0] 1
  -- 同一签名分别借读 None 和 Some。None 的 Owned 端口不对应任何实际槽。
  expect tool "option" 3 [0,0] 0
  expect tool "arena" 4 [0] 0
  -- 两个工作线程和父线程各自修改按值传递的数组，互不改写另外两份快照。
  expect tool "array" 2 [0,0] 0
  rejectCases
  IO.println "Typed tasks OK: shared, move, result, join, recursive drop, rejection paths"
