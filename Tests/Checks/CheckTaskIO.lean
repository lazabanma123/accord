import Accord.Backend.Native

/-! 交给独立的原生任务读同一条路径。先执行未修改的 C，再观察线程和实际流。 -/
open System Accord.Native

private def fixture := "Tests/fixtures/task-read.ac"
private def grants := #["--allow","Thread","--allow","IO"]

private def cli (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString,args}

private def change (src key replacement : String) : IO String := do
  unless (src.splitOn key).length == 2 do throw (IO.userError s!"应有唯一插入点 {key}")
  return src.replace key replacement

private def reject (args : Array String) (why : String) : IO Unit := do
  let out ← cli args
  unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains why do
    throw (IO.userError s!"{args} 应拒绝 {why}，实际 {out.exitCode} {out.stdout.take 100} {out.stderr}")

private def permissions (dir : FilePath) : IO Unit := do
  let file := dir / "case.ac"
  let denied := fun (src why : String) (permissions : Array String) => do
    IO.FS.writeFile file src
    for mode in ["--check","--emit-c"] do reject (permissions ++ #[mode,file.toString]) why
  let worker := "import std.concurrency.task; import std.platform.io;
    fn reader = x: i32 -> i32 { let p = process_path(); x }
    fn main = () -> i32 { let t = task.spawn(reader, 2); task.result(t) }"
  -- 唯一的 IO 依赖在工作侧，不靠父过程的 io.arg 触发授权检查。
  denied worker "CAPABILITY: 未授权 IO" #["--allow","Thread"]
  denied worker "CAPABILITY: 未授权 Thread" #["--allow","IO"]
  -- 解释器不能替代真实读盘，也不能假定打开成功。
  IO.FS.writeFile file worker
  reject (grants ++ #["--trace",file.toString]) "UNBOUND_FFI: process_path"
  for name in ["process_read","process_file_read"] do
    for caps in [""," with IO"] do
      denied ("import std.concurrency.task;
        extern \"C\" fn " ++ name ++ ": i32 -> i32" ++ caps ++ " mock identity;
        fn helper = x: i32 -> i32 { " ++ name ++ "(x) }
        fn reader = x: i32 -> i32 { helper(x) }
        fn main = () -> i32 { let t = task.spawn(reader, 2); task.result(t) }")
        "TASK_CAPABILITY" grants
  denied "import std.concurrency.task; import std.platform.io;
    fn reader = x: ProcessFile -> i32 { process_read(x) }
    fn main = () -> i32 {
        let file = process_open_arg(0);
        let t = task.spawn_owned(reader, file);
        task.result(t)
    }" "TASK_MODE" grants
  denied (← change worker "i32 { let p = process_path(); x }" "ProcessPath { process_path() }")
    "TASK_MODE" grants
  denied "import std.concurrency.task; import std.platform.io;
    fn open_file = path: ref Vec(u8) -> Result(ProcessFile, IoError) { io.open(path, 0, vec.len(path)) }
    fn main = () -> i32 {
        let arg = io.arg(0);
        match arg {
            Err(_) => { return 1; }
            Ok(name) => { let t = task.spawn(open_file, name); let file = task.result(t); return 0; }
        }
    }" "TASK_MODE" grants
  let nested ← change worker "fn main" "fn nested = x: i32 -> i32 {
      let t = task.spawn(reader, x); task.result(t)
    }
    fn main"
  denied (← change nested "task.spawn(reader, 2)" "task.spawn(nested, 2)") "TASK_CAPABILITY" grants
  let src ← IO.FS.readFile fixture
  denied (← change src "let scanned = task.result(u);"
    "let busy = vec.set(name, 0, 1); let scanned = task.result(u);") "TASK_BUSY" grants
  for bad in ["let a = io.arg(0);", "let b = io.create(name, 0, vec.len(name));",
              "let a = io.open_append(name, 0, vec.len(name));",
              "let c = io.remove(name);", "let d = process_write(1, 65);", "let e = io.sync(file);",
              "let w = io.write_file(file, name, 0, vec.len(name));"] do
    denied (← change src "    io.read_all(file)\n" ("    " ++ bad ++ "\n    io.read_all(file)\n"))
      "TASK_CAPABILITY" grants

-- 每条线程独立记录当前流和 fread 调用次数。两个打开成功的任务须在首次读取前会合。
private def observed (src : String) : IO String := do
  let gate ← IO.FS.readFile "Tests/fixtures/task-gate.h"
  let openFile := "file->writing = mode != AC_OPEN_READ;"
  let read := "size_t n = fread(block.bytes, 1, sizeof block.bytes, file->stream);"
  let close := "int failed = fclose(file->stream) != 0;"
  let main := "int main(int argc, char **argv) {"
  let task := "static inline void ac_task_run(void *context) {"
  let state := r#"
static AC_LOCAL FILE *owner;
static AC_LOCAL size_t calls;
static char fault;
"#
  let src ← change src task (gate ++ state ++ task)
  let src ← change src main (main ++ "\n    remember_parent(); if (argc > 2) fault = argv[2][0];")
  let src ← change src openFile (openFile ++ r#"
    if (file->writing || owner) ac_fail("TASK_OPEN");
    owner = file->stream;
    meet();
"#)
  let src ← change src read (r#"
    if (!owner || owner != file->stream) ac_fail("TASK_READ");
    ++calls;
    "# ++ read ++ r#"
    if (fault == 'R' && calls == 2) return block;
"#)
  change src close (r#"
    if (!owner || owner != file->stream) ac_fail("TASK_CLOSE");
    owner = NULL;
    "# ++ close ++ r#"
    if (!failed) fprintf(stderr, "closed %zu\n", calls);
    if (fault == 'C') failed = 1;
"#)

private def run (exe file : FilePath) (code : Nat)
    (calls : Option Nat := none) (fault := "") : IO Unit := do
  let args := if fault.isEmpty then #[file.toString] else #[file.toString,fault]
  let out ← IO.Process.output {cmd := exe.toString, args}
  let err := IO.userError s!"{file} {fault} 预期退出 {code} 每线程读取 {calls}，实际 {out.exitCode} {out.stdout}{out.stderr}"
  unless out.exitCode.toNat == code && out.stdout.isEmpty do throw err
  let some n := calls | do
    unless out.stderr.isEmpty do throw err
    return
  let lines := out.stderr.lines.toList.map (·.trimAscii.toString)
  let events := if n == 0 then [] else List.replicate 2 s!"closed {n}"
  let some audit := lines.getLast? | throw err
  let some counts := audit.dropPrefix? "alloc=" | throw err
  let [created,freed] := counts.toString.splitOn " free=" | throw err
  unless lines.dropLast == events && created == freed && (created.toNat?.getD 0) > 0 do throw err

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckTaskIO.lean [--msvc]")
  IO.FS.withTempDir fun dir => do
    permissions dir
    let emitted ← cli (grants ++ #["--emit-c",fixture])
    unless emitted.exitCode == 0 do throw (IO.userError emitted.stderr)
    let path := dir / "中文 输入.bin"
    let empty := dir / "空.bin"
    let missing := dir / "缺少.bin"
    let bytes : ByteArray := ⟨(Array.range 4099).map Nat.toUInt8⟩
    let sum := bytes.foldl (fun n b => (31*n + b.toNat) % 127) 0
    IO.FS.writeBinFile path bytes
    IO.FS.writeBinFile empty ByteArray.empty
    let plain ← compile tool dir emitted.stdout
    run plain path sum
    run plain empty 0
    run plain missing 128
    let audit ← compile tool dir (← observed emitted.stdout) (audit := true)
    let reads := (bytes.size + 1023) / 1024 + 1  -- 末尾另读一次得到 EOF
    run audit path sum (some reads)
    run audit empty 0 (some 1)
    run audit missing 128 (some 0)
    run audit path 129 (some 2) "R"
    run audit path 130 (some reads) "C"
    unless (← IO.FS.readBinFile path) == bytes && !(← missing.pathExists) do
      throw (IO.userError "任务不应修改或创建输入")
  IO.println "Task IO OK: independent streams, checksum, overlap, close, failures and permissions"
