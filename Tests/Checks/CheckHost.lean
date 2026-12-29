import Accord.Backend.Native

/-! 对照解释器跟踪、C 适配器的调用记录和独立程序输出。先在仓库根目录下运行 lake build accord。 -/
open System Accord.Native

private def accord (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

private def expect (label : String) (out : IO.Process.Output) (value : Int) (events : List String) : IO Unit := do
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == toString value &&
      out.stderr.lines.toList.map (·.trimAscii.toString) == events do
    throw (IO.userError s!"{label}: 预期 {value} {events}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def rejects (args : Array String) (status : UInt32) (reason : String) : IO Unit := do
  let out ← accord args
  unless out.exitCode == status && out.stdout.isEmpty && out.stderr.contains reason do
    throw (IO.userError s!"{args}: 预期 {status} {reason}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def audio := #["--allow","Audio"]
private def ioGrant := #["--allow","IO"]
private def memory := "examples/hosts/memory.c"
private def generated := "examples/ffi-generated.ac"

-- 预期计数独立写出，防止两端同时漏掉清理。默认堆根只存在于解释器的跟踪中。
private def compare (tool : Toolchain) (src host : String) (grants : Array String)
    (slots : Nat) (calls : List String) : IO Unit := do
  let trace ← accord (grants ++ #["--trace",src])
  let events := trace.stderr.lines.toList.map (·.trimAscii.toString)
  let ffi := events.filter (·.startsWith "FFI ")
  let created := events.countP (fun e => e.startsWith "C " && e != "C heap")
  let released := events.countP (fun e => e.startsWith "F " && e != "F heap")
  unless trace.exitCode == 0 && trace.stdout.trimAscii == "42" && created == slots && released == slots &&
      ffi == calls.map ("FFI " ++ ·) do
    throw (IO.userError s!"{src}: 解释器跟踪不符 {trace.exitCode} {trace.stdout}{trace.stderr}")
  let emitted ← accord (grants ++ #["--host",host,"--emit-c",src])
  unless emitted.exitCode == 0 && emitted.stdout.contains "int main(void)" do
    throw (IO.userError s!"{src}: 生成失败 {emitted.exitCode} {emitted.stderr}")
  IO.FS.withTempDir fun dir => do
    let exe ← try compile tool dir emitted.stdout (audit := true)
      catch e => throw (IO.userError s!"{src}: {e}")
    let run ← IO.Process.output {cmd := exe.toString}
    expect src run 42 (calls ++ [s!"alloc={slots} free={slots}"])

private def examples (tool : Toolchain) : IO Unit := do
  compare tool generated memory ioGrant 0 ["read_input"]
  compare tool "examples/ffi-device.ac" memory audio 1 ["audio_open","level","set_level","level","close_device"]
  compare tool "examples/ffi-register.ac" memory audio 1 ["register_buffer","unregister"]
  compare tool "examples/slot-handle.ac" memory #[] 1 ["register","read_key","unregister"]
  compare tool "examples/release.ac" memory audio 4 ["handoff"]
  compare tool "examples/ffi-layout.ac" "examples/hosts/frame.c" #[] 0 ["echo"]
  compare tool "examples/ffi-serial.ac" "examples/hosts/serial.c" audio 1 ["twice"]
  -- 失败分支把原槽退给调用者，空句柄不能触发 unregister。
  IO.FS.withTempDir fun dir => do
    let input ← IO.FS.readFile "examples/ffi-register.ac"
    let src := dir / "inactive.ac"
    IO.FS.writeFile src (input.replace "register(buffer, false)" "register(buffer, true)")
    compare tool src.toString memory audio 1 []
    -- 同一 C 函数接收三种不同环境，捕获的资源和普通变量均不能相互串用。
    IO.FS.writeFile src "extern \"C\" fn twice: ((i32 -> i32), i32) -> i32 with Audio mock serial;
      fn step = h: mut Owned(i32) -> x: i32 -> i32 {
        h.write(add(h.read(), 1));
        add(h.read(), x)
      }
      fn count = n: mut i32 -> x: i32 -> i32 { n = add(n, 1); add(n, x) }
      fn inc = n: i32 -> i32 { add(n, 1) }
      fn main = () -> i32 {
        let h = heap.new(0);
        let n = 0;
        let f = step(h);
        let g = count(n);
        let x = twice(f, 11);
        let y = twice(g, 11);
        add(add(x, y), twice(inc, 12))
      }"
    compare tool src.toString "examples/hosts/serial.c" audio 1 ["twice","twice","twice"]
  IO.println "Host calls OK: 7 examples, inactive handle, three callback environments"

-- 以下声明不带模拟体。实测相同实参地址、写回、定宽有符号转换及非法空句柄。
private def nativeValues (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let ac := dir / "values.ac"
  let c := dir / "values.c"
  let test := fun (source host : String) => do
    IO.FS.writeFile ac source
    IO.FS.writeFile c host
    let out ← accord #["--host",c.toString,"--emit-c",ac.toString]
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
    IO.FS.withTempDir fun build => do
      let exe ← compile tool build out.stdout (audit := true)
      IO.Process.output {cmd := exe.toString}
  let cell ← test
    "extern \"C\" fn same: (shared Owned(i32), shared Owned(i32)) -> i32;
     extern \"C\" fn overwrite: (writeback Owned(i32)) -> ();
     fn main = () -> i32 {
       let n = heap.new(-7);
       if same(n, n) == 0 { return 0; }
       overwrite(n);
       n.read()
     }"
    "int32_t accord_host_same(const int32_t *a, const int32_t *b) { return a == b && *a == -7; }
     void accord_host_overwrite(int32_t *p) { *p = 42; }"
  expect "shared/writeback" cell 42 ["alloc=1 free=1"]
  let wide ← test
    "repr(C) struct Wide { lo: i64, hi: u64 }
     impl Copy for Wide {}
     extern \"C\" fn echo: Wide -> Wide;
     fn main = () -> i32 {
       let lo: i64 = -9223372036854775808;
       let hi: u64 = 18446744073709551615;
       let p = echo(Wide(lo, hi));
       if p.lo == lo { if p.hi == hi { return 42; } }
       0
     }"
    "accord_record_Wide accord_host_echo(accord_record_Wide p) {
       if (p.lo != INT64_MIN || p.hi != UINT64_MAX) exit(3);
       return p;
     }"
  expect "wide" wide 42 ["alloc=0 free=0"]
  let failed ← test
    "extern \"C\" struct H { release close_h; }
     extern \"C\" fn new_h: () -> H;
     extern \"C\" fn close_h: (move H) -> ();
     fn main = () -> i32 { let h = new_h(); 42 }"
    "void *accord_host_new_h(void) { return NULL; }
     void accord_host_close_h(void *h) { (void)h; exit(3); }"
  unless failed.exitCode == 1 && failed.stderr.trimAscii == "FFI_NULL" && failed.stdout.isEmpty do
    throw (IO.userError s!"空句柄被接收或被清理 {failed.stderr}{failed.stdout}")
  IO.println "Host values OK: shared identity, writeback, i64/u64 fields, null rejected"

private def hostCLI : IO Unit := IO.FS.withTempDir fun dir => do
  let host := dir / "adapter source.c"
  let src := dir / "unbound.ac"
  let exe := dir / (if Platform.isWindows then "saved app.exe" else "saved app")
  let opts := #["--host",host.toString]
  let build := ioGrant ++ opts ++ #["--build",exe.toString]
  rejects (ioGrant ++ opts ++ #["--check",generated]) 2 "用法"
  rejects (ioGrant ++ opts ++ opts ++ #["--emit-c",generated]) 2 "用法"
  -- 适配文件尚不存在，访问它之前必须先拒绝无授权、移交后读取与编译期外部调用。
  rejects (opts ++ #["--emit-c",generated]) 1 "CAPABILITY:"
  rejects (ioGrant ++ opts ++ #["--emit-c","examples/invalid/ffi-moved.ac"]) 1 "MOVED:"
  rejects (ioGrant ++ opts ++ #["--emit-c","examples/invalid/ffi-l2.ac"]) 1 "L2:"
  rejects (ioGrant ++ #["--emit-c",generated]) 1 "C11:"
  IO.FS.writeFile host "int32_t accord_host_unrelated(void) { return 0; }\n"
  rejects (build.push generated) 2 "accord_host_read_input"
  IO.FS.writeFile host "int32_t accord_host_read_input(int32_t x) { return x; }\n"
  rejects (build.push generated) 2 "accord_host_read_input"
  if ← exe.pathExists then throw (IO.userError "绑定失败后仍生成了程序")

  -- 有意与模拟器的常量和调用次数不同，防止实际执行混入 mock。
  IO.FS.writeFile host "int32_t accord_host_read_input(void) { return 73; }\n"
  expect generated (← accord (ioGrant ++ opts ++ #["--native",generated])) 73 []
  IO.FS.writeFile src "extern \"C\" fn read_input: () -> i32 with IO;\nfn main = () -> i32 { read_input() }\n"
  rejects (ioGrant.push src.toString) 1 "UNBOUND_FFI:"
  let saved ← accord (build.push src.toString)
  unless saved.exitCode == 0 && saved.stdout.isEmpty do
    throw (IO.userError s!"--build: {saved.exitCode} {saved.stdout}{saved.stderr}")
  IO.FS.writeFile host "int32_t accord_host_read_input(void) { return 11; }\n"
  rejects (build.push src.toString) 2 "无法创建"
  expect "已保存的程序" (← IO.Process.output {cmd := exe.toString}) 73 []

  IO.FS.writeFile host "int32_t accord_host_twice(int32_t (*step)(void *, int32_t), void *env, int32_t x) {
      return step(env, x);
    }\n"
  expect "单次回调" (← accord (audio ++ opts ++ #["--native","examples/ffi-serial.ac"])) 40 []
  rejects (opts ++ #["--check",generated]) 2 "用法"
  rejects (opts ++ #["--emit-c","examples/move.ac"]) 1 "没有可达的外部调用"
  rejects (#["--allow","Thread"] ++ opts ++ #["--emit-c","examples/tasks.ac"]) 1 "没有可达的外部调用"
  -- 能力集合为空的外部函数也可能访问非线程安全的宿主状态。
  IO.FS.writeFile src "import std.concurrency.task;
    extern \"C\" fn external: i32 -> i32 mock identity;
    fn helper = x: i32 -> i32 { external(x) }
    fn work = x: i32 -> i32 { helper(x) }
    fn main = () -> i32 { let a = heap.new(42); let t = spawn(work, a); result(t) }"
  rejects (#["--allow","Thread"] ++ opts ++ #["--emit-c",src.toString]) 1 "TASK_FFI:"
  -- 即使显式授权并手写同样的签名，用户 mock 也不属于内置平台库。
  IO.FS.writeFile src "extern \"C\" capability struct Task { release wait_task; }
    extern \"C\" fn wait_task: (move Task) -> () sync with Thread mock release;
    extern \"C\" fn result: (move Task) -> i32 sync with Thread mock result;
    extern \"C\" fn spawn: ((i32 -> i32), a: shared Owned(i32)) -> Task depends a with Thread mock spawn;
    fn work = x: i32 -> i32 { x }
    fn main = () -> i32 { let a = heap.new(42); let t = spawn(work, a); result(t) }"
  rejects (#["--allow","Thread"] ++ opts ++ #["--emit-c",src.toString]) 1 "std.concurrency.task"
  IO.FS.writeFile src "extern \"C\" fn twice: ((i32 -> i32), i32) -> i32 with Audio mock concurrent;
    fn inc = x: i32 -> i32 { add(x, 1) }
    fn main = () -> i32 { twice(inc, 40) }"
  rejects (audio ++ opts ++ #["--emit-c",src.toString]) 1 "暂不支持并发回调"
  let reader := dir / (if Platform.isWindows then "read.exe" else "read")
  let res ← accord (ioGrant ++ #["--host","examples/hosts/input.c","--build",reader.toString,generated])
  unless res.exitCode == 0 do throw (IO.userError res.stderr)
  for (input,value) in [("A",65),("B",66),("*",42),("",-1)] do
    expect "同一程序读取标准输入" (← IO.Process.output {cmd := reader.toString} (some input)) value []
  IO.println "Host CLI OK: authorization, bindings, native execution, output protection, callback"

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    let tool ← clang
    examples tool
    nativeValues tool
    hostCLI
  | ["--msvc"] =>
    unless Platform.isWindows do throw (IO.userError "--msvc requires Windows")
    examples .msvc
    nativeValues .msvc
  | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckHost.lean [--msvc]")
