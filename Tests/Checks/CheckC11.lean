import Accord.Backend.Native

/-! 从真实 CLI 获取 C 源码并用独立 C 编译器验证。在仓库根目录先运行 lake build accord，再运行 lake env lean --run Tests/Checks/CheckC11.lean。 -/
open System Accord.Native

private def accord (args : Array String) : IO IO.Process.Output := do
  let file := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / file).toString
    args := #["--l2-steps","1000000"] ++ args}

private def runAudited (tool : Toolchain) (file code : String) : IO IO.Process.Output := do
  try
    IO.FS.withTempDir fun dir => do
      let exe ← compile tool dir code (audit := true)
      IO.Process.output {cmd := exe.toString}
  catch err =>
    throw (IO.userError s!"{file}: {err}")

private def compare (tool : Toolchain) (file : String) (expected : Except String (Int × Nat)) : IO Unit := do
  let grants := if ["examples/task-owned.ac","examples/tasks.ac"].contains file then
      #["--allow","Thread"] else #[]
  let reference ← accord (grants ++ #["--trace",file])
  let emitted ← accord (grants ++ #["--emit-c",file])
  unless emitted.exitCode == 0 && emitted.stdout.contains "int main(void)" do
    throw (IO.userError s!"{file}: {emitted.stderr}")
  let native ← runAudited tool file emitted.stdout
  -- 默认堆根只在解释器中建表，C11 不为它分配物理对象。
  let events := reference.stderr.lines.toList.map (·.trimAscii.toString)
  let created := events.countP (fun e => e.startsWith "C " && e != "C heap")
  let freed := events.countP (fun e => e.startsWith "F " && e != "F heap")
  let ok := match expected with
    | .ok (value,count) =>
      reference.exitCode == 0 && reference.stdout.trimAscii.toString == toString value &&
      created == count && freed == count && native.exitCode == 0 &&
      native.stdout.trimAscii == reference.stdout.trimAscii &&
      native.stderr.trimAscii.toString == s!"alloc={count} free={count}"
    | .error why =>
      reference.exitCode == 1 && reference.stderr.contains why &&
      native.exitCode == 1 && native.stderr.trimAscii.toString == why && native.stdout.isEmpty
  unless ok do
    throw (IO.userError s!"{file}: reference {reference.exitCode} {reference.stdout}alloc={created} free={freed}, C {native.exitCode} {native.stdout}{native.stderr}\n{reference.stderr}")

-- 各例只在首次释放之前注入失败，此时累计成功次数等于活槽数。
-- 只在测试副本中让下一次预留返回 NULL，不改变分支、清理或正常产物。
private def failedRequests (tool : Toolchain) (file : String) (errors : List String) : IO Unit := do
  let out ← accord #["--emit-c",file]
  let start := "static inline ac_cell *ac_try_cell(void) {"
  unless out.exitCode == 0 && (out.stdout.splitOn start).length == 2 do
    throw (IO.userError s!"{file}: 未找到唯一的资源预留入口")
  for expected in errors, count in [:errors.length] do
    let code := out.stdout.replace start (start ++ s!"\n    if (ac_allocations == {count}) return NULL;")
    let native ← runAudited tool file code
    let reference ← accord #["--heap-limit",toString count,file]
    unless reference.exitCode == 0 && reference.stdout.trimAscii.toString == expected &&
        native.exitCode == 0 && native.stdout.trimAscii.toString == expected &&
        native.stderr.trimAscii.toString == s!"alloc={count} free={count}" do
      throw (IO.userError s!"{file} limit={count}: {reference.stdout} / {native.stdout}{native.stderr}")
  IO.println s!"Allocation failures OK: {file}, {errors.length} paths"

-- 资源槽计数无法发现随即释放的临时记录。这个程序没有函数值，
-- 每次命中和越界都应在不分配空记录的情况下交付 Option。
private def vectorReads (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "reads.ac"
  IO.FS.writeFile file "import std.collections.vec;
    fn main = () -> i32 {
      match Vec.try_new(i32, 1) {
        Err(_) => { return -1; }
        Ok(v) => {
          let put = vec.try_push(v, 7);
          match put { Err(_) => { return -2; } Ok(_) => {} }
          let sum = 0;
          let i = 0;
          while i < 6 {
            let hit = vec.get(v, 0);
            match hit { Some(n) => { sum = sum + n; } None => { return -3; } }
            let miss = vec.get(v, 1);
            match miss { None => {} Some(_) => { return -4; } }
            i = i + 1;
          }
          return sum;
        }
      }
    }"
  let out ← accord #["--emit-c",file.toString]
  let start := "static inline ac_value ac_record_new(size_t n) {"
  unless out.exitCode == 0 && (out.stdout.splitOn start).length == 2 do
    throw (IO.userError s!"vec.get: 未找到唯一的记录分配入口 {out.stderr}")
  let code := out.stdout.replace start (start ++ "\n    if (n == 0) ac_fail(\"EMPTY_RECORD\");")
  let native ← runAudited tool file.toString code
  unless native.exitCode == 0 && native.stdout.trimAscii == "42" &&
      native.stderr.trimAscii == "alloc=1 free=1" do
    throw (IO.userError s!"vec.get: {native.exitCode} {native.stdout}{native.stderr}")
  IO.println "Vec reads OK: Some and None without empty record allocation"

private def rejects (name why : String) (options : Array String := #[])
    (detail : Option String := none) : IO Unit := do
  let out ← accord (options ++ #["--emit-c",s!"examples/{name}.ac"])
  unless out.exitCode == 1 && out.stderr.contains why && detail.all (out.stderr.contains ·) && out.stdout.isEmpty do
    throw (IO.userError s!"{name}: expected {why}, got {out.exitCode} {out.stderr}")

-- 没有显式宿主绑定时，拒绝也必须发生在预期层。带绑定的对照见 CheckHost。
private def deferred : List (String × Int × String) :=
  let group := fun (why names : String) => (names.splitOn " ").map fun n => (n, (42 : Int), why)
  group "需要 --host" "ffi-device ffi-generated ffi-layout ffi-register ffi-serial release slot-handle task-failure"

private def invalid : List (String × String) :=
  let groups := [
    ("AMBIGUOUS","ambiguous-type"), ("MOVED","allocator-moved ffi-moved moved owned-moved reflect-moved " ++
      "shadow-moved specialize-moved twice-taken vec-moved"),
    ("ARENA_ESCAPE","arena-escape vec-arena-escape"), ("ALIAS","call-alias stdlib-alias"),
    ("BALANCE","call-balance missing-return-field"), ("CAPTURE_REF","capture-ref"), ("LIR","clamp contract"),
    ("COPY","copy-heap derive-owned"), ("UNBOUND","copy-owner"), ("INTERFACE","copy-required"),
    ("CALLBACK","ffi-concurrent"), ("L2","ffi-l2"),
    ("ARITY","group"), ("SCOPE","jump-owner"), ("TYPE","mixed-int"), ("PARTIAL","partial-field"),
    ("RELEASE","release-manual"), ("TASK_BUSY","slot-busy task-busy task-escape"),
    ("TASK_CAPABILITY","task-worker"), ("LIMIT","unbounded-instances"), ("LOAN_BUSY","loan-busy")]
  [("primitives/release-pool","INTERFACE"), ("primitives/shared-write","ACCESS")] ++
    groups.flatMap fun (why,names) => (names.splitOn " ").map fun n => ("invalid/" ++ n,why)

private def audit (native : List String) : IO Unit := do
  let names := native ++ ["invalid/add-overflow","invalid/div-zero"] ++
    deferred.map Prod.fst ++ invalid.map Prod.fst
  unless names.eraseDups == names do throw (IO.userError "重复的样例")
  for dir in ["","primitives/","invalid/","modules/src/"] do
    for file in ← FilePath.readDir ("examples/" ++ dir) do
      if file.fileName.endsWith ".ac" && !names.contains (dir ++ (file.fileName.dropEnd 3).toString) then
        throw (IO.userError s!"请为 {dir}{file.fileName} 指定预期结果")
  let grants := #["--allow","Audio","--allow","IO","--allow","Thread"]
  for (name,value,why) in deferred do
    let run ← accord (grants.push s!"examples/{name}.ac")
    unless run.exitCode == 0 && run.stdout.trimAscii.toString == toString value do
      throw (IO.userError s!"{name}: expected {value}, got {run.stdout}{run.stderr}")
    rejects name "C11:" grants (detail := some why)
  for (name,why) in invalid do
    let file := s!"examples/{name}.ac"
    let check ← accord (grants ++ #["--check",file])
    let emitted ← accord (grants ++ #["--emit-c",file])
    unless check.exitCode == 1 && check.stdout.isEmpty && check.stderr.contains (why ++ ":") &&
        emitted.exitCode == 1 && emitted.stdout.isEmpty && emitted.stderr == check.stderr do
      throw (IO.userError s!"{name}: expected {why}, check={check.stderr}, emit={emitted.stderr}")
  let hosts := deferred.countP (·.2.2 == "需要 --host")
  IO.println s!"Inventory OK: {names.length} files, {native.length} native values, 2 runtime errors, {hosts} need --host, {deferred.length - hosts} interpreter only, {invalid.length} static errors"

-- 单独覆盖用户入口。构建不应运行 main，静态失败或输出已存在时不应写坏文件。
private def nativeCLI : IO Unit := IO.FS.withTempDir fun dir => do
  let ext := if Platform.isWindows then ".exe" else ""
  let path := dir / ("saved program" ++ ext)
  let build := fun file => accord #["--build",path.toString,file]
  let rejected ← build "examples/invalid/moved.ac"
  unless rejected.exitCode == 1 && rejected.stderr.contains "MOVED:" && !(← path.pathExists) do
    throw (IO.userError "静态拒绝仍生成了程序，或没有报告 MOVED")
  let saved ← build "examples/derive.ac"
  unless saved.exitCode == 0 && saved.stdout.isEmpty do throw (IO.userError s!"--build: {saved.exitCode} {saved.stdout}{saved.stderr}")
  let conflict ← build "examples/invalid/div-zero.ac"
  unless conflict.exitCode == 2 && conflict.stderr.contains "无法创建" do
    throw (IO.userError "--build 应保护已经存在的产物")
  let run ← IO.Process.output {cmd := path.toString}
  let direct ← accord #["--native","examples/derive.ac"]
  for out in [run,direct] do
    unless out.exitCode == 0 && out.stdout.trimAscii == "42" && out.stderr.isEmpty do
      throw (IO.userError s!"原生程序返回异常 {out.exitCode} {out.stdout}{out.stderr}")
  let e ← accord #["--native","examples/invalid/div-zero.ac"]
  unless e.exitCode == 1 && e.stdout.isEmpty && e.stderr.trimAscii == "DIV_ZERO" do
    throw (IO.userError "原生除零错误未传回命令行")
  -- 全码点循环超过默认解释步数，单独在原生程序中验证两个方向。
  let scalars ← accord #["--native","Tests/fixtures/utf8-all-scalars.ac"]
  unless scalars.exitCode == 0 && scalars.stdout.trimAscii == "42" && scalars.stderr.isEmpty do
    throw (IO.userError s!"UTF-8 全量检查失败 {scalars.exitCode} {scalars.stdout}{scalars.stderr}")
  IO.println "Native CLI OK, including all Unicode scalars"

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => do
      unless Platform.isWindows do throw (IO.userError "--msvc requires Windows")
      pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckC11.lean [--msvc]")
  if args.isEmpty then nativeCLI
  let compare := compare tool
  IO.println (if args.isEmpty then "Clang C11" else "MSVC C11")
  failedRequests tool "examples/try-new.ac" ["-1"]
  failedRequests tool "examples/try-new-result.ac" ["-1","-2","-3"]
  failedRequests tool "examples/try-bind.ac" ["-1","-1","-1","-1"]
  compare "Tests/fixtures/match-binding.ac" (.ok (42,0))
  compare "Tests/fixtures/return-activation.ac" (.ok (42,1))
  vectorReads tool
  -- 只读字面量不产生资源，动态串扩容失败则撤销半个 UTF-8 字符。
  compare "Tests/fixtures/literals83.ac" (.ok (42,0))
  compare "Tests/fixtures/string83.ac" (.ok (42,10))
  compare "Tests/fixtures/utf8-scalar.ac" (.ok (42,1))
  failedRequests tool "Tests/fixtures/string83.ac" ["90","43"]
  compare "Tests/fixtures/format84.ac" (.ok (42,8))
  failedRequests tool "Tests/fixtures/format84.ac" ["-1","-2"]
  compare "Tests/fixtures/hashmap85.ac" (.ok (42,18))
  failedRequests tool "Tests/fixtures/hashmap85.ac" ["44","44","44","43","43","43"]
  compare "Tests/fixtures/hashmap-move.ac" (.ok (42,15))
  compare "Tests/fixtures/hashmap-owned.ac" (.ok (42,9))
  compare "Tests/fixtures/hashmap-option.ac" (.ok (42,6))
  compare "Tests/fixtures/hashmap-collisions.ac" (.ok (42,112))
  compare "Tests/fixtures/vec-swap-remove.ac" (.ok (42,2))
  compare "Tests/fixtures/vec-truncate.ac" (.ok (42,11))
  failedRequests tool "Tests/fixtures/hashmap-move.ac" ["44","44","44","44","44","44","43","43","43","43"]
  compare "Tests/fixtures/iter86.ac" (.ok (42,5))
  -- 首轮 continue、末轮 break，两轮跳转都须释放本轮的 item。
  compare "Tests/fixtures/iter-control.ac" (.ok (42,4))
  failedRequests tool "Tests/fixtures/iter-control.ac" ["-1"]
  compare "Tests/fixtures/integer-limits.ac" (.ok (42,0))
  compare "Tests/fixtures/math89.ac" (.ok (42,0))
  compare "Tests/fixtures/math89-num.ac" (.ok (42,0))
  compare "Tests/fixtures/calls-owned.ac" (.ok (42,1))
  compare "Tests/fixtures/call-temporaries.ac" (.ok (42,3))
  compare "Tests/fixtures/move-condition.ac" (.ok (42,11))
  compare "Tests/fixtures/short-circuit.ac" (.ok (42,2))
  compare "Tests/fixtures/copy-fields.ac" (.ok (42,1))
  -- 每项固定期望返回值和实际创建的资源数量，避免解释器与后端一起丢失清理而通过。
  let examples : List (String × Int × Nat) := [
    ("allocator",42,1), ("arena",42,2), ("bindings",42,4), ("bump",42,1), ("capture",18,1),
    ("calls",42,0), ("clamp",5,0), ("clone",42,2), ("collection-methods",42,5),
    ("contract",42,0), ("control-flow",42,6), ("curry",42,0),
    ("derive",42,0), ("generated",42,0), ("groups",42,0),
    ("hkt",84,0), ("integers",42,0), ("interfaces",42,0), ("lambda",42,3), ("lexical-loans",42,6),
    ("methods",42,0), ("move",42,1),
    ("move-result",42,2), ("move-swap-result",7,3), ("mut-result",42,2), ("mut-swap",7,2),
    ("mut-swap-arena",35,3), ("mut-swap-branch",35,3), ("mut-swap-result",7,3),
    ("owned-audio",42,2), ("owned-list",42,3), ("pair",42,2), ("positive",42,1),
    ("reflect",42,0), ("release-route",1,2), ("resource-calls",42,2),
    ("result",42,1), ("scope",6,5), ("self-move",42,1), ("sequential-calls",63,3),
    ("sicp-l1",42,0), ("sicp-l2",42,0), ("slot-swap",42,2),
    ("specialize",43,1), ("staging",42,0), ("stdlib",42,2), ("try-new",42,1),
    ("task-owned",42,1), ("tasks",42,3),
    ("try-new-result",42,3), ("try-bind",42,4), ("type-flow",42,1), ("update",9,2), ("vec",42,2), ("vec-owned",7,4),
    ("writeback",84,1),
    ("modules/src/main",36,0),
    ("primitives/atomic-slot",42,4), ("primitives/borrow",42,1), ("primitives/counted",42,2),
    ("primitives/interleave",35,1), ("primitives/rc-runtime",32,7), ("primitives/resume",42,2),
    ("primitives/slab",42,2), ("primitives/tracegc",42,34)]
  for (name,value,count) in examples do
    compare s!"examples/{name}.ac" (.ok (value,count))
  compare "examples/invalid/add-overflow.ac" (.error "OVERFLOW")
  compare "examples/invalid/div-zero.ac" (.error "DIV_ZERO")
  audit (examples.map Prod.fst)
  let update := include_str "../../examples/update.ac"
  let cases : List (String × Except String (Int × Nat)) := [
    -- mut 归还字段，try! 只决定是否提前返回。错误路径也保留调用前已经完成的写入。
    (update.replace "normalize_left(q, true)" "normalize_left(q, false)", .ok (42,2)),
    (update.replace "return Err(9);" "x.write(41); return Err(9);", .ok (-2,2)),
    -- 交换作为类型查询只检查权限，不得真的交换一次。
    ("fn main = () -> i32 {
        let a = 17; let T = type_of(replace(a, 25)); let c: T = 25; a + c
      }", .ok (42,0)),
    -- 临时闭包写回后立即归还，后续语句可再次捕获同一对象。
    ("fn apply = (f: (i32 -> (i32 -> ())), x: i32, y: i32) -> () { f(x, y); }
      fn main = () -> i32 {
        let n = heap.new(0);
        apply(fn x: i32 -> y: i32 -> () { n.write(x * y); }, 5, 8);
        (fn () -> () { n.write(n.read() + 2); })();
        n.read()
      }", .ok (42,1)),
    -- 只有实际的标量调用应进入 C，类型查询中的堆分配不能留下副作用。
    ("fn Value = T: Type -> Type {if implements(T, Copy) {return T;} Owned(T)}
      fn keep = x: Value(T) -> Value(T) {x}
      fn main = () -> i32 {let A = type_of(heap.new(1)); let n: Value(i32) = 42; keep(n)}",
      .ok (42,0)),
    -- 把两个 mut 写回和 Result 分开，验证原生路径是否交换了实际槽。
    ("import std.memory.mem; fn swap = (a: mut Owned(i32), b: mut Owned(i32)) -> () {
       b = exchange(a, b); ()
     } fn main = () -> i32 {
       let a = heap.new(7); let b = heap.new(35); swap(a, b);
       if a.read() != 35 { return -1; } b.read()
     }", .ok (7,2)),
    ("fn change = n: mut i32 -> i32 { n = 32; n } fn main = () -> i32 { let n = 10; add(n, change(n)) }",
      .ok (42,0)),
    ("fn sum = n: i32 -> i32 { if n == 0 { return 0; } add(n, sum(sub(n, 1))) } fn main = () -> i32 { sum(9) }",
      .ok (45,0)),
    ("fn main = () -> i32 { let a = -7; add(a / 3, a % 3) }",
      .ok (-3,0)),
    ("fn main = () -> i32 { let a: i8 = -128; let b: i8 = -1; if wrapping_add(a, b) == 127 { return 42; } 0 }",
      .ok (42,0)),
    ("fn main = () -> i32 { let n: u8 = 250; if saturating_add(n, 7) == 255 { return 42; } 0 }",
      .ok (42,0)),
    ("fn main = () -> i32 { let x: u32 = 4294967295; mul(x, x); 0 }",
      .error "OVERFLOW"),
    ("fn main = () -> i32 { let x: i32 = -2147483648; x / (-1) }",
      .error "OVERFLOW"),
    ("fn main = () -> i32 { let x: i32 = -2147483648; x % (-1) }",
      .error "OVERFLOW"),
    -- 64 位边界上验证相同比特的不同解释、加法回绕和必须在计算前拦截的溢出。
    ("fn main = () -> i32 {
       let x: u64 = 18446744073709551615;
       let c = as_overflow(i64, x);
       if c.overflow { if c.value == -1 { return 42; } } 0
     }",
      .ok (42,0)),
    ("fn main = () -> i32 {
       let x: i64 = -9223372036854775808;
       let s = add_overflow(x, -1);
       if s.overflow { if s.value == 9223372036854775807 { return 42; } } 0
     }",
      .ok (42,0)),
    ("fn main = () -> i32 {
       let x: u64 = 18446744073709551615;
       if saturating_add(x, 1) == x { if wrapping_add(x, 1) == 0 { return 42; } } 0
     }",
      .ok (42,0)),
    ("fn main = () -> i32 { let x: u64 = 18446744073709551615; mul(x, 2); 0 }",
      .error "OVERFLOW"),
    ("fn main = () -> i32 { let x: i64 = -9223372036854775808; div(x, -1); 0 }",
      .error "OVERFLOW"),
    -- 清理子对象不回退 Arena 游标，第三次分配走 Err，并跳出循环。
    ("import std.memory.arena; fn main = () -> i32 {
       let pool = Arena.try_new(8);
       match pool {
         Ok(p) => {
           let i = 0;
           while i < 3 {
             let r = p.try_new(i);
             match r { Ok(x) => { i = add(i, 1); } Err(_) => { return i; } }
           }
           return 0;
         }
         Err(_) => { return -1; }
       }
     }",
      .ok (2,3)),
    -- 不解构递归 Owned，校验清理 head 时也释放 tail。
    ("import std.core.option; struct Node { value: i32, next: Option(Owned(Node)) }
     fn main = () -> i32 {
       let a = Node(7, None); let tail = heap.new(a);
       let b = Node(35, Some(tail)); let head = heap.new(b);
       42
     }",
      .ok (42,2)),
    -- 一次调用同时带有旧值快照和副作用，返回闭包经过循环替换后仍须有效。
    ("struct Point { x: i32 }
      impl Copy for Point {}
      fn change = p: mut Point -> i32 { p.x = 35; p.x }
      fn combine = (p: Point, y: i32) -> i32 { add(p.x, y) }
      fn main = () -> i32 { let p = Point(7); combine(p, change(p)) }",
      .ok (42,0)),
    ("fn plus = a: i32 -> x: i32 -> i32 { add(a, x) }
      fn wrap = f: (i32 -> i32) -> x: i32 -> i32 { add(1, f(x)) }
      fn main = () -> i32 {
        let f = plus(10); let i = 0;
        while i < 22 { f = wrap(f); i = add(i, 1); }
        f(10)
      }",
      .ok (42,0))]
  IO.FS.withTempDir fun dir => do
    for (src,want) in cases, i in [:cases.length] do
      let path := dir / s!"extra{i}.ac"
      IO.FS.writeFile path src
      compare path.toString want
  let probes := [("invalid/moved","MOVED"), ("invalid/call-alias","ALIAS"),
      ("invalid/call-balance","BALANCE"), ("invalid/capture-ref","CAPTURE_REF"),
      ("invalid/clamp","LIR"), ("invalid/contract","LIR"), ("ffi-generated","CAPABILITY"), ("tasks","CAPABILITY")]
  for (name,why) in probes do rejects name why
  rejects "ffi-generated" "C11:" #["--allow","IO"]
  IO.println s!"C11 OK: {examples.length} examples, {cases.length} boundary cases, 2 runtime errors, {probes.length + 1} rejection probes"
