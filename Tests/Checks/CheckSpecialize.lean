import Accord.Backend.Native

/-! 对照真实 CLI 与带审计的 C11 产物。用法为 lake env lean --run Tests/Checks/CheckSpecialize.lean [--msvc]。 -/
open System Accord.Native

private def accord (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

-- 从参数和有检查的算术结果构造记录，不能只识别字面量。
private def scalars := r#"
struct Sample { tag: i8, good: Bool, reading: f64, delta: i16 }
impl Copy for Sample {}

fn sample = (tag: i8, good: Bool, reading: f64, n: i16) -> Sample {
    Sample(tag, good, reading, n - 1)
}

fn main = () -> i32 {
    let mark = sample(-128, true, -0.0, -32767);
    if mark.tag != (-128) { return 1; }
    if mark.good == false { return 2; }
    if f64_to_bits(mark.reading) != 0x8000000000000000 { return 3; }
    if mark.delta != (-32768) { return 4; }
    42
}
"#

-- Row 的五个字段强制引用计数路径。读出 row 后覆盖其唯一父记录，
-- 两个分支分别在同一过程里使用闭包和标量，汇合后再写入数字。
private def mixed := r#"
struct Row { a: i32, b: i32, c: i32, d: i32, e: i32 }
impl Copy for Row {}
struct Parent { row: Row, id: i32 }
impl Copy for Parent {}

fn make = n: i32 -> Parent { Parent(Row(1, 2, 3, 4, n), n) }
fn add = r: Row -> x: i32 -> i32 { r.e + x }
fn capture = r: Row -> (i32 -> i32) { add(r) }

fn inspect = (n: i32, flag: Bool) -> i32 {
    let parent = make(n);
    let saved = parent.row;
    parent = make(99);
    let other = parent.row;
    if other.e != 99 { return -1; }
    if flag {
        let f = capture(saved);
        if f(1) != n + 1 { return -2; }
        if f(2) != n + 2 { return -3; }
    } else {
        let x = saved.e + 1;
        if x != n + 1 { return -4; }
    }
    let next = n + 1;
    next
}

fn main = () -> i32 {
    let i = 0;
    let flip = false;
    let before = make(7);
    if before.id != 7 { return -5; }
    while i < 42 {
        let next = inspect(i, flip);
        if next != i + 1 { return -6; }
        i = next;
        flip = flip == false;
    }
    i
}
"#

-- 提前返回消费实参的调用会生成临时绑定。后面的 count 即使复用它的物理槽，
-- 也不能让前一条路径中的 Row 被当成纯数字。
private def earlyReturn := r#"
struct Row { a: i32, b: i32, c: i32, d: i32, e: i32 }
impl Copy for Row {}
fn consume = x: Owned(i32) -> Row {
    let a = x.read();
    Row(1, 2, 3, 4, a)
}
fn choose = (x: Owned(i32), flag: Bool) -> Row {
    if flag { return consume(x); }
    let count = 1;
    Row(count, 2, 3, 4, 5)
}
fn main = () -> i32 {
    let x = heap.new(42);
    let y = choose(x, true);
    y.e
}
"#

private def check (tool : Toolchain) (name src : String) (overflow := false) (slots := 0) : IO String :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / (name ++ ".ac")).toString
    IO.FS.writeFile file src
    let reference ← accord #[file]
    let c ← accord #["--emit-c",file]
    unless c.exitCode == 0 do throw (IO.userError s!"{name}: {c.stderr}")
    let exe ← compile tool dir c.stdout (audit := true)
    let run ← IO.Process.output {cmd := exe.toString}
    let ok := if overflow then
        reference.exitCode == 1 && reference.stdout.isEmpty && reference.stderr.contains "OVERFLOW" &&
        run.exitCode == 1 && run.stdout.isEmpty && run.stderr.trimAscii == "OVERFLOW"
      else
        reference.exitCode == 0 && reference.stdout.trimAscii == "42" &&
        run.exitCode == 0 && run.stdout.trimAscii == "42" && run.stderr.trimAscii.toString == s!"alloc={slots} free={slots}"
    unless ok do
      throw (IO.userError s!"{name}: Lean {reference.exitCode} {reference.stdout}{reference.stderr} C {run.exitCode} {run.stdout}{run.stderr}")
    return c.stdout

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckSpecialize.lean [--msvc]")
  let c ← check tool "scalars" scalars
  discard (check tool "overflow" (scalars.replace "-32767" "-32768") true)
  discard (check tool "mixed" mixed)
  -- 跳过运行时的辅助函数，在生成的过程内匹配调用，不依赖局部编号。
  let procs := fun (code : String) => (code.splitOn "ac_value ac_fn").drop 1
  unless (procs c).any (·.contains "ac_inline_record(4,") && !(procs c).any (·.contains "ac_pack(") do
    throw (IO.userError "纯标量形参应直接构造四字段记录，无需通用 ac_pack")
  let early ← check tool "early" earlyReturn (slots := 1)
  -- 直接返回恰好可能抵消漏掉的复制和释放，单看数值及审计计数无法发现分类错误。
  let choose := (procs early).find? fun body => body.contains "if (" && body.contains "ac_pack(5,"
  unless choose.any (fun body => body.contains "ac_copy(" && body.contains "ac_drop(") do
    throw (IO.userError "提前返回的动态记录与后续标量共用槽时必须保留引用管理")
  IO.println "Specialization OK: scalar parameters, signed zero, checked overflow, nested snapshots, closures and early returns"
