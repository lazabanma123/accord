import Accord.Backend.Native

/-! 在仓库根目录执行 lake env lean --run Tests/Checks/CheckCompactVec.lean。
    同一个 CLI 检查程序、运行解释器、生成 C。Windows x64 另核对直接堆请求峰值。 -/
open System Accord.Native

private def accord (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

private def emit (src : String) : IO String := do
  let c ← accord #["--emit-c",src]
  unless c.exitCode == 0 do throw (IO.userError s!"{src}: {c.stderr}")
  return c.stdout

private def nativeRun (tool : Toolchain) (code : String) (measure := false) : IO IO.Process.Output :=
  IO.FS.withTempDir fun dir => do
    -- 只包裹公开的 C 入口。无需知道向量布局、分配函数名或预留算法。
    let audited ← if measure && Platform.isWindows then do
      IO.FS.writeFile (dir / "HeapAudit.h") (← IO.FS.readFile "bench/HeapAudit.h")
      pure ("#include \"HeapAudit.h\"\n#define main compact_entry\n" ++ code ++
        "\n#undef main\nint main(void) { bench_begin(); return compact_entry(); }\n")
      else pure code
    let exe ← compile tool dir audited (audit := true)
    IO.Process.output {cmd := exe.toString}

private def compare (tool : Toolchain) (src : String) (slots : Nat) : IO Nat := do
  let trace ← accord #["--trace",src]
  let events := trace.stderr.lines.toList.map (·.trimAscii.toString)
  let created := events.countP (fun e => e.startsWith "C " && e != "C heap")
  let freed := events.countP (fun e => e.startsWith "F " && e != "F heap")
  unless trace.exitCode == 0 && trace.stdout.trimAscii == "42" && created == slots && freed == slots do
    throw (IO.userError s!"{src}: 解释器 {trace.exitCode} {trace.stdout} {created}/{freed} {trace.stderr.take 400}")
  let code ← emit src
  let run ← nativeRun tool code true
  let lines := run.stderr.lines.toList.map (·.trimAscii.toString)
  unless run.exitCode == 0 && run.stdout.trimAscii == "42" &&
      lines.head? == some s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"{src}: 原生 {run.exitCode} {run.stdout}{run.stderr}")
  if !Platform.isWindows then return 0
  let [_, line] := lines | throw (IO.userError s!"{src}: 缺少堆审计 {run.stderr}")
  let ["HEAP",_,_,_,peak,"live=0","bytes=0"] := line.splitOn " "
    | throw (IO.userError s!"{src}: 堆审计异常 {line}")
  let some n := (peak.dropPrefix "peak=").toString.toNat?
    | throw (IO.userError s!"{src}: 无法读取峰值 {line}")
  unless n > 0 do throw (IO.userError s!"{src}: 未观察到堆请求")
  return n

private structure Case where
  name : String
  width : Nat
  init : String
  checks : String
  fields : String

-- 2053 略大于 2048，逐个写入至满。即使元素已压紧，增长到 4096 也会超预算。
private def filled (c : Case) (capacity := 2053) (count := 2053) : String :=
  let decl := if c.fields.isEmpty then "" else
    "struct " ++ c.name ++ " { " ++ c.fields ++ " }\nimpl Copy for " ++ c.name ++ " {}\n"
  "import std.collections.vec;\n" ++ decl ++
  "fn exercise = () -> Result(i32, AllocError) {
    let xs = Vec.try_new(" ++ c.name ++ ", " ++ toString capacity ++ ").try!();
    let x: " ++ c.name ++ " = " ++ c.init ++ ";
    let i: usize = 0;
    while i < " ++ toString count ++ " {
        let n = vec.try_push(xs, x).try!();
        i = i + 1;
    }
    if vec.capacity(xs) != " ++ toString capacity ++ " { return Ok(1); }
    if vec.len(xs) != i { return Ok(2); }
    let last = vec.pop(xs);
    match last {
        Some(v) => { " ++ c.checks ++ " }
        None => { return Ok(3); }
    }
    Ok(42)
}
fn main = () -> i32 {
    let r = exercise();
    match r { Ok(n) => { return n; } Err(_) => { return -1; } }
}"

private def byte : Case := ⟨"u8",1,"255","if v != 255 { return Ok(4); }",""⟩

private def cases : List Case := [
  byte,
  ⟨"i8",1,"-128","if v != (-128) { return Ok(4); }",""⟩,
  ⟨"f64",8,"f64_from_bits(0xffffffffffffffff)",
    "if f64_to_bits(v) != 0xffffffffffffffff { return Ok(4); }",""⟩,
  ⟨"Tag",2,"Tag(-32768)","if v.n != (-32768) { return Ok(4); }","n: i16"⟩,
  ⟨"Pair",4,"Pair(65535, -1)","if v.lo != 65535 { return Ok(4); } if v.hi != (-1) { return Ok(5); }",
    "lo: u16, hi: i16"⟩,
  ⟨"Point",24,"Point(1.5, -0.0, 5e-324)",
    "if v.x != 1.5 { return Ok(4); } if f64_to_bits(v.y) != 0x8000000000000000 { return Ok(5); }
     if f64_to_bits(v.z) != 1 { return Ok(6); }", "x: f64, y: f64, z: f64"⟩,
  ⟨"Small",8,"Small(-128, 255, -32768, 4294967295)",
    "if v.a != (-128) { return Ok(4); } if v.b != 255 { return Ok(5); }
     if v.c != (-32768) { return Ok(6); } if v.d != 4294967295 { return Ok(7); }",
    "a: i8, b: u8, c: i16, d: u32"⟩,
  ⟨"Padded",16,"Padded(false, -2147483648, -0.0)",
    "if v.a { return Ok(4); } if v.b != (-2147483648) { return Ok(5); }
     if f64_to_bits(v.c) != 0x8000000000000000 { return Ok(6); }",
    "a: Bool, b: i32, c: f64"⟩,
  ⟨"Row",32,"Row(-9223372036854775808, 0xffffffffffffffff, -0.0, -1)",
    "if v.a != (-9223372036854775808) { return Ok(4); } if v.b != 0xffffffffffffffff { return Ok(5); }
     if f64_to_bits(v.c) != 0x8000000000000000 { return Ok(6); } if v.d != (-1) { return Ok(7); }",
    "a: i64, b: u64, c: f64, d: i64"⟩]

private def reject (src : FilePath) (body code : String) : IO Unit := do
  IO.FS.writeFile src body
  let out ← accord #["--emit-c",src.toString]
  unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains code do
    throw (IO.userError s!"预期静态拒绝 {code}，实际 {out.exitCode} {out.stderr}")

private def boundaries (tool : Toolchain) (path : FilePath) (fallback : String) : IO Unit := do
  reject path (fallback.replace "vec.pop(packets)" "vec.get(packets, 0)") "COPY"
  reject path (fallback.replace "let d = vec.try_push(packets, second)"
    "let after = first.id; let d = vec.try_push(packets, second)") "MOVED"
  let overflow := (filled byte 3 1).replace "if v != 255" "if v + 1 != 0"
  IO.FS.writeFile path overflow
  let lean ← accord #[path.toString]
  let c ← nativeRun tool (← emit path.toString)
  for out in [lean,c] do
    unless out.exitCode != 0 && out.stdout.isEmpty && out.stderr.contains "OVERFLOW" do
      throw (IO.userError s!"u8 上溢未拒绝 {out.exitCode} {out.stdout}{out.stderr}")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckCompactVec.lean [--msvc]")
  let src := fun (name : String) => s!"Tests/fixtures/compact-{name}.ac"
  discard (compare tool (src "storage") 2)
  discard (compare tool (src "bytes") 9)
  discard (compare tool (src "fallback") 11)
  IO.FS.withTempDir fun dir => do
    let path := dir / "sample.ac"
    boundaries tool path (← IO.FS.readFile (src "fallback"))
    let mut failures := #[]
    for c in cases do
      IO.FS.writeFile path (filled c)
      let peak ← compare tool path.toString 1
      if Platform.isWindows then
        let bound := 2053 * c.width + 1024
        IO.println s!"{c.name}: peak={peak} bound={bound}"
        if peak > bound then failures := failures.push c.name
    -- 只写三项。覆盖 64 KiB 前后，允许不同的增长次数，禁止按整块预留。
    for cap in [65535,65536,65537,1048579] do
      IO.FS.writeFile path (filled byte cap 3)
      let sparse ← compare tool path.toString 1
      if Platform.isWindows then
        IO.println s!"sparse {cap}: peak={sparse} bound=1024"
        if sparse > 1024 then failures := failures.push s!"sparse {cap}"
    unless Platform.isWindows do IO.println "HeapAudit requires Windows x64, checked values and resource counts only"
    unless failures.isEmpty do throw (IO.userError s!"超出堆请求上界 {failures}")
  IO.println "Compact Vec OK: scalar and record bounds, sparse reservation, growth, snapshots and cleanup"
