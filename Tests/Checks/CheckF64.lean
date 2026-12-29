import Accord.Backend.Native

/-! 用 CLI 对照解释执行与 C11 原生产物。浮点转换失败必须在强转之前拦住。 -/
open System Accord.Native

private def accord (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

private def nativeRun (tool : Toolchain) (src : String) : IO IO.Process.Output := do
  let out ← accord #["--allow","Thread","--emit-c",src]
  unless out.exitCode == 0 do throw (IO.userError s!"{src}: {out.stderr}")
  IO.FS.withTempDir fun dir => do
    let exe ← compile tool dir out.stdout (audit := true)
    IO.Process.output {cmd := exe.toString}

private def compare (tool : Toolchain) (src : String) (slots : Nat) : IO Unit := do
  let trace ← accord #["--allow","Thread","--trace",src]
  let events := trace.stderr.lines.toList.map (·.trimAscii.toString)
  let created := events.countP (fun e => e.startsWith "C " && e != "C heap")
  let released := events.countP (fun e => e.startsWith "F " && e != "F heap")
  unless trace.exitCode == 0 && trace.stdout.trimAscii == "42" && created == slots && released == slots do
    throw (IO.userError s!"{src}: 解释器跟踪不符 {trace.exitCode} {trace.stdout}{trace.stderr}")
  let run ← nativeRun tool src
  unless run.exitCode == 0 && run.stdout.trimAscii == "42" &&
      run.stderr.trimAscii.toString == s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"{src}: 原生结果不符 {run.exitCode} {run.stdout}{run.stderr}")

private def rejects (label code : String) (out : IO.Process.Output) : IO Unit := do
  unless out.exitCode != 0 && out.stdout.isEmpty && out.stderr.contains code do
    throw (IO.userError s!"{label}: 预期 {code}，实际 {out.exitCode} {out.stdout}{out.stderr}")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckF64.lean [--msvc]")
  compare tool "Tests/fixtures/f64.ac" 1
  compare tool "Tests/fixtures/f64-cell.ac" 5
  IO.FS.withTempDir fun dir => do
    let path := dir / "check.ac"
    let write := fun (body : String) =>
      IO.FS.writeFile path ("fn main = () -> i32 { " ++ body ++ " 0 }")
    let bad := [
      ("let x: f64 = 1;", "TYPE"), ("let a = 1.0 + 1;", "TYPE"),
      ("let x: f64 = -0;", "TYPE"), ("let a = 1.0 + (-0);", "TYPE"),
      ("let a = 1.0 % 0.5;", "TYPE"), ("let a = as_overflow(i64, 1.0);", "TYPE"),
      ("let a = i64_to_f64(1.0);", "TYPE"), ("let a = f64_to_i64(1);", "TYPE"),
      ("let a = f64_from_bits(-1);", "OVERFLOW"),
      ("let a = f64_from_bits(18446744073709551616);", "OVERFLOW"),
      ("let a = f64_to_bits(0);", "TYPE"),
      ("let a: Array(f64, 2) = array_repeat(2, 0.0);", "TYPE"),
      ("let a = array_repeat(2, 0.0);", "TYPE"),
      ("let a = bit_not(1.0);", "TYPE"),
      ("let a = 1e309;", "FLOAT"), ("let a = 1e-500;", "FLOAT"), ("let a = 1.0e+;", "FLOAT"),
      ("let x = heap.new(1.0); let y = x; let z = x.read();", "MOVED")]
    for (body, code) in bad do
      write body
      rejects body code (← accord #["--emit-c",path.toString])
    let intOps := ["bit_and","bit_or","bit_xor","shl","shr","wrapping_add","saturating_add","add_overflow"]
    for op in intOps do
      write s!"let a = {op}(1.0, 1.0);"
      rejects op "TYPE" (← accord #["--emit-c",path.toString])
    let unsupported := [
      ("extern \"C\" fn echo: f64 -> i32;", "FFI"), ("extern \"C\" fn echo: i32 -> f64;", "FFI"),
      ("repr(C) struct X { value: f64 } impl Copy for X {}", "LAYOUT"),
      ("total fn self = x: f64 -> Bool { x == x }", "LIR")]
    for (decl, code) in unsupported do
      IO.FS.writeFile path (decl ++ " fn main = () -> i32 { 0 }")
      rejects decl code (← accord #["--emit-c",path.toString])
    let exports := ["pub fn echo = x: f64 -> i32 { 0 }", "pub fn echo = x: i32 -> f64 { 1.0 }"]
    for decl in exports do
      IO.FS.writeFile path decl
      for flag in ["--emit-header","--emit-lib"] do
        rejects decl "EXPORT" (← accord #[flag,path.toString])
    let overflow := ["9223372036854775808.0", "-9223372036854777856.0", "1.0 / 0.0", "0.0 / 0.0"]
    for x in overflow do
      write s!"let y = f64_to_i64({x});"
      rejects x "OVERFLOW" (← accord #[path.toString])
      rejects x "OVERFLOW" (← nativeRun tool path.toString)
    let rejected := bad.length + intOps.length + unsupported.length + 2 * exports.length
    IO.println s!"f64 OK: scalar and mixed records, {rejected} rejected, {overflow.length} checked conversions"
