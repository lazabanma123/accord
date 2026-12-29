import Accord.Interpreter
import Accord.Backend.Native

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckFloatRange.lean。
    对照解释器、生成的调用点和 Clang 原生产物。 -/
open Accord

namespace FloatRangeTest

private def half := r#"
fn half = x: i64 -> i64 {
    let n = f64_to_i64 ((i64_to_f64 x) * 0.5);
    n
}
fn main = () -> i32 {
    if half 9223372036854775807 != 4611686018427387904 { return 1; }
    if half (-9223372036854775808) != (-4611686018427387904) { return 2; }
    if half (-3) != (-1) { return 3; }
    42
}
"#

private def arithmetic := r#"
fn main = () -> i32 {
    if f64_to_i64 ((10.25 + 0.5 - 0.25) * 4.0) != 42 { return 1; }
    if f64_to_bits ((-0.0) * 0.5) != 0x8000000000000000 { return 2; }
    if f64_to_bits (5e-324 * 1.0) != 1 { return 3; }
    42
}
"#

private def special := r#"
fn main = () -> i32 {
    if f64_to_i64 (-9223372036854775808.0) != (-9223372036854775808) { return 1; }
    let payload = f64_from_bits 0xfff8000000000042;
    if f64_to_bits payload != 0xfff8000000000042 { return 2; }
    if f64_to_bits (payload * 0.5) != 0x7ff8000000000000 { return 3; }
    if f64_to_bits ((1.0 / 0.0) * 0.0) != 0x7ff8000000000000 { return 4; }
    42
}
"#

-- 仅统计过程中的调用，排除 C 头部的定义和辅助函数互调。
private def sites (c : String) : List Nat :=
  let lines := c.lines.toList.dropWhile fun line => !(line.startsWith "ac_value ac_fn")
  let body := String.intercalate "\n" (lines.map (·.toString))
  ["ac_float_unchecked","ac_i64_unchecked","ac_float_result","ac_f64_to_i64"].map
    fun name => (body.splitOn (name ++ "(")).length - 1

private def check (tool : Native.Toolchain) (src : String) (expected : List Nat)
    (overflow := false) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let c ← IO.ofExcept p.emitC
  unless sites c == expected do
    throw (IO.userError s!"调用点不符 {sites c}，预期 {expected}\n{src}")
  match p.run, overflow with
  | .ok r, false => unless r.value == 42 do throw (IO.userError s!"解释器返回 {r.value}\n{src}")
  | .error e, true => unless e.contains "OVERFLOW" do throw (IO.userError e)
  | _, _ => throw (IO.userError s!"解释器路径不符\n{src}")
  IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir c (audit := true)
    let out ← IO.Process.output {cmd := exe.toString}
    let (status, value, audit) := if overflow then (1, "", "OVERFLOW") else (0, "42", "alloc=0 free=0")
    unless out.exitCode.toNat == status && out.stdout.trimAscii.toString == value &&
        out.stderr.trimAscii.toString == audit do
      throw (IO.userError s!"原生结果不符 {out.exitCode} {out.stdout}{out.stderr}\n{src}")

def run : IO Unit := do
  let tool ← Native.clang
  check tool half [1,1,0,0]
  check tool arithmetic [5,1,0,0]
  check tool special [0,0,2,1]
  let bad := ["9223372036854775808.0", "i64_to_f64 9223372036854775807",
    "-9223372036854777856.0", "1.0 / 0.0", "0.0 / 0.0", "f64_from_bits 0xfff8000000000042"]
  for x in bad do
    let src := "fn main = () -> i32 { let n = f64_to_i64 (" ++ x ++ "); 42 }"
    check tool src [0,0,0,1] true
  IO.println s!"f64 range OK: checked and unchecked calls, signed zero, raw bits, {bad.length} overflows"

end FloatRangeTest

def main : IO Unit := FloatRangeTest.run
