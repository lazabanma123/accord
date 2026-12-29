import Accord.Interpreter
import Accord.Backend.Native

/-! 用 Cells 的短副本对照解释器、原生执行及实际选中的循环版本。 -/
open Accord

namespace FloatLoopTest

private def edit (src before after : String) : IO String := do
  unless (src.splitOn before).length == 2 do throw (IO.userError s!"未找到唯一的 {before}")
  return src.replace before after

private def instrument (code : String) (refined : Bool) : IO String := do
  let lines := code.splitOn "\n"
  let sites := fun (marker : String) =>
    (lines.filter fun l => l.contains " = " && l.contains marker).length
  -- i64 转浮点再乘 0.25 单独就能证明有界，慢版也可少一次规范化。
  let conversions := if refined then 2 else 0
  unless sites " = ac_i64_unchecked(" == conversions &&
      sites " = ac_f64_to_i64(" == 4 - conversions &&
      sites " = ac_float_unchecked(" == (if refined then 5 else 2) do
    throw (IO.userError "检查消除与记录写回后的界不符")
  unless (code.splitOn "_record && ac_dense_covers(").length == 2 do
    throw (IO.userError "缺少整数对预检")
  return String.intercalate "\n" <| lines.map fun line =>
    if line.contains "_record && ac_dense_covers(" then
      "fprintf(stderr, \"pass \");\n" ++ line ++ "\nfprintf(stderr, \"fast \");"
    else line

private def compare (tool : Native.Toolchain) (src trace : String)
    (overflow := false) (refined := true) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let c ← instrument (← IO.ofExcept p.emitC) refined
  let expected ← match p.run with
    | .ok r => do
      if overflow then throw (IO.userError "解释器漏报溢出")
      pure (toString r.value, "alloc=1 free=1", 0)
    | .error e => do
      unless overflow && e.contains "OVERFLOW" do throw (IO.userError e)
      pure ("", "OVERFLOW", 1)
  IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir c (audit := true)
    let out ← IO.Process.output {cmd := exe.toString}
    unless out.exitCode.toNat == expected.2.2 && out.stdout.trimAscii.toString == expected.1 &&
        out.stderr.trimAscii.toString == trace ++ expected.2.1 do
      throw (IO.userError s!"{expected} {trace}，实际 {out.exitCode} {out.stdout} {out.stderr}")

def run : IO Unit := do
  let tool ← Native.clang
  let src ← edit (← IO.FS.readFile "bench/Cells.ac") "size: usize = 1024" "size: usize = 2"
  let src ← edit src "pass < 768" "pass < 3"
  let seed := fun (x : String) => edit src "seed.value, 0.0" x
  let fast := "pass fast pass fast pass fast "
  let slow := "pass pass pass "
  compare tool src fast
  compare tool (← seed "seed.value, -1099511627776.0") fast
  compare tool (← seed "seed.value, 1099511627777.0") slow
  compare tool (← seed "-1099511627776, 0.0") fast
  compare tool (← seed "1099511627777, 0.0") slow
  for v in ["0x7ff0000000000000", "0xfff0000000000000", "0x7ff8000000000001"] do
    compare tool (← seed ("seed.value, f64_from_bits(" ++ v ++ ")")) "pass " true
  -- 改为放大后无法保持浮点界，但整数对仍可用。
  compare tool (← edit src "c.real * 0.5" "c.real * 2.0") fast false false
  IO.println "Float loop OK: invariant, boundary, fallback, NaN, infinities, growing feedback"

end FloatLoopTest

def main : IO Unit := FloatLoopTest.run
