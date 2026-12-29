import Accord.Interpreter
import Accord.Backend.Native

/-! 位操作的独立对照。对同一份检查结果分别执行 Lean 和 Clang C11，另核对静态拒绝。 -/
open Accord

private def compareBits (tool : Native.Toolchain) (name src : String)
    (expected : Except String Int) : IO Unit := do
  let program ← IO.ofExcept (checkProgram {body := src, file := name})
  let c ← IO.ofExcept program.emitC
  let native ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir c (audit := true)
    IO.Process.output {cmd := exe.toString}
  let reference := program.run
  let ok := match expected, reference with
    | .ok n, .ok out =>
      out.value == n && native.exitCode == 0 && native.stdout.trimAscii.toString == toString n &&
      native.stderr.trimAscii == "alloc=0 free=0"
    | .error tag, .error msg =>
      msg.contains (tag ++ ":") && native.exitCode == 1 && native.stdout.isEmpty &&
      native.stderr.trimAscii.toString == tag
    | _, _ => false
  unless ok do
    throw (IO.userError s!"{name}: Lean {repr reference}, C11 {native.exitCode} {native.stdout}{native.stderr}")

private def rejectBits (body tag : String) : IO Unit := do
  let src := "fn main = () -> i32 { " ++ body ++ " }"
  match checkProgram src with
  | .error msg =>
    unless msg.contains (tag ++ ":") do throw (IO.userError s!"{body}: expected {tag}, got {msg}")
  | .ok _ => throw (IO.userError s!"{body}: expected {tag}")

def main (args : List String) : IO Unit := do
  let tool ← if args == ["--msvc"] then pure Native.Toolchain.msvc else Native.clang
  let tokens ← IO.ofExcept (Parse.lex "&& .try!() & | ^ << >>")
  unless tokens.map Token.text == #["&&",".","try","!","(",")","&","|","^","<<",">>","<eof>"] do
    throw (IO.userError "Unexpected token split")
  if let .ok _ := Parse.lex "||" then throw (IO.userError "Unexpected token ||")
  for name in ["chip8.ac","boundaries.ac","precedence.ac"] do
    compareBits tool name (← IO.FS.readFile ("Tests/fixtures/bits/" ++ name)) (.ok 42)
  compareBits tool "bitwise.ac" "fn main = () -> i32 { 5 & 3 }" (.ok 1)
  compareBits tool "hex.ac" "fn main = () -> i32 { 0x200 }" (.ok 512)
  compareBits tool "shadowing" "
    fn bit_and = a: i32 -> b: i32 -> i32 { add(a, b) }
    fn bit_not = x: i32 -> i32 { x }
    fn main = () -> i32 { bit_not(bit_and(30, 12)) }" (.ok 42)
  for body in [
    "let a: u8 = 1; let b = shl(a, 8); 0",
    "shr(7, -1)",
    "let a: i64 = -1; let b = a >> 64; 0",
    "let a: u64 = 7; let b = a << 0xffffffffffffffff; 0"] do
    compareBits tool body ("fn main = () -> i32 { " ++ body ++ " }") (.error "SHIFT")
  rejectBits "0x" "HEX"
  rejectBits "0XfFg" "HEX"
  rejectBits "let x: u8 = 0x100; 0" "OVERFLOW"
  rejectBits "let x: i8 = 0xff; 0" "OVERFLOW"
  rejectBits "let x: u64 = 0x10000000000000000; 0" "OVERFLOW"
  rejectBits "let a: u8 = 1; let b: u16 = 2; let c = shl(a, b); 0" "TYPE"
  rejectBits "bit_and(true, false)" "TYPE"
  rejectBits "bit_not(true)" "TYPE"
  rejectBits "bit_not(1, 2)" "ARITY"
  rejectBits "let a = heap.new(7); let b = a; bit_not(a.read())" "MOVED"
  IO.println "Bits OK: 6 results, 4 shift failures, 10 static rejections"
