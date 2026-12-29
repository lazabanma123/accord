import Accord.Interpreter
import Accord.Backend.Native
import Accord.Optimization.C11BufferAccess

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckBufferAccess.lean [--msvc]。 -/
open Accord Accord.C11.BufferAccess

-- 只有相邻的同一缓冲区才可消去头部暂存。元素下标和目标值槽不代表资源号。
private def layout : CellLayout := {size := 8, alignment := 8}
private def getRow := Op.elements (.get 1 2 3) layout
private def setRow := Op.elements (.set 1 3 2) layout
private def writeBack (x : Nat) := Op.mem (.write x 0) "buf"

#guard (fuse 1 [getRow, .drop, .push 7]).isSome
#guard (fuse 1 [setRow, writeBack 1, .ret]).isSome
#guard (fuse 2 [getRow, .drop]).isNone
#guard (fuse 2 [setRow, writeBack 2]).isNone
#guard (fuse 1 [setRow, writeBack 2]).isNone
#guard (fuse 1 [setRow, .mem (.write 1 4) "buf"]).isNone
#guard (fuse 1 [getRow, .push 0, .drop]).isNone
#guard (fuse 1 [setRow, .drop]).isNone
#guard (fuse 1 [getRow, writeBack 1]).isNone
#guard (fuse 1 [.elements (.swapLast 1 3) layout, writeBack 1]).isNone

private def exampleSrc := r#"
import std.collections.vec;
fn exercise = () -> Result(i32, AllocError) {
    let rows = vec.try_new(i64, 1).try!();
    let n = vec.try_push(rows, -13).try!();
    let saved = vec.get(rows, 0);
    if vec.set(rows, 1, 88) { return Ok(1); }
    if vec.set(rows, 0, 42) == false { return Ok(2); }
    let missing = vec.get(rows, 1);
    match missing { Some(x) => { return Ok(3); } None => {} }
    match saved {
        Some(x) => {
            if x / 5 != (-2) { return Ok(4); }
            if x % 5 != (-3) { return Ok(5); }
            if x / (-5) != 2 { return Ok(6); }
            if x % (-5) != (-3) { return Ok(7); }
        }
        None => { return Ok(8); }
    }
    let low: i64 = -9223372036854775808;
    let high: i64 = 9223372036854775807;
    if low + high != (-1) { return Ok(9); }
    if low / 1 != low { return Ok(10); }
    if low % 1 != 0 { return Ok(11); }
    let payload = f64_from_bits(0xfff8000000000042);
    if f64_to_bits(payload + 1.0) != 0x7ff8000000000000 { return Ok(12); }
    let current = vec.get(rows, 0);
    match current {
        Some(x) => { let answer = as_overflow(i32, x); return Ok(answer.value); }
        None => { return Ok(13); }
    }
}
fn main = () -> i32 {
    let result = exercise();
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
"#

private def compare (tool : Native.Toolchain) (src : String) (error : Option String := none) :
    IO String := do
  let program ← IO.ofExcept (checkProgram src)
  let code ← IO.ofExcept program.emitC
  let reference := program.run
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  let ok := match reference, error with
    | .ok r, none =>
      r.value == 42 && out.exitCode == 0 && out.stdout.trimAscii == "42" &&
        out.stderr.trimAscii == "alloc=1 free=1"
    | .error msg, some tag =>
      msg.contains (tag ++ ":") && out.exitCode == 1 && out.stdout.isEmpty &&
        out.stderr.trimAscii.toString == tag
    | _, _ => false
  unless ok do
    throw (IO.userError s!"{src}\nLean {repr reference}, C {out.exitCode} {out.stdout}{out.stderr}")
  return code

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => Native.clang
    | ["--msvc"] => pure Native.Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckBufferAccess.lean [--msvc]")
  let code ← compare tool exampleSrc
  let defs := code.splitOn "\n}"
  let accessors := defs.filter (·.contains " = ac_dense_at(")
  unless code.contains "static void ac_fn" && code.contains "ac_i64_div(" &&
      accessors.length == 2 && accessors.all (fun f =>
        !(f.contains "ac_read(" || f.contains "ac_write(")) do
    throw (IO.userError "未命中两条缓冲区访问路径或 i64 特化")
  for (expr,tag) in [("high + 1","OVERFLOW"), ("low + (-1)","OVERFLOW"),
      ("low / (-1)","OVERFLOW"), ("low % (-1)","OVERFLOW"),
      ("low / 0","DIV_ZERO"), ("high % 0","DIV_ZERO")] do
    let src := "fn check = (low: i64, high: i64) -> i64 { " ++ expr ++
      " } fn main = () -> i32 { let n = check(-9223372036854775808, 9223372036854775807); " ++
      "if n == 0 { return 1; } 0 }"
    discard (compare tool src (some tag))
  IO.println "Buffer access OK: get/set, snapshots, signed i64, NaN and error paths"
