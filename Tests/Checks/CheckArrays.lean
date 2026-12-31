import Accord.Interpreter
import Accord.Api
import Accord.Backend.Native

/-! 对同一个已检查程序验证解释结果、C11 输出和按值数组的清理。 -/
open Accord

private def chipLayout :=
  "repr(C) Chip8 size=6218 align=2 ram@0 screen@4096 regs@6144 keys@6160 stack@6176 " ++
  "pc@6208 index@6210 sp@6212 delay@6213 sound@6214 seed@6216"

private def entry (s : String) := "fn main = () -> i32 { " ++ s ++ " }"

private def verify (tool : Native.Toolchain) (src : String) (bounds := false)
    (unique := false) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let code ← IO.ofExcept p.emitC
  -- 只在此程序的审计副本拦截写时复制。唯一局部值的循环更新应原位完成。
  let code ← if unique then do
      let site := "ac_value next = ac_array_from(source,"
      unless (code.splitOn site).length == 2 do throw (IO.userError "未找到唯一的数组复制入口")
      pure (code.replace site ("ac_fail(\"UNEXPECTED_COPY\"); " ++ site))
    else pure code
  let native ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  let ok := match p.run with
    | .ok v => !bounds && v.value == 42 && native.exitCode == 0 &&
      native.stdout.trimAscii == "42" && native.stderr.trimAscii == "alloc=0 free=0"
    | .error msg => bounds && msg.contains "BOUNDS" && native.exitCode == 1 &&
      native.stderr.trimAscii == "BOUNDS" && native.stdout.isEmpty
  unless ok do throw (IO.userError s!"{src}\n{repr p.run}\n{native.stdout}{native.stderr}")

def main (args : List String) : IO Unit := do
  let fixture ← IO.FS.readFile "Tests/fixtures/arrays.ac"
  let layout ← IO.ofExcept (Api.layouts fixture)
  unless layout == chipLayout do throw (IO.userError layout)
  let tool ← if args == ["--msvc"] then pure Native.Toolchain.msvc else Native.clang
  verify tool fixture
  verify tool "fn change = a: Array(u16, 2) -> Array(u16, 2) { array_set(a, 0, array_get(a, 1)) }
    fn main = () -> i32 {
      let a: Array(u16, 2) = array_repeat(2, 65535);
      let b = a;
      a = array_set(a, 1, 42);
      let c = change(a);
      if array_get(a, 0) != 65535 { return -1; }
      if array_get(b, 1) != 65535 { return -2; }
      if array_get(c, 0) != 42 { return -3; }
      let words: Array(u32, 0x4) = array_repeat(4, 4294967295);
      let sizes: Array(usize, 2) = array_repeat(2, 512);
      if array_get(words, 3) != 4294967295 { return -4; }
      if array_get(sizes, 1) != 512 { return -5; }
      42
    }"
  verify tool (entry "
    let a: Array(u8, 4096) = array_repeat(4096, 1);
    let i: usize = 0;
    while i < 4096 {
        a = array_set(a, i, add(array_get(a, i), 41));
        i = add(i, 1);
    }
    if array_get(a, 4095) == 42 { return 42; }
    0") (unique := true)
  verify tool (entry "
    let a: Array(i8, 2) = array_repeat(2, -128);
    let b: Array(i16, 2) = array_repeat(2, -32768);
    let c: Array(i32, 2) = array_repeat(2, -2147483648);
    let d: Array(i64, 2) = array_repeat(2, -9223372036854775808);
    let e: Array(u64, 2) = array_repeat(2, 18446744073709551615);
    if array_get(a, 1) != (-128) { return -1; }
    if array_get(b, 1) != (-32768) { return -2; }
    if array_get(c, 1) != (-2147483648) { return -3; }
    if array_get(d, 1) != (-9223372036854775808) { return -4; }
    if array_get(e, 1) != 18446744073709551615 { return -5; }
    42")
  verify tool ("struct S { a: Array(i32,3), n: i32 } impl Copy for S {} " ++ entry "
    let s = S(array_repeat(3,7), 28);
    let original = s;
    { let x: mut i32 = s.a[1] else { return -1; }; x = 14; }
    if array_get(original.a,1) != 7 { return -2; }
    let x: mut i32 = s.a[3] else { return s.n + array_get(s.a,1); };
    x")
  let start := "let a: Array(i32, 2) = array_repeat(2, 0); "
  verify tool (entry (start ++ "array_get(a, 2)")) true
  verify tool (entry (start ++ "a = array_set(a, 2, 42); 0")) true
  verify tool (entry (start ++ "let n = array_len(array_set(a, 2, 42)); 0")) true
  for (s,why) in [
      ("let a: Array(u8, 0) = array_repeat(0, 0); 0","ARRAY_LENGTH"),
      ("let a: Array(Bool, 2) = array_repeat(2, true); 0","TYPE"),
      ("let a: Array(u8, 2) = array_repeat(1, 0); 0","TYPE"),
      ("let a: Array(u8, 2) = array_repeat(2, 256); 0","OVERFLOW"),
      (start ++ "let n: u16 = 1; a = array_set(a, 0, n); 0","TYPE"),
      (start ++ "array_get(a, -1)","OVERFLOW"),
      (start ++ "let i: i32 = 0; array_get(a, i)","TYPE"),
      ("let x = heap.new(1); let y = x; let a: Array(i32, 2) = array_repeat(2, x.read()); 0","MOVED"),
      ("let a: Array(u16, 18446744073709551615) = array_repeat(18446744073709551615, 0); 0","ARRAY_LENGTH")] do
    match checkSource (entry s) with
    | .error msg => unless msg.contains why do throw (IO.userError s!"{s}\n{msg}")
    | .ok _ => throw (IO.userError s!"缺少 {why} 拒绝 {s}")
  IO.println layout
  IO.println "Fixed arrays OK: 5 results, 3 bounds failures, 9 static rejections"
