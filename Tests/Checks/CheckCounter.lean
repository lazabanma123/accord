import Accord.Interpreter
import Accord.Backend.Native

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckCounter.lean。 -/
open Accord
namespace CounterTest

-- as_overflow 让窄整数也走通用值后端。只统计实参末尾的模式，不匹配辅助函数定义。
private def compare (tool : Native.Toolchain) (name source : String) (result : Option Int)
    (safe checked : Nat) : IO Unit := do
  let p ← IO.ofExcept (checkProgram source)
  let code ← IO.ofExcept p.emitC
  let count := fun (mode : String) => (code.splitOn (", " ++ mode ++ ");")).length - 1
  let wraps := count "AC_WRAP"
  let adds := count "AC_ADD"
  unless wraps == safe && adds == checked do
    throw (IO.userError s!"{name} 预期免检/受检 {safe}/{checked}，实际 {wraps}/{adds}\n{source}")
  match p.run, result with
  | .ok r, some n => unless r.value == n do throw (IO.userError s!"{name} 解释器返回 {r.value}，预期 {n}")
  | .error e, none => unless e.contains "OVERFLOW" do throw (IO.userError s!"{name} {e}")
  | _, _ => throw (IO.userError s!"{name} 解释结果不符\n{source}")
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  let err := if result.isSome then "alloc=0 free=0" else "OVERFLOW"
  unless out.stdout.trimAscii.toString == (result.map toString).getD "" &&
      out.stderr.trimAscii.toString == err && out.exitCode == (if result.isSome then 0 else 1) do
    throw (IO.userError s!"{name} 原生结果不符 {out.exitCode} {out.stdout} {out.stderr}\n{source}")

private def increasing (ty start limit : String) (literal := false) : String :=
  "fn main = () -> i32 { let i: " ++ ty ++ " = " ++ start ++ "; " ++
  (if literal then "" else "let n: " ++ ty ++ " = " ++ limit ++ "; ") ++
  "while i < " ++ (if literal then limit else "n") ++ " { i = i + 1; } " ++
  "let r = as_overflow(i32, i); r.value }"

-- 错误地把 u8 溢出改为回绕时，下一轮返回 42，避免错误实现无限循环。
private def overflow (body : String) (test := "i < n") (start := "254") : String :=
  "fn walk = n: u8 -> i32 { let i: u8 = " ++ start ++ "; " ++
  "while " ++ test ++ " { if i == 0 { return 42; } " ++ body ++ " } " ++
  "let r = as_overflow(i32, i); r.value } fn main = () -> i32 { walk(255) }"

def test : IO Unit := do
  let tool ← Native.clang
  compare tool "字面量上界" (increasing "u8" "253" "255" true) (some 255) 1 0
  compare tool "负数跨零" (increasing "i8" "-128" "127") (some 127) 1 0
  compare tool "负数上界" (increasing "i32" "-4" "-1" true) (some (-1)) 1 0
  compare tool "零轮" (increasing "u8" "255" "255") (some 255) 1 0
  compare tool "u64 上界" (increasing "u64" "18446744073709551614" "18446744073709551615")
    (some (-1)) 1 0
  compare tool "i64 上界" (increasing "i64" "9223372036854775806" "9223372036854775807")
    (some (-1)) 1 0
  compare tool "非严格上界" (overflow "i = i + 1;" "i <= n" "255") none 0 1
  compare tool "步长为二" (overflow "i = i + 2;") none 0 1
  compare tool "非尾递增" (overflow "i = i + 1; if i == 255 { return 7; }") (some 7) 0 1
  compare tool "中途覆盖" (overflow "i = 255; i = i + 1;") none 0 1
  compare tool "条件覆盖" (overflow "if i == 254 { i = 255; } i = i + 1;") none 0 1
  compare tool "两次递增" (overflow "i = i + 1; i = i + 1;") none 0 2
  compare tool "被调过程改写" ("fn change = x: mut u8 -> () { x = 255; () } " ++
    overflow "change(i); i = i + 1;") none 0 1
  compare tool "内层写外层" (overflow
    "let again = true; while again { i = 255; again = false; } i = i + 1;") none 0 1
  -- 外层只看见一条递增指令，但内层会执行它两次。
  compare tool "一处写入执行多次" (overflow
    "let again = true; while again { if i == 255 { again = false; } i = i + 1; }") none 0 1
  compare tool "相同类型的载荷仍受检" (overflow
    "let x: u8 = 255; let y = x + 1; i = i + 1;") none 1 1
  -- 在相邻上界分别保留和省去循环体内乘二的检查。
  for (bound, checked) in [("128",false),("129",true)] do
    let code := (increasing "u8" "127" bound true).replace "i = i + 1;" "let twice = i * 2; i = i + 1;"
    let p ← IO.ofExcept (checkProgram code)
    let c ← IO.ofExcept p.emitC
    unless c.contains " = ac_int_mul(" == checked do throw (IO.userError "计数器范围未传播到乘法")
    compare tool "乘二" code (if checked then none else some 128) 1 0
  IO.println "Counter OK: signed and unsigned limits, strict test, step, writes, calls and nesting"

end CounterTest

def main : IO Unit := CounterTest.test
