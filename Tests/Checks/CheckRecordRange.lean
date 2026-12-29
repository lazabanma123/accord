import Accord.Interpreter
import Accord.Backend.Native

/-! 在仓库根目录下执行 lake env lean --run Tests/Checks/CheckRecordRange.lean。 -/
open Accord
namespace RecordRangeTest

private def src := r#"
import std.collections.vec;

struct Pair { a: u8, b: u8 }
impl Copy for Pair {}

fn scan = limit: usize -> Result(i32, AllocError) {
    let xs = vec.try_new(Pair, 2).try!();
    let first = Pair(2, 2);
    let second = Pair(245, 246);
    let n = vec.try_push(xs, first).try!();
    let m = vec.try_push(xs, second).try!();
    let total: u8 = 0;
    let pass = 0;
    let i: usize = 0;
    while pass < 3 {
        i = 0;
        while i < limit {
            let found = vec.get(xs, i);
            match found {
                Some(c) => {
                    let width = c.b - c.a;
                    let next = Pair(c.b, c.b + 1 + c.a % 3);
                    if vec.set(xs, i, next) == false { return Ok(1); }
                    total = total + width;
                }
                None => { return Ok(9); }
            }
            i = i + 1;
        }
        pass = pass + 1;
    }
    let result = as_overflow(i32, total);
    Ok(result.value)
}

fn main = () -> i32 {
    let result = scan(2);
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
"#

-- 只统计调用点。头文件内的辅助函数声明不代表扫描命中了特化。
private def probe (line : String) : Bool :=
  line.contains "ac_dense_pair(" && !line.contains "static inline"

private def guardText := "_record && ac_dense_covers("

-- 仅插桩测试副本。记录实际执行的预检、每轮的分支、首次失败前写完的所有字段。
private def trace (code : String) : String := String.intercalate "\n" <|
  (code.splitOn "\n").map fun line =>
    if line.contains "static inline void ac_array_write(" then
      line ++ "\nfprintf(stderr, \"%u \", (unsigned)bits);"
    else if probe line then
      line.replace "ac_dense_pair(" "(fprintf(stderr, \"probe \"), ac_dense_pair)("
    else if line.contains guardText then
      "fprintf(stderr, \"pass \");\n" ++ line ++ "\nfprintf(stderr, \"fast \");"
    else line

private def checkShape (code : String) (expected : Bool) : IO Unit := do
  let lines := code.splitOn "\n"
  let count := fun (marker : String) => (lines.filter (·.contains marker)).length
  let calls := (lines.filter probe).length
  if expected then
    unless calls == 1 && count guardText == 1 && count ", 8, 0, AC_WRAP);" == 2 &&
        lines.any (fun line => line.contains "ac_int_wrap(" && line.contains ".bits - ") &&
        count ", 8, 0, AC_ADD);" == 4 && count " = ac_int_sub(" == 1 do
      throw (IO.userError "应只特化一处宽度减法和两处字段加法，保留两版累加及慢版检查")
  else if calls != 0 || count guardText != 0 then
    throw (IO.userError "不符合字段递推关系的循环不应预检或启用记录快路")

private def compare (tool : Native.Toolchain) (source : String) (answer : Option Int)
    (events : String) : IO Unit := do
  let p ← IO.ofExcept (checkProgram source)
  let code ← IO.ofExcept p.emitC
  checkShape code true
  match p.run, answer with
  | .ok r, some n => unless r.value == n do throw (IO.userError s!"解释器返回 {r.value}，预期 {n}")
  | .error e, none => unless e.contains "OVERFLOW" do throw (IO.userError e)
  | _, _ => throw (IO.userError s!"解释器执行路径不符\n{source}")
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir (trace code) (audit := true)
    IO.Process.output {cmd := exe.toString}
  let expected := events ++ (if answer.isSome then "alloc=1 free=1" else "OVERFLOW")
  unless out.stdout.trimAscii.toString == (answer.map toString).getD "" &&
      out.stderr.trimAscii.toString == expected &&
      out.exitCode == (if answer.isSome then 0 else 1) do
    throw (IO.userError s!"预期 {answer} {expected}，实际 {out.exitCode} {out.stdout} {out.stderr}\n{source}")

private def unchanged (old fresh : String) : IO Unit := do
  let source := src.replace old fresh
  if source == src then throw (IO.userError s!"未生成反例 {old}")
  let p ← IO.ofExcept (checkProgram source)
  checkShape (← IO.ofExcept p.emitC) false

def test : IO Unit := do
  let tool ← Native.clang
  let seed := "2 2 245 246 "
  let over := src.replace "Pair(245, 246)" "Pair(248, 250)"
  -- 首项宽度 0，末项正好满足 246 = 255 - 3 × 3。
  compare tool src (some 11) (seed ++
    "probe pass fast 2 5 246 249 pass fast 5 8 249 250 pass fast 8 11 250 251 ")
  -- 即使预算充分，total 的加法仍须在实际写回后报错。
  compare tool (src.replace "total: u8 = 0" "total: u8 = 255") none
    (seed ++ "probe pass fast 2 5 246 249 ")
  -- 第二条记录的宽度恰好为 3、超过 3 或出现负差。
  compare tool (src.replace "Pair(245, 246)" "Pair(243, 246)") (some 11)
    "2 2 243 246 probe pass fast 2 5 246 247 pass fast 5 8 247 248 pass fast 8 11 248 250 "
  compare tool (src.replace "Pair(245, 246)" "Pair(240, 245)") (some 15)
    "2 2 240 245 probe pass 2 5 245 246 pass 5 8 246 249 pass 8 11 249 250 "
  compare tool (src.replace "Pair(245, 246)" "Pair(8, 7)") none
    "2 2 8 7 probe pass 2 5 "
  -- 上限仅超 1，实际运算仍可成功。预算不足只决定走哪条路径。
  compare tool (src.replace "Pair(245, 246)" "Pair(244, 247)") (some 13)
    "2 2 244 247 probe pass 2 5 247 249 pass 5 8 249 251 pass 8 11 251 252 "
  -- 末项超过预算，不应在预检时报错。前五次成功写入必须仍可见。
  compare tool over none "2 2 248 250 probe pass 2 5 250 253 pass 5 8 253 255 pass 8 11 "
  compare tool (over.replace "scan(2)" "scan(1)") (some 6)
    "2 2 248 250 probe pass fast 2 5 pass fast 5 8 pass fast 8 11 "
  compare tool (over.replace "scan(2)" "scan(3)") (some 9)
    "2 2 248 250 probe pass 2 5 250 253 "
  compare tool (over.replace "scan(2)" "scan(0)") (some 0) "2 2 248 250 "
  compare tool (src.replace "pass = 0" "pass = 3") (some 0) seed
  compare tool (src.replace "pass = 0" "pass = 1") (some 7)
    (seed ++ "probe pass fast 2 5 246 249 pass fast 5 8 249 250 ")
  compare tool (src.replace "pass = 0" "pass = 0 - 1") (some 15)
    (seed ++ "pass 2 5 246 249 pass 5 8 249 250 pass 8 11 250 251 pass 11 14 251 253 ")
  -- 相同接口和布局不能代替字段、下标和写回来源的检查。
  unchanged "Pair(c.b, " "Pair(c.a, "
  unchanged "c.b + 1" "c.a + 1"
  unchanged "set(xs, i, next)" "set(xs, i, c)"
  unchanged "set(xs, i, next)" "set(xs, i + 1, next)"
  unchanged "let next =" "if vec.set(xs, i, c) == false { return Ok(2); } let next ="
  unchanged "pass < 3" "pass < 86"
  IO.println "Record range OK: feedback, prefix, zero trips, fallback, first error and provenance"

end RecordRangeTest

def main : IO Unit := RecordRangeTest.test
