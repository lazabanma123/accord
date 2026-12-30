import Accord.Interpreter
import Accord.Backend.Native
import Accord.Optimization.C11LoopGrowth

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckLoopGrowth.lean。 -/
open Accord
namespace LoopGrowthTest

open Accord.C11.Growth

def max64: Nat := 2^64 - 1
#guard threshold 255 0 3 == some 255
#guard threshold 255 1000 0 == some 255
#guard threshold 255 85 3 == some 0
#guard threshold 255 86 3 == none
#guard threshold max64 max64 2 == none
#guard covers 255 3 5 240
#guard !covers 255 3 5 241
#guard coversAll 255 3 5 [0,239,240]
#guard !coversAll 255 3 5 [0,240,241]
#guard step 255 5 false 250 == some 255
#guard step 255 5 false 251 == none
#guard step 255 5 true 251 == some 0
#guard step max64 1 false max64 == none
def outcome (r : Except Nat Nat) : Bool × Nat := match r with
  | .ok x => (true, x)
  | .error x => (false, x)
def sample (xs : List Nat) (x : Nat) (steps : List Bool) :=
  outcome (run 255 5 (coversAll 255 3 5 xs) steps x)
#guard sample [240] 240 [true, true, true] == (true, 255)
#guard sample [240] 240 [true, false, true] == (true, 250)
#guard sample [241] 241 [false, false, false] == (true, 241)
#guard sample [241] 241 [true, true, false] == (true, 251)
#guard sample [241] 241 [true, true, true] == (false, 251)
#guard sample [240,241] 240 [true, true, true] == (true, 255)
#guard coversAll max64 32768 1 (List.range 2048)

example : Rounds 3 1 2 := .next (by decide) (.next (by decide) (.stop 3))
example : Rounds 3 1 1 := .next (by decide) (.stop 2)

private def src := r#"
import std.collections.vec;

fn scan = limit: usize -> Result(i32, AllocError) {
    let xs = Vec.try_new(u8, 2).try!();
    let a = vec.try_push(xs, 7).try!();
    let b = vec.try_push(xs, 249).try!();
    let i: usize = 0;
    let pass = 0;
    while pass < 3 {
        i = 0;
        while i < limit {
            let found = vec.get(xs, i);
            match found {
                Some(x) => {
                    let next = x + 2;
                    if vec.set(xs, i, next) == false { return Ok(1); }
                }
                None => { return Ok(9); }
            }
            i = i + 1;
        }
        pass = pass + 1;
    }
    let last = vec.pop(xs);
    match last {
        Some(x) => { let n = as_overflow(i32, x); return Ok(n.value); }
        None => { return Ok(0); }
    }
}

fn main = () -> i32 {
    let result = scan(2);
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
"#

-- 只给测试副本插桩。输出入口预检次数、每轮的选择、每次实际写入（含初值）。
private def trace (code : String) : String := String.intercalate "\n" <|
  (code.splitOn "\n").map fun line =>
    if line.contains "static inline void ac_array_write(" then
      line ++ "\nfprintf(stderr, \"%u \", (unsigned)bits);"
    else if line.contains "ac_dense_view v = ac_dense_prepare(p, stride, alignment);" then
      "fprintf(stderr, \"probe \");\n" ++ line
    else if line.contains "_growth && ac_dense_covers(" then
      "fprintf(stderr, \"pass \");\n" ++ line ++ "\nfprintf(stderr, \"fast \");"
    else line

private def compare (tool : Native.Toolchain) (source : String) (answer : Option Int)
    (events : String) : IO Unit := do
  let p ← IO.ofExcept (checkProgram source)
  let c ← IO.ofExcept p.emitC
  unless (c.splitOn "_growth && ac_dense_covers(").length == 2 &&
      (c.splitOn ", 8, 0, AC_WRAP);").length == 2 do
    throw (IO.userError s!"应只特化一处加法\n{source}")
  match p.run, answer with
  | .ok r, some n => unless r.value == n do throw (IO.userError s!"解释器返回 {r.value}")
  | .error e, none => unless e.contains "OVERFLOW" do throw (IO.userError e)
  | _, _ => throw (IO.userError s!"解释器执行路径不符\n{source}")
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir (trace c) (audit := true)
    IO.Process.output {cmd := exe.toString}
  let expected := events ++ (if answer.isSome then "alloc=1 free=1" else "OVERFLOW")
  unless out.stdout.trimAscii.toString == (answer.map toString).getD "" &&
      out.stderr.trimAscii.toString == expected &&
      out.exitCode == (if answer.isSome then 0 else 1) do
    throw (IO.userError s!"期望 {answer} {expected}，实际 {out.exitCode} {out.stdout} {out.stderr}")

private def unchanged (source : String) : IO Unit := do
  let p ← IO.ofExcept (checkProgram source)
  let c ← IO.ofExcept p.emitC
  if c.contains "ac_dense_growth(" then throw (IO.userError s!"不应放行增长特化\n{source}")

-- 只在 IR 副本里改变访问器，保留原名称、签名、布局和调用端。
-- getter 改为返回下标，setter 改为写入下标。旧的边界特化仍合法。
private def alter : Code → Code
  | .block xs => .block (xs.map fun op => match op with
      | .gather [tag, (_,ty), empty] => .gather [tag, (3,ty), empty]
      | .elements (.set 1 3 4) l => .elements (.set 1 3 3) l
      | _ => op)
  | .seq a b => .seq (alter a) (alter b)
  | .branch a b => .branch (alter a) (alter b)
  | other => other

private def altered (p : Executable) (name : String) : IO Unit := do
  let ps := p.code.items.map fun proc =>
    if proc.name.startsWith name then {proc with code := alter proc.code} else proc
  let c ← IO.ofExcept (C11.emit ps)
  unless c.contains "if (AC_DENSE_LIKELY(ac_dense_covers(" && !c.contains "ac_dense_growth(" do
    throw (IO.userError s!"{name} 的数据来源已变，不能沿用原来的增量")

def test : IO Unit := do
  let tool ← Native.clang
  let over := src.replace "xs, 249" "xs, 250"
  compare tool src (some 255) "7 249 probe pass fast 9 251 pass fast 11 253 pass fast 13 255 "
  -- 末项刚超过阈值。必须完成此前五次写入才报错。
  compare tool over none "7 250 probe pass 9 252 pass 11 254 pass 13 "
  compare tool (over.replace "scan(2)" "scan(1)") (some 250)
    "7 250 probe pass fast 9 pass fast 11 pass fast 13 "
  compare tool (over.replace "scan(2)" "scan(3)") (some 9) "7 250 probe pass 9 252 "
  compare tool (over.replace "scan(2)" "scan(0)") (some 250) "7 250 "
  compare tool (over.replace "pass = 0" "pass = 3") (some 250) "7 250 "
  compare tool (over.replace "pass = 0" "pass = 1") (some 254) "7 250 probe pass 9 252 pass 11 254 "
  compare tool (src.replace "pass = 0" "pass = 0 - 1") none
    "7 249 pass 9 251 pass 11 253 pass 13 255 pass 15 "
  -- 计数被修改、读写错位、额外写入、符号或增量不合要求时保留原检查。
  unchanged (src.replace "i = i + 1;" "pass = 0; i = i + 1;")
  unchanged (src.replace "set(xs, i, next)" "set(xs, i + 1, next)")
  unchanged (src.replace "let next =" "if vec.set(xs, i, x) == false { return Ok(1); } let next =")
  unchanged (src.replace "set(xs, i, next)" "set(xs, i, x)")
  unchanged (src.replace "x + 2" "x + x")
  unchanged (src.replace "pass < 3" "pass < 128")
  unchanged ((src.replace "new(u8," "new(i32,").replace "xs, 249" "xs, 42")
  unchanged (← IO.FS.readFile "bench/Cells.ac")
  let p ← IO.ofExcept (checkProgram (← IO.FS.readFile "bench/IntegerScan.ac"))
  let c ← IO.ofExcept p.emitC
  let [_,afterProbe] := c.splitOn "_growth && ac_dense_covers("
    | throw (IO.userError "IntegerScan 缺少唯一的增长预检")
  -- 只检查此处以后的扫描与求和。忽略更早的初始化以及后续的库函数体。
  let scan := (afterProbe.splitOn "ac_done:").head!
  unless (scan.splitOn ", 64, 0, AC_WRAP);").length == 6 &&
      (scan.splitOn ", 64, 0, AC_ADD);").length == 4 do
    throw (IO.userError "IntegerScan 应保留慢版元素与两版求和检查，元素快版和四处下标递增可以省去检查")
  altered p "vec.get["
  altered p "vec.set["
  IO.println "Loop growth OK: thresholds, first error, prefix, negative start, writeback, Cells and IntegerScan"

end LoopGrowthTest

def main : IO Unit := LoopGrowthTest.test
