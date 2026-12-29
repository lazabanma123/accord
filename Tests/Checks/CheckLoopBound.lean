import Accord.Interpreter
import Accord.Backend.Native
import Accord.Optimization.C11LoopBound
import Accord.Optimization.C11ResultSlot

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckLoopBound.lean。 -/
open Accord
namespace LoopBoundTest

open Accord.C11.Bound Accord.C11.DenseLayout

def h : Header := ⟨0, 8, 128, 4, 32⟩
def exampleView : View := ⟨some h, 32, 8, 4⟩
def result (v : View) (limit i : Nat) (fail := false) :=
  match dispatch v limit i (fun offset => if fail then .error "OVERFLOW" else .ok offset) with
  | .ok (some n) => toString n
  | .ok none => "MISS"
  | .error e => e

#guard eligible exampleView 4
#guard !eligible exampleView 5
#guard !eligible {exampleView with logicalLen := 3} 4
#guard !eligible {exampleView with header := some {h with length := 3}} 4
#guard !eligible {exampleView with header := none} 4
#guard !eligible {exampleView with stride := 0} 4
#guard result exampleView 4 3 == "96"
#guard result exampleView 4 2 true == "OVERFLOW"
#guard result {exampleView with logicalLen := 3} 4 2 == "64"
#guard result {exampleView with header := none, logicalLen := 3} 4 3 == "MISS"
#guard result {exampleView with header := none} 4 3 == "RESOURCE"
#guard result {exampleView with header := some {h with length := 3}} 4 3 == "BOUNDS"
#guard result {exampleView with header := some {h with cursor := 1, length := 3}} 4 3 == "BUFFER"
#guard result {exampleView with header := some {h with denseStride := 1, length := 3}} 4 3 == "BOUNDS"
#guard result {exampleView with header := none} 4 3 true == "RESOURCE"
#guard result {exampleView with logicalLen := 3} 4 2 true == "OVERFLOW"
#guard result {exampleView with stride := 0} 4 3 == "BUFFER"

namespace Slots
open Accord.C11.ResultSlot

def mixed : Fields := [(0, .bool), (1, .ownedI32)]
#guard layoutOK mixed (.gather [(7, .bool), (8, .ownedI32)])
#guard !layoutOK mixed (.gather [(7, .ownedI32), (8, .bool)])
#guard !layoutOK mixed (.gather [(7, .bool), (8, .cell .bool)])

def fieldsA : Fields := [(0, .bool), (1, .bool)]
def fieldsB : Fields := [(4, .bool), (4, .bool)]
def one : Code := .block [.gather fieldsA,.push 0,.ret]
def other : Code := .block [.gather fieldsB,.push 0,.ret]
def early : Code := .seq one (.seq (.block [.port (.read 1)]) (.exit .returned))
def both : Code := .seq (.branch early (.block [])) other
#guard complete one
#guard complete early
#guard complete both
#guard both.allOps (layoutOK fieldsA)
#guard !both.allOps (layoutOK [(0, .bool)])
#guard complete (.seq early one)
#guard !complete (.seq one other)
#guard !complete (.branch one (.block []))
#guard !complete (.seq (.branch one (.block [])) other)
#guard !complete (.seq (.exit .returned) one)
#guard !complete (.seq (.block [.push 0,.ret]) (.exit .returned))
#guard !complete (.seq one (.exit .stop))
#guard !complete (.seq one (.loop [] one))
#guard !complete (.seq early (.loop [] one))
#guard !complete (.seq (.block [.function "foreign"]) one)
#guard resultAt (·.1) [.gather fieldsA] 1 77 == 1
#guard resultAt (·.1) [.gather fieldsB] 1 98 == 4
#guard resultAt (·.1) [.gather fieldsB] 2 98 == 98

end Slots

private def src := r#"
import std.collections.vec;

fn scan = limit: usize -> Result(i32, AllocError) {
    let xs = vec.try_new(i32, 2).try!();
    let a = vec.try_push(xs, 7).try!();
    let b = vec.try_push(xs, 41).try!();
    let i: usize = 0;
    let extra = 0;
    while i < limit {
        let found = vec.get(xs, i);
        match found {
            Some(x) => { let next = x + 1; if vec.set(xs, i, next) == false { return Ok(1); } }
            None => { extra = 100; }
        }
        i = i + 1;
    }
    let last = vec.pop(xs);
    match last { Some(x) => { return Ok(x + extra); } None => { return Ok(2); } }
}

fn main = () -> i32 {
    let result = scan(2);
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
"#

-- 在生成 C 副本中记录是否进入守卫和快循环，区分“未特化”和“守卫回退”。
private def tracePath (code : String) : String := String.intercalate "\n" <|
  (code.splitOn "\n").map fun line =>
    if line.contains "if (AC_DENSE_LIKELY(ac_dense_covers(" then
      "fprintf(stderr, \"guard \");\n" ++ line ++ "\nfprintf(stderr, \"fast \");"
    else line

private def run (tool : Native.Toolchain) (code : String) (answer error : String) : IO Unit := do
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir (tracePath code) (audit := true)
    IO.Process.output {cmd := exe.toString}
  unless out.stdout.trimAscii.toString == answer && out.stderr.trimAscii.toString == error &&
      out.exitCode == (if answer.isEmpty then 1 else 0) do
    throw (IO.userError s!"期望 {answer} {error}，实际 {out.exitCode} {out.stdout} {out.stderr}")

-- 直接探测生成的 C 辅助函数。带 number 标记也必须保留布局和记录字段。
private def probe := r#"
    ac_value k = ac_num(UINT64_MAX, 1);
    ac_value n = ac_dense_index(k);
    if (!ac_plain_number(n) || n.bits != UINT64_MAX || n.neg != 1) ac_fail("INDEX");
    k.alignment = 16;
    if (ac_dense_index(k).alignment != 16) ac_fail("LAYOUT");
    k.alignment = 0;
    k.cursor = 42;
    if (ac_dense_index(k).cursor != 42) ac_fail("CURSOR");
    k.cursor = 0;
    k.record = ac_record_new(0).record;
    if (ac_dense_index(k).record != k.record) ac_fail("RECORD");
    ac_drop(k);
    k = ac_num(UINT64_MAX, 1);
    k.small_count = 4;
    k.fourth = 1024;
    if (ac_dense_index(k).fourth != 1024) ac_fail("PACK");
"#

private def checkSlots (c : String) : IO Unit := do
  let lines := c.splitOn "\n"
  unless lines.any (fun l => l.contains "ac_bound_fn" && l.contains "_result);") &&
      lines.any (fun l => l.contains "ac_view_fn" && l.contains "ac_dense_index(" &&
        l.contains "ac_scratch);") do
    throw (IO.userError "快版应调用独立的结果槽，回退应保留下标和共享暂存区")

private def compare (tool : Native.Toolchain) (source : String) (answer : Int)
    (path : String) (specialized := true) : IO String := do
  let p ← IO.ofExcept (checkProgram source)
  let c ← IO.ofExcept p.emitC
  let .ok r := p.run | throw (IO.userError "解释失败")
  unless r.value == answer && (c.contains "if (AC_DENSE_LIKELY(ac_dense_covers(") == specialized &&
      (c.contains "ac_bound_fn") == specialized do
    throw (IO.userError s!"结果 {r.value} 或特化选择错误\n{source}")
  run tool c (toString answer) (path ++ "alloc=1 free=1")
  return c

def test : IO Unit := do
  let tool ← Native.clang
  let fast ← compare tool src 42 "guard fast "
  checkSlots fast
  let entry := "int main(void) {"
  unless fast.contains entry do throw (IO.userError "未找到 C 入口")
  run tool (fast.replace entry (entry ++ probe)) "42" "guard fast alloc=1 free=1"
  discard (compare tool (src.replace "scan(2)" "scan(1)") 41 "guard fast ")
  discard (compare tool (src.replace "scan(2)" "scan(0)") 41 "")
  -- 前两次已写入 8、42，第三次应返回 None。不能在入口报错或截短循环。
  discard (compare tool (src.replace "scan(2)" "scan(3)") 142 "guard ")
  discard (compare tool (src.replace "let i: usize = 0" "let i: usize = 1") 42 "guard fast ")
  let plain ← compare tool (src.replace "get(xs, i)" "get(xs, i + 1)") 141 "" false
  if plain.contains "_result);" || plain.contains "ac_dense_index(" then
    throw (IO.userError "未分流的调用意外改变了结果槽或下标")
  discard (compare tool (src.replace "set(xs, i," "set(xs, i + 1,") 1 "" false)
  discard (compare tool (src.replace "if vec.set" "i = i + 1; if vec.set") 8 "" false)
  discard (compare tool (src.replace "i < limit" "i <= limit") 142 "" false)
  -- 正常库接口不能构造这些头部。只改写测试副本，确保守卫失败后保留原错误。
  run tool (fast.replace "view.length = p->length;" "view.length = 1;") "" "guard BOUNDS"
  run tool (fast.replace "view.mismatch = p->dense_stride != stride;" "view.mismatch = 1;")
    "" "guard BUFFER"
  run tool (fast.replace "view.length = p->length;" "view.missing = 1;")
    "" "guard RESOURCE"
  let overflow ← IO.ofExcept (checkProgram (src.replace "xs, 7" "xs, 2147483647"))
  let .error e := overflow.run | throw (IO.userError "解释器漏报溢出")
  unless e.contains "OVERFLOW" do throw (IO.userError e)
  run tool (← IO.ofExcept overflow.emitC) "" "guard fast OVERFLOW"
  let p ← IO.ofExcept (checkProgram (← IO.FS.readFile "bench/Cells.ac"))
  let c ← IO.ofExcept p.emitC
  checkSlots c
  unless (c.splitOn "if (AC_DENSE_LIKELY(").length == 2 &&
      (c.splitOn "_record && ac_dense_covers(").length == 2 &&
      (c.splitOn " = view.items + ").length == 3 &&
      (c.splitOn " = ac_dense_view_at(").length == 3 do
    throw (IO.userError "Cells 应在循环外判断一次，快慢两版各有一读一写")
  IO.println "Loop bounds OK: result slots, index preservation, fast, fallback, zero, index mutation, first errors and Cells"

end LoopBoundTest

def main : IO Unit := LoopBoundTest.test
