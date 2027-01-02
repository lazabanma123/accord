import Accord.Interpreter
import Accord.Backend.Native

/-! 对照解释和原生执行。递归用例使用默认链接选项，防止增大预留栈掩盖回归。 -/
open Accord

private def compare (tool : Native.Toolchain) (src : String) (expected : Int) (slots : Nat) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let reference ← IO.ofExcept p.run
  unless reference.value == expected do
    throw (IO.userError s!"解释器返回 {reference.value}，预期 {expected}")
  let code ← IO.ofExcept p.emitC
  IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    let out ← IO.Process.output {cmd := exe.toString}
    unless out.exitCode == 0 && out.stdout.trimAscii.toString == toString expected &&
        out.stderr.trimAscii.toString == s!"alloc={slots} free={slots}" do
      throw (IO.userError s!"C11 预期 {expected}，实际退出 {out.exitCode}，{out.stdout}{out.stderr}")

-- 每次迭代先读后写。末尾的 term 不能占用下轮仍需读取的 i、p、total。
-- 调用左侧的 p 是写回前的快照，saved 在写回后仍可用。
private def backedge := "
  struct Pair { n: i32, step: i32 }
  impl Copy for Pair {}
  fn advance = p: mut Pair -> i32 { p.n = p.n + p.step; p.n }
  fn combine = (p: Pair, y: i32) -> i32 { p.n + y }
  fn main = () -> i32 {
    let p = Pair(7, 1);
    let i = 0;
    let total = 0;
    while i < 4 {
      i = i + 1;
      let saved = p;
      let term = combine(p, advance(p));
      if term != saved.n + p.n { return -1; }
      if i == 2 { continue; }
      total = total + term;
      if i == 3 { break; }
    }
    total + p.n - 2
  }"

def main (args : List String) : IO Unit := do
  let tool ← if args == ["--msvc"] then pure Native.Toolchain.msvc else Native.clang
  compare tool backedge 42 0
  let route ← IO.FS.readFile "Tests/fixtures/scope-transfer.ac"
  compare tool route 42 3
  let reborrow ← IO.FS.readFile "Tests/fixtures/reborrow.ac"
  compare tool reborrow 42 2
  let render ← IO.FS.readFile "Tests/fixtures/frames-render.ac"
  compare tool render 194 3
  -- 在相同的递归路径中提前返回 Err，仍须释放三份缓冲区。
  compare tool (render.replace "depth > 96" "depth > 95") (-2) 3
  IO.println "Frames OK: scope transfer, loop writeback, nested shared arguments, 96 nested lists, early error and cleanup"
