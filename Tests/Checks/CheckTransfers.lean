import Accord.Interpreter
import Accord.Backend.Native

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckTransfers.lean [--msvc]。 -/
open Accord

namespace TransferGuards
open Accord.C11.Transfer

-- 两个输出指向同一物理槽时，只有最后一个可取走值。r 槽和参数不能取。
#guard ((schedule (· > 1) [(2,.i32), (1,.i32), (2,.i32), (3,.storage)]).2.map
  (·.take)) == [false, false, true, false]
#guard exits (.seq (.block []) (.exit .returned))
#guard exits (.seq (.block [.port (.free 0)]) (.exit .returned))
#guard !exits (.seq (.block [.port (.free 0), .mem (.free 3) "x"]) (.exit .returned))
#guard !exits (.seq (.block [.get 2, .set 1]) (.exit .returned))
#guard !exits (.exit .again)
#guard !finalFields [.push 0, .ret, .get 2]
#guard finalFields [.push 0, .ret]
end TransferGuards

-- 五字段记录由引用计数管理。第二次调用覆盖结果暂存区，第一次的值仍要可用。
private def row := r#"
import std.core.result;

struct Row { a: i32, b: i32, c: i32, d: i32, e: i32 }
impl Copy for Row {}
fn choose = (n: i32, ok: Bool) -> Result(Row, i32) {
    if ok {
        let r = Row(1, 2, 3, 4, n);
        return Ok(r);
    }
    return Err(7);
}
fn main = () -> i32 {
    let result = choose(35, true);
    match result {
        Ok(r) => {
            let failed = choose(99, false);
            match failed {
                Ok(_) => { return -2; }
                Err(e) => { return r.e + e; }
            }
        }
        Err(_) => { return -1; }
    }
}
"#

-- 参数和返回值在函数退出后都要存活。调用者覆盖写回参数时不能破坏快照。
private def writeback := r#"
import std.core.result;
struct Row { a: i32, b: i32, c: i32, d: i32, e: i32 }
impl Copy for Row {}
fn adjust = r: mut Row -> Result(Row, i32) {
    r.e = r.e + 1;
    return Ok(r);
}
fn main = () -> i32 {
    let x = Row(1, 2, 3, 4, 20);
    let answer = adjust(x);
    match answer {
        Ok(saved) => {
            if x.e != 21 { return -2; }
            x.e = x.e + 1;
            return saved.e + x.e - 1;
        }
        Err(_) => { return -1; }
    }
}
"#

-- Owned 走独立资源端口，交出 ac_cell 的责任。
private def owned := r#"
import std.core.result;
fn make = n: i32 -> Result(Owned(i32), i32) {
    let value = heap.new(n);
    return Ok(value);
}
fn main = () -> i32 {
    let x = make(42);
    match x {
        Ok(v) => { return v.read(); }
        Err(_) => { return -1; }
    }
}
"#

private def check (tool : Native.Toolchain) (src : String) (slots : Nat) : IO String := do
  let p ← IO.ofExcept (checkProgram src)
  let reference ← IO.ofExcept p.run
  unless reference.value == 42 do throw (IO.userError s!"Lean: {reference.value}")
  let code ← IO.ofExcept p.emitC
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii == "42" &&
      out.stderr.trimAscii.toString == s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"C11: exit={out.exitCode} {out.stdout}{out.stderr}")
  -- 只检查产生 Result 的过程及其第一个出口，不依赖函数和局部槽的编号。
  let [_,body] := code.splitOn "ac_slot *result) {"
    | throw (IO.userError "找不到唯一的 Result 过程")
  let first :: _ :: _ := body.splitOn "goto ac_done;"
    | throw (IO.userError "找不到成功出口")
  return first

private def moved (body : String) : Bool := Id.run do
  let [_,tail] := body.splitOn "result[1] = (ac_slot){.v = v" | return false
  let id := (tail.takeWhile Char.isDigit).toString
  return !id.isEmpty && tail.startsWith (id ++ "};") &&
    tail.contains ("v" ++ id ++ " = (ac_value){0};")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => Native.clang
    | ["--msvc"] => pure Native.Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckTransfers.lean [--msvc]")
  let ok ← check tool row 0
  let update ← check tool writeback 0
  let cleanup ← check tool (row.replace "let r = Row(1, 2, 3, 4, n);"
    "let hold = heap.new(n); let r = Row(1, 2, 3, 4, hold.read());") 1
  let resource ← check tool owned 1
  let [before,_] := ok.splitOn "result[0] = " | throw (IO.userError "找不到 Result 标记")
  unless before.contains "ac_pack(5," && !(before.contains " = ac_copy(v") && moved ok do
    throw (IO.userError "普通局部记录应消除自赋，直接交出值并清空原槽")
  unless update.contains " = ac_copy(v1);" && moved update do
    throw (IO.userError "写回参数必须先复制到独立的结果槽")
  unless cleanup.contains "result[1] = (ac_slot){.v = ac_copy(v" &&
      cleanup.contains "ac_free(" && !moved cleanup do
    throw (IO.userError "出口还有资源清理，必须保留原收集路径")
  unless resource.contains "result[1] = (ac_slot){.r = r" do
    throw (IO.userError "Owned 必须沿资源端口交接")
  IO.println "Transfers OK: Result, compacted self-assignment, writeback, cleanup and Owned"
