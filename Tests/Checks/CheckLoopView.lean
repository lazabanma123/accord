import Accord.Interpreter
import Accord.Backend.Native
import Accord.Optimization.C11LoopView

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckLoopView.lean。 -/
open Accord
namespace ViewTest

open Accord.C11.DenseLayout

def good : Header := ⟨0, 8, 128, 4, 32⟩
def check (p : Option Header) (i : Index) (stride := 32) : String :=
  match (prepare p stride 8).lookup i with
  | .error e => e
  | .ok offset => toString offset
#guard check none ⟨4,false⟩ == "BUFFER"
#guard check good ⟨1,false⟩ 0 == "BUFFER"
#guard check (some {good with cursor := 1}) ⟨4,false⟩ == "BUFFER"
#guard check (some {good with alignment := 4}) ⟨4,false⟩ == "BUFFER"
#guard check (some {good with bytes := 127}) ⟨4,false⟩ == "BUFFER"
#guard check (some {good with denseStride := 1}) ⟨4,false⟩ == "BOUNDS"
#guard check (some {good with denseStride := 1}) ⟨2,true⟩ == "BOUNDS"
#guard check (some {good with denseStride := 1}) ⟨2,false⟩ == "BUFFER"
#guard check good ⟨4,false⟩ == "BOUNDS"
#guard check good ⟨3,false⟩ == "96"

abbrev Data := Nat × List Nat
def idx (s : Data) : Index := ⟨s.1,false⟩
def step (s : Data) (i : Nat) : Except String Data := .ok (s.1+1, i :: s.2)
def repeatCheck (p : Option Header) (n : Nat) :=
  run (fun _ => (prepare p 32 8).lookup) idx step n (0, [])
#guard repeatCheck none 0 == ((0, []), none)
#guard repeatCheck good 4 == ((4, [96,64,32,0]), none)
#guard repeatCheck good 8 == ((4, [96,64,32,0]), some "BOUNDS")
#guard run (fun _ => (prepare good 32 8).lookup) idx
  (fun s i => if i = 64 then .error "OVERFLOW" else step s i) 9 (0, []) ==
  ((2, [32,0]), some "OVERFLOW")
-- 缩短 length 后继续复用旧判定会误放行。
def shrink (s : Data) : Option Header := some {good with length := if s.1 = 0 then 4 else 1}
#guard run (fun s => original (shrink s) 32 8) idx step 2 (0, []) ==
  ((1,[0]), some "BOUNDS")
#guard repeatCheck (shrink (0, [])) 2 == ((2,[32,0]), none)

-- 同一名称与端口不足以证明稳定。必须检查被调过程的所有分支。
private def block (size : Nat) : Code :=
  .block [.mem (.read 1) "read",
    .elements (.get 1 2 3) {size, alignment := 4, elements := .scalar true}, .drop]

private def eligible (callee : Code) (tail : Code := .block []) : Bool :=
  let p : Procedure := {
    name := "f", modes := [.shared], arity := 1, widths := [1]
    output := none, code := callee, warnings := #[] }
  let call := Op.invoke {text := "f", line := 1, col := 1} [(.shared, 2)] none none []
  (C11.LoopView.certify #[p] [.push 1] (.seq (.block [call]) tail)).isSome

#guard eligible (block 4)
#guard !(eligible (.branch (block 4) (block 8)))
#guard !(eligible (.branch (block 4) (.block [.mem (.free 1) "free"])))
#guard !(eligible (block 4) (.block [.mem (.move 2 3) "move"]))
#guard !(eligible (block 4) (.block [.mem (.free 2) "free"]))
#guard eligible (block 4) (.seq (.block [.mem (.free 2) "free"]) (.exit .returned))

private def src := r#"
import std.collections.vec;

fn test = () -> Result(i32, AllocError) {
    let xs = Vec.try_new(i32, 1).try!();
    let n = vec.try_push(xs, 40).try!();
    let i: usize = 0;
    while i < 2 {
        let found = vec.get(xs, 0);
        match found {
            Some(x) => {
                if vec.set(xs, 0, x + 1) == false { return Ok(1); }
            }
            None => { return Ok(2); }
        }
        i = i + 1;
    }
    let last = vec.pop(xs);
    match last { Some(x) => { return Ok(x); } None => { return Ok(3); } }
}

fn main = () -> i32 {
    let result = test();
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
"#

private def compare (tool : Native.Toolchain) (source : String) (cached : Bool)
    (count := 1) (error : Option String := none) : IO String := do
  let program ← IO.ofExcept (checkProgram source)
  let code ← IO.ofExcept program.emitC
  let reference := program.run
  unless (code.contains " = ac_dense_prepare(") == cached &&
      (code.contains "ac_view_fn") == cached do
    throw (IO.userError s!"布局复用选择错误 {cached}\n{source}")
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  let ok := match reference, error with
    | .ok r, none =>
      r.value == 42 && out.exitCode == 0 && out.stdout.trimAscii == "42" &&
        out.stderr.trimAscii.toString == s!"alloc={count} free={count}"
    | .error msg, some tag =>
      msg.contains (tag ++ ":") && out.exitCode == 1 && out.stdout.isEmpty &&
        out.stderr.trimAscii.toString == tag
    | _, _ => false
  unless ok do
    throw (IO.userError s!"{source}\nLean {repr reference}, C {out.exitCode} {out.stdout}{out.stderr}")
  return code

-- 直接探测生成的辅助函数。损坏的布局无法由正常库接口构造。
private def probe (tool : Native.Toolchain) (code : String) : IO Unit := do
  let c := (code.replace "int main(void)" "int original_main(void)") ++ r#"
int main(int argc, char **argv) {
    if (argc != 2) return original_main();
    char mode = argv[1][0];
    ac_cell cell = {0};
    cell.value.bits = 8;
    cell.value.alignment = 4;
    cell.length = 2;
    cell.dense_stride = 1;
    cell.value.cursor = (mode == 'c');
    ac_dense_view v = ac_dense_prepare(mode == 'n' ? NULL : &cell, 4, 4);
    if (mode == 'z') return 0;
    ac_value i = ac_num(mode == 'i' ? 1 : 2, 0);
    (void)ac_dense_view_at(v, i, 4);
    return 2;
}
"#
  IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir c
    for (arg, error) in [("n","RESOURCE"), ("c","BUFFER"), ("i","BUFFER"), ("o","BOUNDS"), ("z","")] do
      let out ← IO.Process.output {cmd := exe.toString, args := #[arg]}
      unless out.exitCode == (if error.isEmpty then 0 else 1) &&
          out.stderr.trimAscii.toString == error && out.stdout.isEmpty do
        throw (IO.userError s!"布局错误顺序 {arg} {out.exitCode} {out.stderr}")

def test : IO Unit := do
  let tool ← Native.clang
  let stable ← compare tool src true
  probe tool stable
  unless (stable.splitOn " = ac_dense_prepare(").length == 2 &&
      (stable.splitOn " = ac_dense_view_at(").length == 3 do
    throw (IO.userError "一次准备应覆盖读和写两处访问")
  -- 同一访问器也可从循环外按原签名调用。越界应返回 None。
  let outside := src.replace "let last =" "let miss = vec.get(xs, 1);
    match miss { Some(bad) => { return Ok(9); } None => {} }
    let last ="
  let mixed ← compare tool outside true
  unless mixed.contains " = ac_dense_at(" do throw (IO.userError "普通调用路径丢失")
  discard (compare tool ((src.replace "xs, 40" "xs, 42").replace "i < 2" "i < 0") true)
  discard (compare tool ((src.replace "get(xs, 0)" "get(xs, 1)").replace "Ok(2)" "Ok(42)") true)
  discard (compare tool (src.replace "xs, 40" "xs, 2147483647") true 1 (some "OVERFLOW"))
  discard (compare tool ((src.replace "xs, 40" "xs, 41").replace "i = i + 1;" "break;") true)
  discard (compare tool (src.replace "i = i + 1;" "i = i + 1; if i == 1 { continue; }") false)
  -- 不同所有者即使有相同布局也不能共用一份视图。
  let two := (src.replace "let i: usize" "let ys = Vec.try_new(i32, 1).try!();
    let m = vec.try_push(ys, 42).try!();
    let i: usize").replace "let found =" "let other = vec.get(ys, 0);
        match other { None => { return Ok(9); } Some(y) => {} }
        let found ="
  discard (compare tool two false 2)
  -- 容量从 1 增至 2、4，循环内旧地址已经失效。
  let grow := (src.replace "get(xs, 0)" "get(xs, i)").replace "if vec.set(xs, 0,"
    "let count = vec.try_push(xs, 0).try!(); if vec.set(xs, i + 1,"
  discard (compare tool grow false 3)
  let program ← IO.ofExcept (checkProgram (← IO.FS.readFile "bench/Cells.ac"))
  let cells ← IO.ofExcept program.emitC
  -- 一次外层预算预检，另一次是循环专用的布局快照，读写仍共享后者。
  unless (cells.splitOn "_view = ac_dense_prepare(").length == 2 &&
      (cells.splitOn " = ac_dense_prepare(").length == 3 do
    throw (IO.userError "Cells 应仅在内层扫描循环复用布局")
  IO.println "Loop view OK: stable, mixed, empty, early return, overflow, break, continue, two owners, growth and Cells"

end ViewTest

def main : IO Unit := ViewTest.test
