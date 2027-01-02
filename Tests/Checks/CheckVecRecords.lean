import Accord.Interpreter
import Accord.Backend.Native
import Accord.Source

/-! 同一个已检查程序在解释器和 C11 中运行，包含扩容、封箱和替换的失败路径。 -/
open Accord

private def compare (tool : Native.Toolchain) (src : SourceText)
    (cases : List (Option Nat × Int × Nat)) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let code ← IO.ofExcept p.emitC
  let start := "static inline ac_cell *ac_try_cell(void) {"
  if cases.all (fun (limit,_,n) => limit.isNone && n == 0) then
    if code.contains start then throw (IO.userError "内联借用不应生成资源预留入口")
  else
    unless (code.splitOn start).length == 2 do throw (IO.userError "无法定位唯一的资源预留入口")
  for (limit,expected,n) in cases do
    let out ← IO.ofExcept (p.run true 1000000 limit)
    let created := (out.events.filter fun e => e.startsWith "C " && e != "C heap").size
    let freed := (out.events.filter fun e => e.startsWith "F " && e != "F heap").size
    -- 扩容期间新旧块共存，释放旧块后空槽可复用。配额只看活槽。
    let audited := match limit with
      | none => code
      | some k => code.replace start (start ++ s!"\n    if (ac_allocations - ac_releases == {k}) return NULL;")
    let native ← IO.FS.withTempDir fun dir => do
      let exe ← Native.compile tool dir audited (audit := true)
      IO.Process.output {cmd := exe.toString}
    unless out.value == expected && created == n && freed == n && native.exitCode == 0 &&
        native.stdout.trimAscii.toString == toString expected &&
        native.stderr.trimAscii.toString == s!"alloc={n} free={n}" do
      throw (IO.userError s!"limit={limit}, expected={expected} alloc=free={n}\n{out.value} {created}/{freed}\n{native.stdout}{native.stderr}")

private def reject (src why : String) : IO Unit := do
  match checkProgram src with
  | .error msg => unless msg.contains why do throw (IO.userError s!"expected {why}, got {msg}")
  | .ok _ => throw (IO.userError s!"missing {why}: {src}")

-- 弹出没有活跃载荷的分支。另一个分支连同它的两个缓冲区留在向量中，交给作用域清理。
private def variant := "import std.collections.vec;
struct Pools { bytes: Vec(u8), nodes: Vec(i32) }
enum Doc { Tree(Pools), Empty }
fn run = () -> Result(i32, AllocError) {
    let docs = Vec.try_new(Doc, 2).try!();
    let b = Vec.try_new(u8, 1).try!();
    let n = Vec.try_new(i32, 1).try!();
    let pools = Pools(b, n);
    let t: Doc = Tree(pools);
    let first = vec.try_push(docs, t).try!();
    let e: Doc = Empty;
    let second = vec.try_push(docs, e).try!();
    let x = vec.pop(docs);
    match x {
        Some(d) => {
            match d { Empty => { return Ok(42); } Tree(_) => { return Ok(0); } }
        }
        None => { return Ok(0); }
    }
}
fn main = () -> i32 {
    let r = run();
    match r { Ok(n) => { return n; } Err(_) => { return -1; } }
}"

-- 原有单一 Owned 元素不额外分配包装，替换最后一项也保留旧值。
private def direct := "import std.collections.vec;
fn run = () -> Result(i32, AllocError) {
    let values = Vec.try_new(Owned(i32), 1).try!();
    let a = heap.new(17);
    let n = vec.try_push(values, a).try!();
    let b = heap.new(25);
    let old = vec.replace(values, 0, b).try!();
    let x = old.read();
    let tail = vec.pop(values);
    match tail {
        Some(y) => { let z = y.read(); return Ok(x + z); }
        None => { return Ok(0); }
    }
}
fn main = () -> i32 {
    let r = run();
    match r { Ok(n) => { return n; } Err(_) => { return -1; } }
}"

private def borrowedRow := "import std.collections.vec;
struct Row { head: usize, count: i32 }
impl Copy for Row {}
fn run = () -> Result(i32, AllocError) {
    let rows = Vec.try_new(Row, 2).try!();
    // 容量充足但此时没有元素，失败路径仍然可以追加。
    let first: mut Row = rows[0] else {
        let id = rows.try_push(Row(9, 7)).try!();
        {
            let row: mut Row = rows[id - 1] else { return Ok(-1); };
            let count: mut i32 = row.count;
            count = count + 35;
        }
        let saved: ref Row = rows[0] else { return Ok(-2); };
        if saved.head != 9 { return Ok(-3); }
        return Ok(saved.count);
    };
    Ok(first.count)
}
fn main = () -> i32 {
    match run() { Ok(n) => { return n; } Err(_) => { return -999; } }
}"

def main (args : List String) : IO Unit := do
  let tool ← if args == ["--msvc"] then pure Native.Toolchain.msvc else Native.clang
  let src ← IO.FS.readFile "Tests/fixtures/vec-document.ac"
  compare tool src [(none,42,11), (some 3,-1,3), (some 6,10,6), (some 7,10,7),
    (some 8,-1,9), (some 9,22,10)]
  -- 限额 9 下额外封箱会失败，越界必须先返回 InvalidLayout 并保留原来的两项。
  compare tool (src.replace "vec.replace(docs, 0, d)" "vec.replace(docs, 2, d)") [(some 9,122,10)]
  compare tool variant [(none,42,5)]
  compare tool direct [(some 3,42,3)]
  let updated ← IO.FS.readFile "Tests/fixtures/vec-update.ac"
  compare tool updated [(some 1,42,1),(some 0,-999,0)]
  let scalar := ((direct.replace "Owned(i32)" "i32").replace "heap.new" "").replace ".read()" ""
  compare tool scalar [(some 1,42,1)]
  let owned ← IO.FS.readFile "examples/vec-owned.ac"
  compare tool owned [(none,7,4), (some 3,35,3)]
  reject (src.replace "vec.pop(docs)" "vec.get(docs, 0)") "COPY"
  reject (src.replace "vec.replace(docs, 0, d)" "vec.set(docs, 0, d)") "COPY"
  reject (src.replace "let b = document(12)" "let again = score(a); let b = document(12)") "MOVED"
  reject (src.replace "match exchanged" "let again = score(d); match exchanged") "MOVED"
  reject "import std.collections.vec;
import std.core.release;
struct Audio { data: Owned(i32) }
impl Release for Audio { fn release = self: Audio -> () { () } }
enum Wrapped { Item(Audio) }
fn main = () -> i32 { let v = Vec.try_new(Wrapped, 1); 0 }" "RELEASE"
  let escape ← IO.FS.readFile "examples/invalid/vec-arena-escape.ac"
  reject ((escape.replace "fn bad = v: mut Vec(Owned(i32))"
    "struct Item { data: Owned(i32) } fn bad = v: mut Vec(Item)").replace
      "let result = vec.try_push(v, x);" "let y = Item(x); let result = vec.try_push(v, y);") "ARENA_ESCAPE"
  -- 借出期间没有新增所有者。恰好卡住内层扩容时，try! 仍要先还原槽位。
  let nested ← IO.FS.readFile "examples/lexical-loans.ac"
  compare tool nested [(none,42,6), (some 5,22,5), (some 4,-99,4)]
  compare tool (nested.replace "rows[0] else { return Err" "rows[2] else { return Err") [(some 5,21,5)]
  compare tool (← IO.FS.readFile "Tests/fixtures/loan-control.ac") [(none,42,7)]
  compare tool (← IO.FS.readFile "Tests/fixtures/loan-variant.ac") [(some 4,42,4)]
  compare tool borrowedRow [(some 1,42,1)]
  let matrix ← IO.FS.readFile "Tests/fixtures/loan-matrix.ac"
  compare tool matrix [(some 16,42,16), (some 15,-999,15)]
  IO.println "Vec records OK: 23 interpreter/C11 comparisons and 6 rejections"
  let ranges ← IO.FS.readFile "Tests/fixtures/vec-ranges.ac"
  compare tool ranges [(some 3,42,3), (some 2,43,2)]
  compare tool (← IO.FS.readFile "Tests/fixtures/vec-range-record.ac") [(some 2,42,2)]
  reject (ranges.replace "out.try_extend_from(src, 6, 6)" "out.try_extend_from(out, 0, 0)") "ALIAS"
  let moves := fun (action : String) => "import std.collections.vec;
    fn main = () -> i32 {
        let a = Vec.try_new(Owned(i32), 1).or_else!({ return 1; });
        let b = Vec.try_new(Owned(i32), 1).or_else!({ return 1; });
        let n = " ++ action ++ "; 0 }"
  reject (moves "a.try_extend_from(b, 0, 0)") "COPY"
  reject (moves "a.copy_within(0, 0, 0)") "COPY"
  IO.println "Vec ranges OK: overlap, records, growth, rollback, alias and Copy checks"
  let history ← IO.FS.readFile "Tests/fixtures/vec-copy-nested.ac"
  compare tool history [(some 2,42,2), (some 1,-999,1), (some 0,-999,0)]
  reject (history.replace "impl Copy for Delta {}" "") "COPY: Delta"
  reject (history.replace "struct Revision" "repr(C) struct Revision") "LAYOUT: 原型只支持整数 C 字段"
  reject "import std.collections.vec;
struct A { b: B } impl Copy for A {}
struct B { a: A } impl Copy for B {}
fn main = () -> i32 { let v = Vec.try_new(A, 1); 0 }" "按值递归"
  -- 子记录都能放进 usize，父记录相加后仍须重新检查大小。
  let pair := "import std.collections.vec;
struct Chunk { bytes: Array(u8, 32768) } impl Copy for Chunk {}
struct Pair { a: Chunk, b: Chunk } impl Copy for Pair {}
fn main = () -> i32 { let v = Vec.try_new(Pair, 1); 0 }"
  let _ ← IO.ofExcept (checkProgram pair {wordSize := .bits32})
  let .error err := checkProgram pair {wordSize := .bits16} | throw (IO.userError "16 位布局溢出未被拒绝")
  unless err.contains "LAYOUT: 结构体大小超出 usize" do throw (IO.userError err)
  IO.println "Nested Copy OK: growth, rollback, field isolation and layout limits"
  -- 同一组读写经单源出口重建。选择器必须复用原槽位，不能抬高配额或重复计算下标。
  let project := fun (s : String) => s
    |>.replace "rows[0]" "rows.at(0)" |>.replace "rows[1]" "rows.at(1)"
    |>.replace "values[0]" "values.at(0)" |>.replace "row[0]" "row.at(0)"
    |>.replace "left[1]" "left.at(1)" |>.replace "rows[tick(i)]" "rows.at(tick(i))"
    |>.replace "mut Vec(i32) = rows.at(" "mut Vec(i32) = rows.at_mut("
    |>.replace "mut i32 = row.at(" "mut i32 = row.at_mut("
  let projected := project nested
  let control := project (← IO.FS.readFile "Tests/fixtures/loan-control.ac")
  unless projected.contains ".at_mut(" && control.contains ".at(tick(i))" &&
      !projected.contains "[" && !control.contains "[" do
    throw (IO.userError "测试未将所有词法下标替换为投影调用")
  compare tool projected [(some 6,42,6), (some 5,22,5)]
  compare tool control [(some 6,42,7)]
  let cells := matrix.replace "rows[i]" "rows.at(i)" |>.replace "row[j]" "row.at(j)"
    |>.replace "mut Vec(Owned(i32)) = rows.at(" "mut Vec(Owned(i32)) = rows.at_mut("
    |>.replace "mut Owned(i32) = row.at(" "mut Owned(i32) = row.at_mut("
  unless cells.contains "row.at_mut(j)" && !cells.contains "[" do
    throw (IO.userError "矩阵测试未使用投影")
  compare tool cells [(some 16,42,16), (some 15,-999,15)]
  -- 将两层借用合并到一次投影。矩阵初值按行递增，下标颠倒会在首轮就读错。
  let [_,init] := matrix.splitOn "fn create =" | throw (IO.userError "矩阵初始化入口失配")
  let joined := "import std.collections.vec;
fn lookup = (rows: ref Vec(Vec(Owned(i32))), i: usize, j: usize) -> Option(ref Owned(i32)) {
    let row: ref Vec(Owned(i32)) = rows.at(i).try!();
    row.at(j)
}
fn edit = (rows: mut Vec(Vec(Owned(i32))), i: usize, j: usize) -> Option(mut Owned(i32)) {
    let row: mut Vec(Owned(i32)) = rows.at_mut(i).try!();
    row.at_mut(j)
}
fn read_cell = (rows: ref Vec(Vec(Owned(i32))), i: usize, j: usize) -> i32 {
    let cell: ref Owned(i32) = lookup(rows, i, j) else { return -101; };
    cell.read()
}
fn create =" ++ (init.replace "let row: mut Vec(Owned(i32)) = rows[i] else { return Ok(-1); };" ""
    |>.replace "row[j]" "edit(rows, i, j)")
  unless joined.contains " = edit(rows, i, j)" && !joined.contains "[" do
    throw (IO.userError "双下标测试未调用投影")
  compare tool joined [(some 16,42,16), (some 15,-999,15)]
  compare tool (← IO.FS.readFile "Tests/fixtures/loan-hashmap.ac") [(some 3,42,3)]
  -- 只剩一个资源名额时，原位替换成功，追加新行和显式预留都能安全失败。
  compare tool (← IO.FS.readFile "Tests/fixtures/hashmap-rollback.ac") [(some 6,42,9)]
  compare tool (← IO.FS.readFile "Tests/fixtures/hashmap-owned.ac") [(some 6,43,7), (some 7,43,8)]
  compare tool (← IO.FS.readFile "Tests/fixtures/loan-branches.ac") [(some 1,42,1)]
  compare tool (← IO.FS.readFile "Tests/fixtures/loan-index.ac") [(none,42,0)]
  let ownedError ← IO.FS.readFile "Tests/fixtures/loan-error.ac"
  compare tool ownedError [(some 2,42,2)]
  compare tool (ownedError.replace "at_mut(3)" "at_mut(0)") [(some 1,7,1)]
  let root : System.FilePath := "Tests/fixtures/loan-result"
  let table ← SourceText.load (root / "main.ac") (some root)
  compare tool table [(some 3,42,3), (some 2,-3,2), (some 1,-3,1), (some 0,-1,0)]
  -- 调用方既不能访问已借出对象的私有字段，也不能通过再写一个投影扩大权限。
  let access := fun change => table.body.replace "return item + code;" (change ++ " return item + code;")
  for body in [access "let hidden = table.rows.len();", access "let hidden: ref Buffer = saved.buffer;",
      table.body ++ "\nfn peek = t: ref Slots(Vec(i32)) -> ref usize { t.rows.len }",
      access "let hidden: ref usize = exact(saved.len);" ++ "\nfn exact = n: ref usize -> ref usize { n }"] do
    let .error msg := checkProgram {table with body} | throw (IO.userError "借用不应公开私有字段")
    unless msg.contains "PRIVATE" do throw (IO.userError msg)
  IO.println "Projected loans OK: 19 interpreter/C11 comparisons and 4 private field rejections"
  -- 回边要带回新向量。两轮共申请三次，但只需两个同时存活的缓冲区。
  let loop ← IO.FS.readFile "Tests/fixtures/active-loop-rebind.ac"
  compare tool loop [(some 2,42,3), (some 1,-2,1), (some 0,-1,0)]
  let jumps := loop.replace "j = j + 1;" "j = j + 1; if j == 1 { continue; } break;"
  let early := loop.replace "j = j + 1;" "j = j + 1; if i == 1 { return 42; }"
  compare tool jumps [(some 2,42,3)]
  compare tool early [(some 2,42,2)]
  IO.println "Nested loop OK: rebind, early exits and allocation limits"
