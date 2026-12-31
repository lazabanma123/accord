import Accord.Interpreter
import Accord.Backend.Native

/-! 同一个已检查程序在解释器和 C11 中运行，包含扩容、封箱和替换的失败路径。 -/
open Accord

private def compare (tool : Native.Toolchain) (src : String)
    (cases : List (Option Nat × Int × Nat)) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  let code ← IO.ofExcept p.emitC
  let start := "static inline ac_cell *ac_try_cell(void) {"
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
  IO.println "Vec records OK: 14 interpreter/C11 comparisons and 6 rejections"
