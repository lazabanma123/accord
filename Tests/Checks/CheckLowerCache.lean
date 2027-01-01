import Accord.Interpreter

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckLowerCache.lean。 -/
open Accord

private def run (m : Module) (cache : LowerCache) (reuse rebuild : Nat) (value : Int) :
    Check LowerCache := do
  let (ps,_,next,hits,misses) ← compileCached m true cache
  unless (hits,misses) == (reuse,rebuild) do
    throw s!"期望复用 {reuse}、重算 {rebuild}，实际复用 {hits}、重算 {misses}"
  let fresh ← interpret (← compileChecked m).1.items true
  let actual ← interpret ps.items true
  unless fresh == actual && actual.value == value do
    throw s!"期望结果 {value}，普通编译 {repr fresh}，增量编译 {repr actual}"
  return next

private def reject (m : Module) (cache : LowerCache) (kind : String) : Check Unit := do
  let .error expected := compileChecked m | throw s!"普通编译未拒绝 {kind}"
  let .error actual := compileCached m true cache | throw s!"增量编译未拒绝 {kind}"
  unless actual == expected && actual.contains kind do
    throw s!"期望 {kind}，普通编译 {expected}，增量编译 {actual}"

-- 内部环境形参没有源码修饰词。只改函数体也能改变推导出的写回权限。
private def implicitParam (src : String) : Check Module := do
  let m ← Stage.prepare src
  return {m with funcs := m.funcs.map fun f => {f with intents := []}}

-- 相同的字段类型、函数名和签名，唯有资源列不同。复用旧的过程会读到 42。
private def column := "import std.collections.vec;
  struct Pair { a: Owned(i32), b: Owned(i32) }
  fn read = p: ref Owned(i32) -> i32 { p.read() }
  fn run = () -> Result(i32, AllocError) {
    let cells = Vec.try_new(Pair, 1).try!();
    let a = heap.new(42);
    let b = heap.new(11);
    let both = Pair(a, b);
    let n = cells.try_push(both).try!();
    let box: ref Pair = cells[0] else { return Ok(-1); };
    Ok(read(box.a))
  }
  fn main = () -> i32 {
    match run() { Ok(n) => { return n; } Err(_) => { return -999; } }
  }"

private def checks (src loans : String) : Check Unit := do
  let start ← Stage.prepare src
  let cold ← run start .empty 0 2 42
  let same ← run start cold 2 0 42
  let edited ← run (← Stage.prepare (src.replace "35" "36")) same 1 1 43
  reject (← Stage.prepare (src.replace "b.read" "a.read")) edited "MOVED"
  discard (run start edited 1 1 42)

  let point := "struct Pair { a: i32, b: i32 }\nfn main = () -> i32 { let p = Pair(40, 2); p.a }"
  let layout ← run (← Stage.prepare point) .empty 0 1 40
  discard (run (← Stage.prepare (point.replace "a: i32, b" "b: i32, a")) layout 0 1 2)

  let touch := "fn touch = x: i32 -> () { () }\nfn main = () -> i32 { let n = 41; touch(n); n }"
  let read ← run (← implicitParam touch) .empty 0 2 41
  let write := touch.replace "{ () }" "{ x = x + 1; () }"
  discard (run (← implicitParam write) read 0 2 42)
  let mutating ← run (← Stage.prepare (write.replace "x: i32" "x: mut i32")) .empty 0 2 42
  reject (← Stage.prepare (write.replace "x: i32" "x: ref i32")) mutating "ACCESS"

  let wide := "fn main = () -> i32 { let n: usize = 65536; 1 }"
  let words ← run (← Stage.prepare wide {wordSize := .bits64}) .empty 0 1 1
  reject (← Stage.prepare wide {wordSize := .bits16}) words "OVERFLOW"

  -- 只移动表达式的列号。运行时除零错误也必须指向本轮源码。
  let div := "fn main = () -> i32 { 42 / 0 }"
  let (_,_,loc,_,_) ← compileCached (← Stage.prepare div) true .empty
  let shifted ← Stage.prepare (div.replace "42" "  42")
  let (ps,_,_,hits,_) ← compileCached shifted true loc
  let .error actual := interpret ps.items | throw "未报告除零"
  let .error fresh := interpret (← compileChecked shifted).1.items | throw "普通编译未报告除零"
  unless hits == 0 && actual == fresh && actual.contains "1:28: DIV_ZERO" do
    throw s!"除零位置错误，普通编译 {fresh}，增量编译 {actual}"

  -- 仅改变 total 谓词，必须重新核对仍能复用的调用方。
  let contract := "import std.lang.contract; total fn positive = n: i32 -> Bool { n > 0 }
    fn use = n: i32 -> i32 requires!(positive(n)) { n }
    fn main = () -> i32 { use(1) }"
  let proven ← run (← Stage.prepare contract) .empty 0 3 1
  reject (← Stage.prepare (contract.replace "n > 0" "n > 1")) proven "use requires"

  let library ← Stage.prepare "fn id = x: i32 -> i32 { x }"
  let (_,_,lib,_,_) ← compileCached library false .empty
  reject library lib "main"

  -- 每种元素会特化 capacity、max_capacity 和 try_reserve，换列时旧布局全部失效。
  let layoutA ← run (← Stage.prepare column) .empty 0 10 42
  let layoutB ← run (← Stage.prepare (column.replace "read(box.a)" "read(box.b)")) layoutA 0 10 11
  discard (run (← Stage.prepare column) layoutB 0 10 42)
  -- 单改下标实参，读行的过程仍可复用。
  let original ← run (← Stage.prepare loans) .empty 0 20 42
  let shifted := loans.replace "let left: ref Vec(i32) = rows[0]" "let left: ref Vec(i32) = rows[1]"
  discard (run (← Stage.prepare shifted) original 19 1 (-5))

  -- 两次选择的返回布局与选择函数生成的整数相同，调用点重建的路径不同。
  let a := "struct P { a:i32, b:i32 } fn pick = p: ref P -> ref i32 { p.a }
    fn main = () -> i32 { let p = P(42,11); let r: ref i32 = pick(p); r }"
  let initial ← run (← Stage.prepare a) .empty 0 2 42
  let b := a.replace "{ p.a }" "{ p.b }"
  let changed ← run (← Stage.prepare b) initial 0 2 11
  reject (← Stage.prepare (b.replace "{ p.b }" "{ let n = 3; n }")) changed "PROJECTION_SOURCE"

def main : IO Unit := do
  match checks (← IO.FS.readFile "examples/move.ac") (← IO.FS.readFile "examples/lexical-loans.ac") with
  | .ok _ => IO.println "lower cache OK"
  | .error err => throw (IO.userError err)
