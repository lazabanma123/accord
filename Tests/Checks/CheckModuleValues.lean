import Std

/-! 用实际 CLI 验证模块值的作用域、静态选择与普通调用的所有权检查。 -/
open System

private def cli (file : FilePath) (opts : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args := opts.push file.toString}

private def accept (file : FilePath) (label src : String) : IO Unit := do
  IO.FS.writeFile file src
  for (opts,want) in [(#["--check"],"OK"),(#[],"42"),(#["--native"],"42")] do
    let out ← cli file opts
    unless out.exitCode == 0 && out.stdout.trimAscii.toString == want do
      throw (IO.userError s!"{label} {opts} 预期 {want}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def reject (file : FilePath) (label src : String) (why := "MODULE")
    (opts : Array String := #[]) : IO Unit := do
  IO.FS.writeFile file src
  for mode in ["--check","--emit-c"] do
    let out ← cli file (opts.push mode)
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains (why ++ ":") do
      throw (IO.userError s!"{label} {mode} 应拒绝 {why} 且不生成代码，实际 {out.exitCode} {out.stdout.take 120} {out.stderr}")

private def modules (dir : FilePath) : IO Unit := do
  let math := dir / "math"
  IO.FS.createDirAll math
  -- 公共成员与内部函数均同名，两个模块选择错误会得到不同的计算结果。
  IO.FS.writeFile (math / "squares.ac") "fn helper = n: i32 -> i32 { mul(n, n) }
    pub fn square = n: i32 -> i32 { helper(n) }"
  IO.FS.writeFile (math / "twice.ac") "fn helper = n: i32 -> i32 { add(n, n) }
    pub fn square = n: i32 -> i32 { helper(n) }"
  IO.FS.writeFile (dir / "legacy.ac") "pub fn plus = (x: i32, y: i32) -> i32 { add(x, y) }"
  IO.FS.writeFile (dir / "owner.ac") "pub fn consume = p: Owned(i32) -> i32 { p.read() }"
  IO.FS.writeFile (dir / "bridge.ac") "let dependency = import!(math.squares);
    pub fn run = x: i32 -> i32 { dependency.square(x) }"
  IO.FS.writeFile (dir / "left.ac") "let r = import!(right); pub fn left_value = () -> i32 { 1 }"
  IO.FS.writeFile (dir / "right.ac") "let l = import!(left); pub fn right_value = () -> i32 { 2 }"
  IO.FS.writeFile (dir / "data.ac") "pub struct Point { x: i32 } pub enum Item { Some(Point), Empty }"
  IO.FS.writeFile (dir / "apply.ac") "pub fn apply = m: Module -> x: i32 -> i32 { m.square(x) }"

private def templateSource := "fn calc = m: Module -> x: i32 -> i32 { m.square(x) }\n"

private def positive (file : FilePath) : IO Unit := do
  accept file "同一模板按两个路径特化" ("let squares = import!(math.squares);\n" ++ templateSource ++
    "fn main = () -> i32 {
        let twice = import!(math.twice);
        let n = squares;
        let sq = n.square;
        let a = calc(n, 5);
        let b = calc(twice, 4);
        if a != 25 { return 1; }
        if b != 8 { return 2; }
        let c = sq(3);
        add(add(a, b), c)
    }")
  accept file "分支各自绑定模块" "fn part = first: Bool -> i32 {
        if first {
            let m = import!(math.squares);
            return m.square(6);
        } else {
            let m = import!(math.twice);
            return m.square(3);
        }
    }
    fn main = () -> i32 { add(part(true), part(false)) }"
  accept file "同一路径多个别名与旧导入" "import legacy;
    let a = import!(math.squares);
    let b = import!(math.squares);
    fn main = () -> i32 { plus(a.square(5), add(b.square(4), 1)) }"
  accept file "标准库限定调用" "fn main = () -> i32 {
        let m = import!(std.numeric.int);
        let r = m.checked_add(19, 23);
        match r { Sum(n) => { return n; } Overflow => { return 0; } }
    }"
  accept file "依赖自己的模块绑定" "let b = import!(bridge);
    fn main = () -> i32 { add(b.run(6), 6) }"
  accept file "移交一次" "let m = import!(owner);
    fn main = () -> i32 { let p = heap.new(42); m.consume(p) }"
  accept file "模块实参跨文件传入" "let a = import!(apply);
    let sq: Module = import!(math.squares);
    fn main = () -> i32 { add(6, a.apply(sq, 6)) }"
  accept file "编译期选择标准库" "let s = import!(std); let i = s.numeric.int; let sum = i.checked_add;
    fn main = () -> i32 {
      let r = sum(40, 2);
      match r { Sum(n) => { return n; } Overflow => { return 0; } }
    }"
  accept file "局部名字不能捕获标准库目标" "fn fake = x: i32 -> y: i32 -> i32 { 7 }
    fn main = () -> i32 {
      let lib = import!(std.numeric.int); let checked_add = fake;
      let r = lib.checked_add(41, 1);
      match r { Sum(n) => { return n; } Overflow => { return 0; } }
    }"
  accept file "标准库根按目录选择资源操作" "let lib = import!(std);
    let mem = lib.memory.mem;
    fn main = () -> i32 {
        let a = heap.new(41);
        let b = heap.new(1);
        let old = mem.exchange(a, b);
        add(old.read(), a.read())
    }"
  accept file "局部函数变量可以遮蔽模板" "fn pick = m: Module -> i32 { 0 }
    fn id = n: i32 -> i32 { n } fn main = () -> i32 { let pick = id; pick(42) }"
  accept file "类型别名和枚举" "let d = import!(data); let T = d.Point;
    fn get = p: T -> i32 { p.x }
    fn main = () -> i32 {
      let x = T(42); let v: d.Item = d.Some(x);
      match v { Some(p) => { return get(p); } Empty => { return 0; } }
    }"
  accept file "循环内遮蔽和恢复" "let m = import!(math.squares);
    fn main = () -> i32 {
      let x = 0;
      while x < 6 { let m: Module = import!(math.twice); x = add(x, m.square(1)); }
      add(x, m.square(6))
    }"
  accept file "递归模块模板" "let a = import!(math.squares);
    fn calc = (m: Module, n: i32) -> i32 { if n < 0 { return calc(m, 6); } m.square(n) }
    fn main = () -> i32 { add(calc(a, -1), 6) }"

private def hierarchy (dir : FilePath) : IO Unit := do
  let app := dir / "app"
  IO.FS.createDirAll app
  for (folder,n) in [("game",40),("tools",2)] do
    IO.FS.createDirAll (dir / folder)
    IO.FS.writeFile (dir / folder / "physics.ac") ("pub fn value = () -> i32 { " ++ toString n ++ " }")
  let file := app / "entry.ac"
  accept file "从项目源码根查找两个同名文件" "let a = import!(game.physics);
    let b = import!(tools.physics);
    fn main = () -> i32 { add(a.value(), b.value()) }"
  accept file "标准库与项目都按目录导入" "import game.physics;
    import std.collections.vec;
    let v = import!(std.collections.vec);
    let s = import!(std);
    let get = s.collections.vec.get;
    fn main = () -> i32 {
        let made = v.Vec.try_new(i32, 1);
        match made {
          Err(_) => { return -1; }
          Ok(xs) => {
            let r = vec.try_push(xs, value());
            match r { Err(_) => { return -2; } Ok(_) => {} }
            let item = get(xs, 0);
            match item { Some(n) => { return add(n, 2); } None => { return -3; } }
          }
        }
    }"
  let entry := "fn main = () -> i32 { 42 }"
  let via := "let v = import!(std.collections.vec);
    fn main = () -> i32 {
      match v.Vec.try_new(i32, 1) {
        Ok(xs) => { if xs.len() == 0 {return 42;} return 0; }
        Err(_) => {return -1;}
      }
    }"
  accept file "标准库关联函数使用原始类型名" via
  accept file "限定名不受同名局部变量干扰" (via.replace "match v.Vec" "let Vec = 0; match v.Vec")
  reject file "不能省略类型名前缀" (via.replace "v.Vec.try_new" "v.try_new")
  reject file "别名下仍区分类型大小写" (via.replace "v.Vec.try_new" "v.vec.try_new")
  -- 独立路径包不能继续通过 std 或 import!(std) 的旧路径被隐式加载。
  for former in ["experiments.runtime.rc","experiments.runtime.counted","experiments.runtime.runtime",
                 "experiments.runtime.tracing","runtime.identity","runtime.rc","runtime.tracing","runtime.gc",
                 "experiments.collections.slotmap","experiments.collections.graph","experiments.collections.ecs",
                 "lang.di","lang.oop","experiments.concurrency.par","experiments.lang.managed",
                 "experiments.lang.lift","forbidden.gc"] do
    let old := "std." ++ former
    for header in ["import " ++ old ++ ";", "let m = import!(" ++ old ++ ");"] do
      reject file old (header ++ entry) "IMPORT"
  for bad in ["import std.vec;", "let v = import!(std.vec);",
              "let s = import!(std); let v = s.vec;", "import std.memory.vec;",
              "import std.collections;", "import std.collections.vec; import std.collections.vec;",
              "import std.platform.dir; import std.platform.dir_host;"] do
    reject file bad (bad ++ entry) "IMPORT"
  IO.FS.writeFile (app / "physics.ac") "pub fn value = () -> i32 { 99 }"
  reject file "子目录中没有隐式的短名查找" ("import physics;" ++ entry) "IMPORT: MISSING"

private def negative (file : FilePath) : IO Unit := do
  let start := "let m = import!(math.squares);\n"
  for (label,body,why) in [
      ("私有成员","m.helper(6)","PRIVATE"),
      ("未知成员","m.missing(6)","MODULE"),
      ("别名没有打开裸名","square(6)","UNBOUND")] do
    reject file label (start ++ "fn main = () -> i32 { " ++ body ++ " }") why
  reject file "依赖别名不转引" "let b = import!(bridge);
    fn main = () -> i32 { dependency.square(6) }" "UNBOUND"
  reject file "分支外不可见" "fn test = flag: Bool -> i32 {
        if flag { let inner = import!(math.squares); let x = inner.square(2); }
        inner.square(6)
    }
    fn main = () -> i32 { test(true) }" "UNBOUND"
  reject file "缺少模块文件" "let m = import!(math.absent); fn main = () -> i32 { 42 }" "IMPORT: MISSING"
  reject file "环形导入" "let m = import!(left); fn main = () -> i32 { m.left_value() }" "IMPORT: CYCLE"
  reject file "移交后读取" "let m = import!(owner);
    fn main = () -> i32 { let p = heap.new(42); let v = m.consume(p); p.read() }" "MOVED"
  reject file "值不能充当模块实参" (templateSource ++ "fn main = () -> i32 { calc(42, 6) }")
  reject file "模块不能传给运行时参数" (start ++
    "fn value = x: i32 -> i32 { x }
     fn main = () -> i32 { value(m) }")
  reject file "运行时不能返回模块" (start ++
    "fn get_module = () -> Module { m }
     fn main = () -> i32 { let n = get_module(); n.square(6) }")
  reject file "静态模块不能作为字段" "struct S { x: Module } fn main = () -> i32 { 42 }"
  reject file "拒绝重复绑定" (start ++ "let m = import!(math.twice); fn main = () -> i32 { 42 }") "DUPLICATE"
  reject file "局部标准库成员没有打开其他函数的裸名" "fn f = () -> i32 {
    let i = import!(std.numeric.int); let r = i.checked_add(1, 2); 0 }
    fn main = () -> i32 { let r = checked_add(1, 2); 0 }" "PRIVATE"
  reject file "单字母类型别名不会变成泛型" "let d = import!(data); let T = d.Point;
    fn use = p: T -> i32 { 42 } fn main = () -> i32 { let x = 7; use(x) }" "TYPE"
  reject file "模板使用时才校验成员" ("let d = import!(data); " ++ templateSource ++
    "fn main = () -> i32 { calc(d, 6) }")

private def budget (file : FilePath) : IO Unit := do
  let opts := #["--l2-instances","1"]
  let program := "let a = import!(math.squares); let b = import!(math.squares);
    pub fn calc = m: Module -> x: i32 -> i32 { m.square(x) }
    pub fn answer = () -> i32 { add(calc(a, 4), calc(b, 5)) + 1 }
    fn main = () -> i32 { answer() }"
  IO.FS.writeFile file program
  let out ← cli file opts
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == "42" do
    throw (IO.userError s!"同一路径应共用一个实例 {out.stderr}")
  for mode in ["--api","--emit-header"] do
    let result ← cli file (opts.push mode)
    unless result.exitCode == 0 && result.stdout.contains "answer" && !result.stdout.contains "calc" do
      throw (IO.userError s!"{mode} 不应暴露内部模块实例 {result.stdout}{result.stderr}")
  reject file "两个模块需要两个实例"
    (program.replace "b = import!(math.squares)" "b = import!(math.twice)") "LIMIT" opts

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let src := dir / "src"
  modules src
  let file := src / "main.ac"
  positive file
  negative file
  budget file
  hierarchy src
  IO.println "Module values OK: aliases, static arguments, visibility, ownership, interpreter and C11"
