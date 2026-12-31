import Lean.Data.Json

/-! 通过实际 CLI 加载临时工程。只对入口导出做 API 比较，依赖仍须参与检查与执行。 -/
open System

private def cli (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString,args}

private def expect (args : Array String) (value : String) : IO Unit := do
  let out ← cli args
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == value do
    throw (IO.userError s!"{args} 预期 {value}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def exports (path : FilePath) (wanted : List String) : IO Unit := do
  let out ← cli #["--api",path.toString]
  unless out.exitCode == 0 do throw (IO.userError s!"{path} --api {out.stderr}")
  let names ← IO.ofExcept do
    let api ← Lean.Json.parse out.stdout
    let entries ← (← api.getObjVal? "exports").getArr?
    entries.toList.mapM (fun v => v.getObjValAs? String "name")
  unless names.mergeSort == wanted.mergeSort do
    throw (IO.userError s!"{path} 预期公开 {wanted}，实际 {names}")

private def reject (label : String) (path : FilePath) (why : String)
    (opts : Array String := #[]) (origin := "") : IO Unit := do
  for mode in ["--check","--emit-c"] do
    let out ← cli (opts ++ #[mode,path.toString])
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains (why ++ ":") do
      throw (IO.userError s!"{label} {mode} 应拒绝 {why}，实际 {out.exitCode} {out.stdout.take 160} {out.stderr}")
    if !origin.isEmpty && (!out.stderr.contains origin || out.stderr.contains "main.ac:") then
      throw (IO.userError s!"{label} {mode} 应定位到 {origin}，实际 {out.stderr}")

private def common := "pub fn bump = x: i32 -> i32 {
    let r = checked_add(x, 1);
    match r { Sum(y) => { return y; } Overflow => { return 0; } }
}"

private def math := "import common;
pub struct Packet { value: i32 }
pub enum Reply { Present(Packet), Missing }
struct Secret { number: i32 }
enum Hidden { Concealed(i32) }

fn hidden = x: i32 -> i32 {
    let s = Secret(x);
    let t: Hidden = Concealed(s.number);
    match t { Concealed(y) => { return bump(y); } }
}

pub fn take = r: Reply -> i32 {
    match r {
        Present(p) => { return hidden(p.value); }
        Missing => { return 0; }
    }
}"

private def bar := "import std.core.option;
pub fn transform = x: i32 -> i32 {
    let v: Option(i32) = Some(x);
    match v {
        Some(n) => { return add(bump(n), 2); }
        None => { return 0; }
    }
}"

private def entry := "import foo.bar;
import foo.baz;
pub fn answer = () -> i32 {
    let p = Packet(17);
    let r: Reply = Present(p);
    let a = take(r);
    let empty: Reply = Missing;
    if (take(empty)) != 0 { return -1; }
    let b = transform(a);
    let c = other();
    add(b, c)
}
fn main = () -> i32 { answer() }"

private def project (src : FilePath) : IO Unit := do
  let app := src / "app"
  let foo := src / "foo"
  let main := app / "main.ac"
  IO.FS.createDirAll app
  IO.FS.createDirAll foo
  -- 三条边指向同一个 common。两个 foo 模块继承同一个前缀，只有最近的前缀生效。
  IO.FS.writeFile (src / "default.ach") "import std.numeric.int;"
  IO.FS.writeFile (src / "common.ac") common
  IO.FS.writeFile (src / "math.ac") math
  IO.FS.writeFile (app / "default.ach") "import math; // app"
  IO.FS.writeFile (foo / "default.ach") "import common;"
  IO.FS.writeFile (foo / "bar.ac") bar
  IO.FS.writeFile (foo / "baz.ac") "import std.numeric.int;
    pub fn other = () -> i32 {
        let r = checked_add(13, 7);
        match r { Sum(x) => { return bump(x); } Overflow => { return 0; } }
    }"
  IO.FS.writeFile main entry
  expect #["--check",main.toString] "OK"
  expect #[main.toString] "42"
  expect #["--native",main.toString] "42"
  exports main ["answer"]
  exports (src / "math.ac") ["take"]
  let header ← cli #["--emit-header",main.toString]
  unless header.exitCode == 0 && header.stdout.contains "answer(" &&
      !["bump(","take(","transform(","other("].any (header.stdout.contains ·) do
    throw (IO.userError s!"C 头文件只应公开入口的 answer：{header.stdout}{header.stderr}")
  -- 只把 app 视为源码根时，不允许继续查找上级目录的 math。
  reject "缩小根目录" main "IMPORT" #["--source-root",app.toString]
  for (label,body) in [
      ("私有函数","hidden(41)"),
      ("私有记录","let s = Secret(42); s.number"),
      ("私有枚举","let x: Hidden = Concealed(42); 0"),
      ("值绑定不能公开枚举构造器","let Hidden = 0; let h = Hidden.Concealed(42); 0"),
      ("传递导入","bump(41)")] do
    IO.FS.writeFile main ("fn main = () -> i32 { " ++ body ++ " }")
    reject label main "PRIVATE"
  IO.FS.writeFile main "import common; fn main = () -> i32 { bump(41) }"
  expect #[main.toString] "42"
  IO.FS.writeFile main entry
  -- 入口看得到 math，不代表同一工程内的其他模块也能看到它。
  IO.FS.writeFile (foo / "bar.ac") "pub fn transform = x: i32 -> i32 {
      let p = Packet(x); let r: Reply = Present(p); take(r) }"
  reject "兄弟模块越权" main "PRIVATE"
  IO.FS.writeFile (foo / "bar.ac") bar

private def visibility (src : FilePath) : IO Unit := do
  let main := src / "app" / "main.ac"
  -- math 的私有函数 hidden 不妨碍本地绑定和字段同名。
  IO.FS.writeFile main "struct Local { hidden: i32 }
    fn main = () -> i32 { let hidden = 42; let x = Local(hidden); x.hidden }"
  expect #[main.toString] "42"
  let checked := "fn main = () -> i32 {
    let r = checked_add(19, 23);
    match r { Sum(n) => { return n; } Overflow => { return 0; } }
  }"
  IO.FS.writeFile main checked
  reject "依赖的标准库导入" main "PRIVATE"
  IO.FS.writeFile main ("import std.numeric.int; " ++ checked)
  expect #[main.toString] "42"
  -- 未使用的普通函数也有固定签名。若将 T 错判为泛型，它就会从 API 消失。
  IO.FS.writeFile (src / "letter.ac") "pub struct T { value: i32 }"
  IO.FS.writeFile main "import letter;
    pub fn payload = x: T -> i32 { x.value }
    fn main = () -> i32 { let p = T(42); p.value }"
  expect #[main.toString] "42"
  exports main ["payload"]
  IO.FS.writeFile (src / "leaky.ac") "struct Detail { number: i32 }
    pub fn expose = p: Detail -> i32 { p.number }"
  IO.FS.writeFile main "import leaky; fn main = () -> i32 { 42 }"
  reject "依赖的公开签名包含私有结构" main "PRIVATE"

private def macros (src : FilePath) : IO Unit := do
  let client := src / "client"
  let lib := src / "lib"
  IO.FS.createDirAll client
  IO.FS.createDirAll lib
  IO.FS.writeFile (lib / "default.ach") "fn number = () -> Expr { quote { 40 } }"
  IO.FS.writeFile (client / "default.ach") "import lib.base; fn number = () -> Expr { quote { 2 } }"
  IO.FS.writeFile (lib / "base.ac") "pub fn base = () -> i32 { number!() }"
  let file := client / "main.ac"
  IO.FS.writeFile file "fn main = () -> i32 { add(base(), number!()) }"
  expect #[file.toString] "42"
  IO.FS.writeFile (client / "default.ach") "import lib.base;"
  reject "依赖的前缀宏不可见" file "MACRO"
  IO.FS.writeFile file "fn main = () -> i32 { base() }"
  IO.FS.writeFile (lib / "base.ac") "pub fn base = () -> i32 { helper() }"
  IO.FS.writeFile (lib / "default.ach") "\nfn helper = () -> i32 { absent() }"
  reject "依赖的前缀诊断" file "UNBOUND" (origin := "default.ach:2:")
  IO.FS.writeFile (lib / "default.ach") "fn helper = () -> i32 { 42 }"
  IO.FS.writeFile (lib / "other.ac") "pub fn other = () -> i32 { helper() }"
  IO.FS.writeFile (client / "default.ach") "import lib.base; import lib.other;"
  reject "共享前缀中的普通声明重名" file "IMPORT"

private def methods (src : FilePath) : IO Unit := do
  IO.FS.createDirAll src
  let file := src / "main.ac"
  IO.FS.writeFile (src / "worker.ac") "import std.concurrency.task; pub fn inc = n: i32 -> i32 { add(n, 1) }"
  let job := "import worker; fn main = () -> i32 {
      let n = 41; let j = task.spawn(inc, n); let x = task.result(j); x }"
  IO.FS.writeFile file job
  reject "任务授权不提供导入" file "PRIVATE" #["--allow","Thread"]
  IO.FS.writeFile file ("import std.concurrency.task; " ++ job)
  expect #["--allow","Thread",file.toString] "42"
  IO.FS.writeFile (src / "animals.ac") "pub struct Animal { age: i32 }
    pub interface Speak { fn speak: ref Self -> i32; }
    impl Animal { fn sound = a: ref Animal -> i32 { a.age } }
    impl Speak for Animal { fn speak = a: ref Animal -> i32 { a.sound() } }"
  let direct := "import animals;
    fn main = () -> i32 { let a = Animal(42); a.speak() }"
  IO.FS.writeFile file direct
  expect #[file.toString] "42"
  IO.FS.writeFile file (direct.replace "a.speak" "a.sound")
  reject "点调用私有方法" file "PRIVATE"
  IO.FS.writeFile (src / "bridge.ac") "import animals; pub fn make = () -> Animal { Animal(42) }"
  let via := "import bridge; fn main = () -> i32 { "
  IO.FS.writeFile file (via ++ "let a = make(); a.speak() }")
  reject "点调用未直接导入的接口" file "PRIVATE"
  IO.FS.writeFile file (via ++ "let Animal = 0; let a: Animal = make(); a.age }")
  reject "值绑定不能公开类型" file "PRIVATE"

-- 方法表按文件构建。两个接口同名的成员可以共存，冲突只在调用点报告。
private def methodScopes (src : FilePath) : IO Unit := do
  IO.FS.createDirAll src
  let file := src / "main.ac"
  let run := fun imports expression => IO.FS.writeFile file
    (imports ++ " fn main = () -> i32 { let p = Point.make(21); " ++ expression ++ " }")
  IO.FS.writeFile (src / "point.ac") "pub struct Point { n: i32 }
    pub fn Point.make = n: i32 -> Point { Point(n) }
    fn Point.hidden = () -> i32 { 0 }
    impl Point {
      pub fn twice = p: ref Point -> i32 { p.n * 2 }
      fn secret = p: ref Point -> i32 { p.n }
    }"
  IO.FS.writeFile (src / "left.ac") "import point;
    pub interface Display { fn show: ref Self -> i32; }
    impl Display for Point { fn show = x: ref Point -> i32 { x.n + 21 } }"
  IO.FS.writeFile (src / "right.ac") "import point;
    pub interface Debug { fn show: ref Self -> i32; }
    impl Debug for Point { fn show = x: ref Point -> i32 { x.n } }"
  IO.FS.writeFile (src / "middle.ac") "import right;
    fn twice = n: i32 -> i32 { 0 }
    pub fn answer = () -> i32 { 42 }"
  let plain := "import point; import middle;"
  run plain "p.twice()"
  expect #[file.toString] "42"
  run plain "Point.make(21).twice()"
  expect #[file.toString] "42"
  run plain "p.secret()"
  reject "固有方法未公开" file "PRIVATE"
  run plain "Point.hidden()"
  reject "关联函数未公开" file "PRIVATE"
  for call in ["p.show()", "show(p)", "Debug.show(p)"] do
    run plain call
    reject ("依赖没有转发接口 " ++ call) file "PRIVATE"
  let opened := plain ++ " import left;"
  for call in ["p.show()", "show(p)", "Display.show(p)"] do
    run opened call
    expect #[file.toString] "42"
  for more in ["import left; import right;", "import right; import left;"] do
    let both := plain ++ " " ++ more
    run both "p.show()"
    reject "同名扩展不能按导入顺序选取" file "AMBIGUOUS"
    run both "Display.show(p) - Debug.show(p) + 21"
    expect #[file.toString] "42"
    expect #["--native",file.toString] "42"
  let aliases := "let m = import!(point); let a = import!(left); let b = import!(right);"
  IO.FS.writeFile file (aliases ++ " fn main = () -> i32 {
    let p = m.Point.make(21); a.Display.show(p) - b.Debug.show(p) + 21 }")
  expect #[file.toString] "42"
  IO.FS.writeFile file (aliases ++ " fn main = () -> i32 {
    let p = m.Point.make(21); let n = a.Display.show(p); p.show() }")
  reject "模块限定调用不开放扩展" file "PRIVATE"
  IO.FS.writeFile file (aliases ++ " fn main = () -> i32 { m.Point.make(21).twice() }")
  expect #[file.toString] "42"
  IO.FS.writeFile file (aliases ++ " fn main = () -> i32 { m.Point.make(21).secret() }")
  reject "别名不能访问私有固有方法" file "PRIVATE"
  -- 同名的局部绑定遮蔽模块。字段点调用不能顺带获得私有方法或未开放的接口。
  let nested := aliases ++ " struct Outer { sub: m.Point }
    fn main = () -> i32 { let p = m.Point.make(21); let m = Outer(p); m.sub."
  IO.FS.writeFile file (nested ++ "twice() }")
  expect #[file.toString] "42"
  expect #["--native",file.toString] "42"
  for method in ["show", "secret"] do
    IO.FS.writeFile file (nested ++ method ++ "() }")
    reject ("嵌套字段不可见的方法 " ++ method) file "PRIVATE"
  IO.FS.writeFile file "let v = import!(std.collections.vec);
    fn main = () -> i32 {
      let made = v.Vec.try_new(i32, 2);
      match made {
        Ok(xs) => { if xs.len() == 0 {return 42;} return 0; }
        Err(_) => {return -1;}
      }
    }"
  expect #[file.toString] "42"

-- 移动和写回跨过模块边界，调用方仍须接受同一套资源检查。
private def ownership (src : FilePath) : IO Unit := do
  IO.FS.createDirAll src
  IO.FS.writeFile (src / "cells.ac") "pub fn renew = x: mut Owned(i32) -> () {
      x = heap.new(21); return (); }
    pub fn sum = (x: ref Owned(i32), y: ref Owned(i32)) -> i32 { add(x.read(), y.read()) }
    pub fn handoff = x: Owned(i32) -> Owned(i32) { x }"
  let file := src / "main.ac"
  let program := "import cells; fn main = () -> i32 {
    let a = heap.new(7); renew(a); let b = handoff(a); sum(b, b) }"
  IO.FS.writeFile file program
  expect #[file.toString] "42"
  expect #["--native",file.toString] "42"
  IO.FS.writeFile file (program.replace "sum(b, b)" "sum(a, b)")
  reject "移交后复用" file "MOVED"

private def invalid (src : FilePath) : IO Unit := do
  let file := src / "app" / "main.ac"
  IO.FS.writeFile (src / "red.ac") "pub fn tint = () -> i32 { 13 }"
  IO.FS.writeFile (src / "blue.ac") "pub fn tint = () -> i32 { 29 }"
  IO.FS.writeFile (src / "cycle.ac") "import loopback; pub fn value = () -> i32 { 42 }"
  IO.FS.writeFile (src / "loopback.ac") "import cycle;"
  IO.FS.createDirAll (src / "vendor")
  IO.FS.writeFile (src / "vendor" / "accord.toml") ""
  IO.FS.writeFile (src / "vendor" / "math.ac") "pub fn vendor_value = () -> i32 { 42 }"
  for (label,imports,why) in [
      ("循环","import cycle;","IMPORT: CYCLE"),
      ("缺少文件","import foo.absent;","IMPORT: MISSING"),
      ("跨子项目","import vendor.math;","IMPORT: ROOT"),
      ("重名","import red; import blue;","IMPORT"),
      ("重复导入","import foo.bar; import foo.bar;","IMPORT"),
      ("与前缀重复","import math;","IMPORT")] do
    IO.FS.writeFile file (imports ++ "\nfn main = () -> i32 { 42 }")
    reject label file why

-- 独立文件以当前目录为根。显式根可以让同名导入解析到另一个项目目录。
private def customRoot (root : FilePath) : IO Unit := do
  let dir := root / "client"
  IO.FS.createDirAll dir
  let file := (dir / "main.ac").toString
  IO.FS.writeFile (dir / "value.ac") "pub fn n = () -> i32 { 7 }"
  IO.FS.writeFile (root / "value.ac") "pub fn n = () -> i32 { 42 }"
  IO.FS.writeFile file "import value; fn main = () -> i32 { n() }"
  expect #[file] "7"
  expect #["--source-root",root.toString,file] "42"

-- 直接从分发目录生成导入，避免目录移动后只测试到过期的登记名。
private def catalog (file : FilePath) : IO Unit := do
  let internal := ["core.prelude","core.propagation","lang.declarations","lang.reflect_types","platform.dir_host"]
  let mut names := []
  for path in ← (FilePath.mk "stdlib").walkDir do
    if path.extension != some "ac" then continue
    let name := String.intercalate "." (path.withExtension "").components.tail
    IO.FS.writeFile file (s!"import std.{name}; " ++ "fn main = () -> i32 { 42 }")
    if internal.contains name then
      reject name file "IMPORT"
    else
      expect #["--check",file.toString] "OK"
      names := name :: names
  if names.isEmpty then throw (IO.userError "没有找到标准库源码")
  let imports := String.join (names.mergeSort.map fun name => s!"import std.{name};\n")
  IO.FS.writeFile file (imports ++ "fn main = () -> i32 { 42 }")
  expect #[file.toString] "42"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  catalog (dir / "catalog.ac")
  -- 本地依赖引入的标准模块不能把字面量操作泄漏给调用方。
  IO.FS.writeFile (dir / "labels.ac") "import std.text.str; pub fn label = () -> Str { \"猫\" }"
  let caller := dir / "labelsMain.ac"
  let body := "fn main = () -> i32 { if str.len(label()) == 3 { return 42; } 0 }"
  IO.FS.writeFile caller ("import labels; " ++ body)
  reject "str.len visibility" caller "PRIVATE"
  IO.FS.writeFile caller ("import labels; import std.text.string; " ++ body)
  expect #[caller.toString] "42"
  expect #["examples/imports/src/main.ac"] "42"
  project (dir / "src")
  visibility (dir / "src")
  macros (dir / "templates" / "src")
  methods (dir / "methods" / "src")
  methodScopes (dir / "methodScopes" / "src")
  ownership (dir / "ownership" / "src")
  invalid (dir / "src")
  customRoot (dir / "custom project")
  IO.println "Local imports OK: visibility, API, roots, headers, macros, tasks, methods, diamond, conflicts, interpreter and C11"
