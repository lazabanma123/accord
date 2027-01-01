import Accord.Source

/-! 同时检查实际加载的模块身份和用户运行的 CLI。运行前执行 lake build accord。 -/
open System

private def cli (file : FilePath) (options : Array String := #[]) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString,
                     args := options.push file.toString}

private def expect (file : FilePath) (options : Array String := #[]) (value := "42") : IO Unit := do
  let out ← cli file options
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == value do
    throw (IO.userError s!"{file} {options} 预期 {value}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def reject (file : FilePath) (why : String) (detail := "") : IO Unit := do
  for mode in ["--check","--emit-c"] do
    let out ← cli file #[mode]
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains why && out.stderr.contains detail do
      throw (IO.userError s!"{mode} 应拒绝 {why} {detail}，实际 {out.exitCode} {out.stdout.take 100}{out.stderr}")

private def initPackage (dir : FilePath) (deps := "") : IO FilePath := do
  IO.FS.createDirAll (dir / "src")
  IO.FS.writeFile (dir / "accord.toml") deps
  return dir / "src"

private def diamond (dir : FilePath) : IO Unit := do
  let app ← initPackage (dir / "editor") "[dependencies]
    rope = { path = '../rope' }
    view = { path = '../render view' }"
  let rope ← initPackage (dir / "rope") "[dependencies]\nbase = { path = '../sumtree' }"
  let view ← initPackage (dir / "render view") "[dependencies]\ntree = { path = '../sumtree/.' }"
  let tree ← initPackage (dir / "sumtree")
  -- 上级前缀不进入包，两份 util 与相同的私有函数按各自的作用域解析。
  IO.FS.writeFile (dir / "default.ach") "@"
  IO.FS.writeFile (tree / "default.ach") "fn seed = () -> Expr { quote { 20 } }"
  IO.FS.writeFile (tree / "value.ac") "pub fn start = () -> i32 { seed!() }"
  IO.FS.writeFile (rope / "util.ac") "import base.value;
    fn finish = x: i32 -> i32 { x + 1 } pub fn get = () -> i32 { finish(start()) }"
  IO.FS.writeFile (view / "util.ac") "let m = import!(tree.value);
    fn finish = x: i32 -> i32 { x - 1 } pub fn get = () -> i32 { finish(m.start()) }"
  IO.FS.writeFile (rope / "api.ac") "import util; pub fn height = () -> i32 { get() }"
  IO.FS.writeFile (view / "api.ac") "import util; pub fn width = () -> i32 { get() }"
  IO.FS.writeFile (app / "util.ac") "pub fn get = () -> i32 { 2 }"
  let file := app / "main.ac"
  let source := "import rope.api; import view.api; import util;
    fn main = () -> i32 { height() + width() + get() }"
  IO.FS.writeFile file source
  let src ← Accord.SourceText.load file
  unless src.modules.size == 6 && (src.modules.filter (·.2.file.endsWith "value.ac")).size == 1 do
    throw (IO.userError s!"菱形依赖未去重 {src.modules.map Prod.fst}")
  expect file
  expect file #["--native"]
  expect file #["--source-root",app.toString]
  IO.FS.writeFile file "let a = import!(rope.util);
    fn main = () -> i32 { let b = import!(view.util); a.get() - b.get() + 40 }"
  expect file
  IO.FS.writeFile file "let a = import!(rope.util); fn main = () -> i32 { a.finish(42) }"
  reject file "PRIVATE" "finish"
  IO.FS.writeFile file "import rope.util; import view.util; fn main = () -> i32 { get() }"
  reject file "IMPORT" "get"
  IO.FS.writeFile file ("import base.value; " ++ source)
  reject file "IMPORT: MISSING" "base.value"
  IO.FS.writeFile (rope / "api.ac") "import view.util; pub fn height = () -> i32 { get() }"
  IO.FS.writeFile file source
  reject file "IMPORT: MISSING" "view.util"
  IO.FS.writeFile (rope / "api.ac") "import api; pub fn height = () -> i32 { 21 }"
  reject file "IMPORT: CYCLE" "api"

-- 声明生成器、纯 quote 声明模板和不透明句柄通过普通路径依赖组合。
private def declarations (dir : FilePath) : IO Unit := do
  let app ← initPackage (dir / "client") "[dependencies]\nkit = { path = '../provider' }"
  let lib ← initPackage (dir / "provider")
  let file := app / "main.ac"
  let macros := "import std.lang.reflect;
    fn hidden = () -> Decl { quote { fn secret = () -> i32 { 0 } } }
    pub fn twice = name: Identifier -> T: Type -> Decl {
      return quote { fn #name = x: #T -> i32 { readKey(x) + readKey(x) } };
    }
    pub fn answer = () -> Decl { quote { fn seed = () -> i32 { 21 } } }"
  IO.FS.writeFile (lib / "rules.ac") macros
  IO.FS.writeFile (lib / "keys.ac") "
    pub opaque struct Key { number: i32 }
    impl Copy for Key {}
    pub fn makeKey = n: i32 -> Key { Key(n) }
    pub fn readKey = k: Key -> i32 { k.number }"
  IO.FS.writeFile (lib / "wrap.ac") "import rules; answer!(); pub fn wrapped = () -> i32 { seed() }"
  let client := "import kit.rules; import kit.keys;
    answer!(); twice!(sum, Key);
    fn main = () -> i32 { let k = makeKey(seed()); sum(k) }"
  IO.FS.writeFile file client
  expect file
  expect file #["--native"]
  IO.FS.writeFile file "import kit.wrap; fn main = () -> i32 { wrapped() + wrapped() }"
  expect file
  for (src,reason) in [
      ("import kit.rules; hidden!();", "MACRO:"),
      ("import kit.wrap; answer!();", "MACRO:"),
      ("let m = import!(kit.rules); answer!();", "MACRO:"),
      ("import kit.rules; fn answer = () -> Decl { quote { struct X { n: i32 } } }", "DUPLICATE:"),
      ("import kit.rules; twice!(sum, HiddenType);", "TYPE:"),
      ("import kit.keys; impl Copy for Key {}", "PRIVATE:")] do
    IO.FS.writeFile file (src ++ " fn main = () -> i32 { 0 }")
    reject file reason
  -- 展开后的访问在调用方检查，声明宏不能给调用方授权。
  IO.FS.writeFile (lib / "rules.ac") (macros.replace "readKey(x) + readKey(x)" "x.number")
  IO.FS.writeFile file client
  reject file "PRIVATE:"

private def boundaries (dir : FilePath) : IO Unit := do
  let dep := "[dependencies]\nlib = { path = '../lib' }"
  let app ← initPackage (dir / "app") dep
  let lib ← initPackage (dir / "lib")
  let file := app / "main.ac"
  let build := fun (s : String) => IO.FS.writeFile file s
  let config := dir / "app" / "accord.toml"
  -- 同一包的两个别名必须产生同一种 Point，不能把同一模块开放两次。
  IO.FS.writeFile config (dep ++ "\nother = { path = '../lib/.' }")
  IO.FS.writeFile (lib / "point.ac") "pub struct Point { n: i32 }
    pub fn make = n: i32 -> Point { Point(n) }
    pub fn twice = p: ref Point -> i32 { p.n * 2 }"
  build "let a = import!(lib.point); let b = import!(other.point);
    fn main = () -> i32 { let p = a.make(21); b.twice(p) }"
  expect file
  build "import lib.point; import other.point; fn main = () -> i32 { 42 }"
  reject file "IMPORT" "重复导入"
  IO.FS.writeFile config dep
  IO.FS.writeFile (lib / "cell.ac") "pub fn take = x: Owned(i32) -> Owned(i32) { x }"
  let program := "import lib.cell; fn main = () -> i32 {
    let a = heap.new(42); let b = take(a); b.read() }"
  build program
  expect file
  build (program.replace "b.read()" "a.read()")
  reject file "MOVED"
  IO.FS.writeFile (lib / "external.ac") "extern \"C\" fn input: () -> i32 with IO mock const 42;
    pub fn value = () -> i32 { input() }"
  build "import lib.external; fn main = () -> i32 { value() }"
  reject file "CAPABILITY" "IO"
  expect file #["--allow","IO"]
  build "import lib; fn main = () -> i32 { 42 }"
  reject file "IMPORT: PACKAGE" "lib"
  discard (initPackage (lib / "nested"))
  IO.FS.writeFile (lib / "nested" / "leak.ac") "pub fn value = () -> i32 { 42 }"
  build "import lib.nested.leak; fn main = () -> i32 { value() }"
  reject file "IMPORT: ROOT" "lib.nested.leak"
  build "fn main = () -> i32 { 42 }"
  -- 清单本身有环时，空入口也应被拒绝。
  IO.FS.writeFile (dir / "lib" / "accord.toml") "[dependencies]\napp = { path = '../app' }"
  reject file "IMPORT: PACKAGE: CYCLE" "lib"
  IO.FS.writeFile (dir / "lib" / "accord.toml") ""
  IO.FS.createDirAll (dir / "missing")
  IO.FS.createDirAll (dir / "empty")
  IO.FS.writeFile (dir / "empty" / "accord.toml") ""
  for (manifest,why) in [
      (dep.replace "lib =" "std =", "std"),
      (dep.replace "lib =" "my-lib =", "my-lib"),
      (dep.replace "path =" "git =", "path"),
      (dep.replace "}" ", version = '1' }", "path"),
      (dep.replace "../lib" "../missing", "缺少 accord.toml"),
      (dep.replace "../lib" "../empty", "缺少源码目录"),
      (dep.replace "../lib" "", "path"),
      (dep.replace "}" "", "accord.toml:2:"),
      (dep ++ "\nlib = { path = '../lib' }", "accord.toml:3:")] do
    IO.FS.writeFile config manifest
    reject file "IMPORT: PACKAGE" why
  IO.FS.writeFile config dep
  IO.FS.createDirAll (app / "lib")
  reject file "IMPORT: PACKAGE" "重名"

-- 同一包中的两个宿主函数共用私有结构。由 C 改数组后按值送回，再交给另一个宿主函数。
private def packet := r#"repr(C) struct Packet { tag: i32, words: Array(i32, 2) }
impl Copy for Packet {}
extern "C" fn fill_a: (Packet) -> Packet with Gui;
extern "C" fn read_a: (Packet) -> i32 with Gui;
pub fn run_a = () -> i32 {
    let data: Array(i32, 2) = array_repeat(2, 21);
    let p = fill_a(Packet(0, data));
    read_a(p)
}"#

private def host := r#"
accord_record_Packet accord_host_fill_a(accord_record_Packet p) {
    p.tag = p.words[0] + p.words[1];
    p.words[1] = 7;
    return p;
}
int32_t accord_host_read_a(accord_record_Packet p) {
    return p.words[0] == 21 && p.words[1] == 7 ? p.tag : -1;
}
"#

private def checkHost (file : FilePath) (options : Array String) (code : UInt32)
    (parts : List String) : IO String := do
  let out ← cli file options
  let stream := if code == 0 then out.stdout else out.stderr
  unless out.exitCode == code && parts.all (stream.contains ·) &&
      (code == 0 || out.stdout.isEmpty) && !stream.contains "#mod#" do
    throw (IO.userError s!"{file} {options} 预期 {code} {parts}，实际 {out.exitCode} {stream.take 500}")
  return stream

private def packageHost (dir : FilePath) : IO Unit := do
  let deps := "[dependencies]\na = { path = '../first' }\nb = { path = '../second' }"
  let app ← initPackage (dir / "app") deps
  let a := (← initPackage (dir / "first")) / "one.ac"
  let b := (← initPackage (dir / "second")) / "two.ac"
  let adapter := dir / "host.c"
  let exe := app / "main.ac"
  let lib := app / "lib.ac"
  let snapshot := dir / "api.json"
  let native := #["--allow","Gui","--host",adapter.toString]
  let exportHost := #["--allow","Gui","--export-host"]
  IO.FS.writeFile a packet
  IO.FS.writeFile adapter host
  IO.FS.writeFile exe "import a.one; fn main = () -> i32 { run_a() }"
  discard <| checkHost exe #["--check"] 1 ["CAPABILITY","Gui"]
  discard <| checkHost exe #["--allow","Gui","--emit-c"] 1 ["--host"]
  expect exe (native.push "--native")
  IO.FS.writeFile exe "let m = import!(a.one); fn main = () -> i32 { m.run_a() }"
  expect exe (native.push "--native")
  IO.FS.writeFile exe "let m = import!(a.one); fn main = () -> i32 { m.read_a() }"
  discard <| checkHost exe #["--allow","Gui","--check"] 1 ["PRIVATE","read_a"]
  IO.FS.writeFile exe "let m = import!(a.one); fn main = () -> i32 {
    let words: Array(i32, 2) = array_repeat(2, 0); let p = m.Packet(0, words); 0 }"
  discard <| checkHost exe #["--allow","Gui","--check"] 1 ["PRIVATE","Packet"]
  let entry := "import a.one; pub fn answer = () -> i32 { run_a() }"
  let layout := "repr(C) Packet size=12 align=4 tag@0 words@4"
  IO.FS.writeFile lib entry
  discard <| checkHost lib #["--layout"] 0 [layout]
  IO.FS.writeFile snapshot (← checkHost lib #["--api"] 0 [layout,"fill_a(Packet) -> Packet with Gui"])
  let header ← checkHost lib (exportHost.push "--emit-header") 0
    ["accord_record_Packet accord_host_fill_a","accord_host_read_a","int32_t words[2]"]
  unless (header.splitOn "typedef struct accord_record_Packet ").length == 2 do
    throw (IO.userError "同一私有结构应只声明一次")
  discard <| checkHost lib (exportHost.push "--emit-lib") 0 ["ac_to_Packet","offsetof(accord_record_Packet, words)"]
  -- 仅修改依赖别名，ABI 和契约不变。修改字段符号或能力则必须提示。
  IO.FS.writeFile (dir / "app" / "accord.toml") (deps.replace "a =" "renamed =")
  IO.FS.writeFile lib (entry.replace "a.one" "renamed.one")
  unless (← checkHost lib (exportHost.push "--emit-header") 0 []) == header do
    throw (IO.userError "依赖别名改变了 C 头文件")
  let renamed := dir / "renamed.json"
  IO.FS.writeFile renamed (← checkHost lib #["--api"] 0 [layout])
  expect renamed #["--api-diff",snapshot.toString] "OK"
  for (change,why) in [(packet.replace "tag: i32" "tag: u32","tag=u32"),
                       (packet.replace "with Gui" "with IO","capabilities +IO")] do
    IO.FS.writeFile a change
    discard <| checkHost lib #["--check-api",snapshot.toString] 1 ["API_BREAK",why]
  IO.FS.writeFile a packet
  IO.FS.writeFile (dir / "app" / "accord.toml") deps
  -- 另一个包声明同名结构，即使字段完全相同也不能合并。只导入而不可达时不冲突。
  let imports := "import a.one; import b.two; "
  let both := "() -> i32 { run_a() + run_b() }"
  let clash := ["C 类型名 accord_record_Packet 重复","one.ac:1:16","two.ac:1:16"]
  let second := packet.replace "_a" "_b"
  for other in [second,second.replace "tag: i32" "tag: i64"] do
    IO.FS.writeFile b other
    IO.FS.writeFile exe (imports ++ "fn main = () -> i32 { run_a() }")
    expect exe (native.push "--native")
    IO.FS.writeFile exe (imports ++ "fn main = " ++ both)
    expect exe #["--allow","Gui","--check"] "OK"
    discard <| checkHost exe (native.push "--emit-c") 1 clash
    IO.FS.writeFile lib (imports ++ "pub fn answer = " ++ both)
    for mode in ["--emit-header","--emit-lib"] do
      discard <| checkHost lib (exportHost.push mode) 1 clash
  IO.FS.writeFile lib (entry ++ "\nrepr(C) struct Packet { x: i32 }
    impl Copy for Packet {} pub fn echo = p: Packet -> Packet { p }")
  for mode in ["--emit-header","--emit-lib"] do
    discard <| checkHost lib (exportHost.push mode) 1
      ["C 类型名 accord_record_Packet 重复","one.ac:1:16","lib.ac:2:16"]

def main : IO Unit := do
  let entry := FilePath.mk "examples/packages/editor/src/main.ac"
  expect entry #["--check"] "OK"
  expect entry
  expect entry #["--native"]
  IO.FS.withTempDir fun dir => do
    diamond (dir / "workspace")
    boundaries (dir / "boundaries")
    declarations (dir / "declarations")
    packageHost (dir / "host")
  IO.println "Local packages OK: aliases, diamond, roots, visibility, public declarations, resource checks, interpreter, C11 and host ABI"
