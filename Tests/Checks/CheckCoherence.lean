import Std

/-! 用独立源文件确认同一实现不能被覆盖，且普通接口不会赋予隐式复制或清理行为。 -/
open System

private def cli (file : FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / (if Platform.isWindows then "accord.exe" else "accord")).toString
    args := args.push file.toString
  }

private def accept (file : FilePath) (src : String) (released := false) : IO Unit := do
  IO.FS.writeFile file src
  let trace ← cli file #["--trace"]
  let events := trace.stderr.splitOn "\n"
  let drops := events.filter (·.startsWith "Call #impl[Release,")
  unless trace.exitCode == 0 && trace.stdout.trimAscii.toString == "42" &&
      drops.length == (if released then 1 else 0) && !events.any (·.startsWith "Call #impl[MyRelease,") do
    throw (IO.userError s!"{src}\n{trace.stdout}{trace.stderr}")
  let out ← cli file #["--native"]
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == "42" do
    throw (IO.userError s!"{src}\n{out.stdout}{out.stderr}")

private def reject (file : FilePath) (src why : String) : IO Unit := do
  IO.FS.writeFile file src
  for mode in ["--check","--emit-c"] do
    let out ← cli file #[mode]
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains (why ++ ":") do
      throw (IO.userError s!"{src}\n{mode} 预期 {why}，得到 {out.exitCode} {out.stdout.take 80} {out.stderr}")

def main : IO Unit := IO.FS.withTempDir fun root => do
  let dir := root / "src"
  IO.FS.createDirAll dir
  let file := dir / "main.ac"
  let entry := " fn main = () -> i32 { 42 }"
  let point := "struct Point { n: i32 } "
  let duplicate := "fn main = () -> i32 { let x = Point(21); let y = x; x.n + y.n }"
  accept file (point ++ "impl Copy for Point {} " ++ duplicate)
  reject file (point ++ "interface MyCopy {} impl MyCopy for Point {} " ++ duplicate) "MOVED"
  reject file ("interface Copy {} " ++ point ++ "impl Copy for Point {} " ++ duplicate) "COPY"
  let release := "impl Release for Point { fn release = x: Point -> () {} } "
  let ticket := "struct Point { n: Owned(i32) } "
  let use := "fn main = () -> i32 { let x = Point(heap.new(42)); 42 }"
  let my := "interface MyRelease { fn release: Self -> (); } " ++ release.replace "impl Release" "impl MyRelease"
  accept file ("import std.core.release; " ++ ticket ++ release ++ use) true
  accept file (ticket ++ my ++ use)
  -- 两个接口的方法名相同。清理点只能调用正式实现，且只能调用一次。
  accept file ("import std.core.release; " ++ ticket ++ my ++ release ++ use) true
  reject file ("interface Release { fn release: Self -> (); } " ++ ticket ++ release ++ use) "RELEASE"

  -- 空接口也参与检查，不能等到首次调用方法才发现重复。
  let pair := "interface Mark {} struct Pair(T,U) { a: T, b: U } "
  let template := "impl Mark for Pair(T,U) {} "
  let concrete := "impl Mark for Pair(i32,Bool) {} "
  accept file (pair ++ concrete ++ "impl Mark for Pair(Bool,i32) {} " ++ entry)
  reject file (pair ++ concrete ++ concrete ++ entry) "DUPLICATE"
  reject file (pair ++ template ++ concrete ++ entry) "DUPLICATE"
  reject file (pair ++ concrete ++ template ++ entry) "DUPLICATE"
  reject file (pair ++ "impl Mark for Pair(T,i32) {} " ++ entry) "INTERFACE"
  reject file ("import std.lang.contract; " ++ pair ++
    "impl Mark for Pair(T,U) restrict!(Copy,T) {} impl Mark for Pair(T,U) restrict!(Copy,U) {} " ++ entry)
    "DUPLICATE"

  -- 两个互不导入的模块仍然会出现在同一程序里，改换导入顺序不能改变行为。
  IO.FS.writeFile (dir / "model.ac") ("pub " ++ point ++ "pub interface Mark {}")
  for name in ["first","second"] do
    IO.FS.writeFile (dir / (name ++ ".ac")) "import model; impl Mark for Point {}"
  accept file ("import first;" ++ entry)
  for imports in ["import first; import second;", "import second; import first;"] do
    reject file (imports ++ entry) "DUPLICATE"
  reject file ("import model; impl Copy for Point {} " ++ duplicate) "PRIVATE"
  reject file ("import model; import std.core.release; " ++ release ++ entry) "PRIVATE"
  reject file ("import std.collections.vec; impl Copy for Vec(T) {} " ++ entry) "PRIVATE"
  IO.println "Coherence OK: Copy, Release, generic heads, disjoint cases and module ownership"
