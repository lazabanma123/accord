import Std

/-! 用真实 CLI 和临时目录验证文件选择、诊断及各模式走同一入口。 -/
open System

private def run (args : Array String) (code : UInt32) (strings : List String) (events : List String := []) : IO String := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  let out ← IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args }
  let stream := if code == 0 then out.stdout else out.stderr
  unless out.exitCode == code && strings.all (stream.contains ·) &&
      events.all (out.stderr.contains ·) &&
      (code == 0 || out.stdout.isEmpty) do
    throw (IO.userError s!"{args}: expected {code} {strings} trace {events}, got {out.exitCode} {out.stdout}{out.stderr}")
  return out.stdout

private def expect (args : Array String) (code : UInt32) (strings : List String) : IO Unit :=
  discard (run args code strings)

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let src := tmp / "src"
  let parent := src / "audio"
  let sub := parent / "effects"
  let file := sub / "entry.ac"
  let path := file.toString
  let hdr := src / "default.ach"
  let localFile := parent / "default.ach"
  IO.FS.createDirAll sub
  IO.FS.writeFile (tmp / "default.ach") "not valid Accord"
  IO.FS.writeFile file "fn main = () -> i32 {42}"
  expect #[path] 0 ["42"]
  -- 父级文件末尾的注释不能吞掉子文件。主文件的行号也不应包含前缀。
  IO.FS.writeFile hdr "pub fn answer = () -> i32 {42} // no newline"
  IO.FS.writeFile file "fn main = () -> i32 { answer () }"
  expect #["--check",path] 0 ["OK"]
  expect #["--trace",path] 0 ["42"]
  expect #["--heap-limit","0",path] 0 ["42"]
  expect #["--emit-c",path] 0 ["int main(void)"]
  expect #["--api",hdr.toString] 0 ["answer"]
  let api ← run #["--api",path] 0 ["answer"]
  let json := (sub / "api.json").toString
  IO.FS.writeFile json api
  expect #["--check-api",json,path] 0 ["OK"]
  IO.FS.writeFile localFile "pub fn answer = () -> i32 {17}"
  expect #[path] 0 ["17"]
  IO.FS.writeFile hdr "invalid!"
  expect #[path] 0 ["17"]
  IO.FS.writeFile localFile ""
  expect #["--check",path] 1 ["entry.ac:1:", "answer"]
  IO.FS.writeFile file "fn main = () -> i32 {7}"
  expect #[path] 0 ["7"]
  expect #["--check-api",json,path] 1 ["API_BREAK","answer"]
  IO.FS.removeFile localFile
  expect #["--check",path] 1 ["default.ach:1:1:", "MACRO"]
  expect #["--api-diff",json,json] 0 ["OK"]
  expect #["--source-root",parent.toString,"--check",path] 0 ["OK"]
  IO.FS.createDirAll (src / "outside")
  expect #["--source-root",(src / "outside").toString,"--check",path] 2 ["SOURCE_ROOT"]
  -- 子项目不得隐式加载父项目的前缀。
  IO.FS.writeFile (parent / "accord.toml") ""
  expect #[path] 0 ["7"]
  expect #["--source-root",src.toString,path] 0 ["7"]
  IO.FS.removeFile (parent / "accord.toml")
  IO.FS.writeFile hdr "fn answer = () -> i32 {42}"
  IO.FS.writeFile file "fn main = () -> i32 {answer ()}"
  expect #["--source-root",parent.toString,"--check",path] 1 ["UNBOUND"]
  expect #["--source-root",src.toString,path] 0 ["42"]
  IO.FS.writeFile file "fn main = () -> i32 {7}"
  IO.FS.writeFile hdr "\n@"
  expect #["--api",path] 1 ["default.ach:2:1:", "无法识别"]
  IO.FS.writeFile hdr "fn main = () -> i32 {3}"
  expect #["--check",path] 1 ["entry.ac:1:4:", "DUPLICATE"]
  IO.FS.writeFile hdr "import std.lang.contract;\nfn require_positive = x: i32 -> i32 requires! (x > 0) {x}"
  IO.FS.writeFile file "\nfn main = () -> i32 {require_positive 0}"
  expect #["--emit-c",path] 1 ["entry.ac:2:", "LIR:"]
  IO.FS.writeFile file "fn main = () -> i32 {7}"
  IO.FS.writeFile hdr "import std.lang.contract;\nfn f = x: i32 -> i32 ensures! (out > 0) {0}"
  expect #["--api",path] 1 ["default.ach:2:", "LIR:"]
  IO.FS.writeFile hdr "repr(C) struct Frame { value: i32 }"
  expect #["--layout",path] 0 ["Frame size=4"]
  IO.FS.writeFile hdr "extern \"C\" fn opaque: i32 -> i32 with Audio mock identity;"
  IO.FS.writeFile file "fn main = () -> i32 {opaque 7}"
  expect #["--trust",path] 0 ["opaque","Audio"]
  expect #["--check",path] 1 ["CAPABILITY"]
  expect #["--allow","Audio",path] 0 ["7"]
  -- 前缀提供宏和依赖类型，正文提供两个同名绑定。展开后的位置仍指向原始文件。
  IO.FS.writeFile hdr "import std.lang.di;\ninject! (value,i32);"
  IO.FS.writeFile file "pub fn get = () -> i32 { value }\nfn main = () -> i32 {
    let value = 42; { let value = 7; if (get ()) != 7 { return -1; } } get () }"
  expect #[path] 0 ["42"]
  expect #["--api",path] 0 ["get","update i32"]
  IO.FS.writeFile file "fn get = () -> i32 { value }\nfn main = () -> i32 { let f = get; 42 }"
  expect #["--check",path] 1 ["default.ach:2:1:", "entry.ac:2:31:", "REFLECT"]
  -- 同一段普通函数，既可由显式 main 调用，也可由最近的目录前缀接入池。
  let program := "fn increment = x: i32 -> i32 { add x 1 }
fn program = () -> i32 { increment (increment 40) }"
  IO.FS.writeFile file program
  IO.FS.writeFile hdr "import std.forbidden.gc;\nsummon_garbage_collector!;"
  expect #["--heap-limit","10",path] 0 ["42"]
  expect #["--heap-limit","9",path] 1 ["OOM:"]
  let value ← run #["--trace",path] 0 [] ["Call #impl[Add,Gc].add","Call gc_collect","F heap"]
  unless value.trimAscii.toString == "42" do throw (IO.userError s!"unexpected value: {value}")
  let trust ← run #["--trust",path] 0 ["Alloc"]
  unless trust.trimAscii.toString == "{\"trusted\": [], \"capabilities\": [\"Alloc\"]}" do
    throw (IO.userError s!"unexpected trust: {trust}")
  IO.FS.writeFile localFile "fn main = () -> i32 { program () }"
  expect #["--heap-limit","0",path] 0 ["42"]
  IO.println "Header CLI OK"
