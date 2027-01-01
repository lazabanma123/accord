import Lean.Data.Json

/-! 在仓库根目录下先运行 lake build accord。每次编辑后，用同参数的新进程核对完整输出。 -/
open System Lean

private def accord := (FilePath.mk ".lake" / "build" / "bin" /
  (if Platform.isWindows then "accord.exe" else "accord")).toString

private structure Session where
  args : Array String
  input : IO.FS.Handle
  output : IO.FS.Handle

-- 不能靠结束输入才能拿到上一条命令的响应。超时后由 withSession 回收子进程。
private def bounded {α} (label : String) (action : IO α) : IO α := do
  let deadline := (← IO.monoMsNow) + 15000
  let task ← IO.asTask action Task.Priority.dedicated
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) > deadline then throw (IO.userError s!"{label} 等待超时")
    IO.sleep 5
  IO.ofExcept task.get

private def withSession (args : Array String) (test : Session → IO Unit) (eof := false) : IO Unit := do
  let (input,child) ← (← IO.Process.spawn {
    cmd := accord, args := #["--incremental"] ++ args, stdin := .piped, stdout := .piped }).takeStdin
  try
    test ⟨args,input,child.stdout⟩
    unless eof do
      input.putStrLn "quit"
      input.flush
    let status ← bounded (if eof then "EOF" else "quit") child.wait
    unless status == 0 && (← child.stdout.readToEnd).isEmpty do
      throw (IO.userError s!"{args} 退出异常或多余响应，退出码 {status}")
  catch e =>
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait
    throw e

private def Session.request (s : Session) (label : String) (cmd := "build") : IO Json := do
  s.input.putStrLn cmd
  s.input.flush
  let line ← bounded label s.output.getLine
  let .ok json := Json.parse line
    | throw (IO.userError s!"{label} 无效响应 {line.take 200}")
  return json

private structure Build where
  code : String
  warnings : Array String
  hit : Bool
  parsedFiles : Nat
  reusedFiles : Nat
  loweredFunctions : Nat
  reusedFunctions : Nat
  deriving FromJson

private def Session.build (s : Session) (label : String) (hit := false) : IO Build := do
  let clean ← IO.Process.output {cmd := accord, args := s.args}
  let json ← s.request label
  unless clean.exitCode == 0 && !clean.stdout.isEmpty && (json.getObjVal? "ok").toOption == some (.bool true) do
    throw (IO.userError s!"{label} 应成功，单次 {clean.stderr}，增量 {json.compress.take 300}")
  let out : Build ← IO.ofExcept (fromJson? json)
  let code := if s.args.contains "--check" then out.code ++ "\n" else out.code
  unless clean.stdout.replace "\r\n" "\n" == code &&
      clean.stderr.replace "\r\n" "\n" == String.join (out.warnings.toList.map (· ++ "\n")) do
    throw (IO.userError s!"{label} 单次与增量的代码或警告不同 {clean.stderr} / {out.warnings}")
  unless out.hit == hit && (!hit || (out.parsedFiles == 0 && out.loweredFunctions == 0)) do
    throw (IO.userError s!"{label} 预期 hit={hit}，实际 {out.hit}，解析 {out.parsedFiles}，降级 {out.loweredFunctions}")
  return out

private def Session.reject (s : Session) (why : String) : IO Unit := do
  let clean ← IO.Process.output {cmd := accord, args := s.args}
  let json ← s.request why
  let err := (json.getObjValAs? String "error").toOption.getD ""
  let warnings ← IO.ofExcept (json.getObjValAs? (Array String) "warnings")
  let expected := String.join (warnings.toList.map (· ++ "\n")) ++ err ++ "\n"
  unless clean.exitCode != 0 && clean.stdout.isEmpty && err.contains why &&
      clean.stderr.replace "\r\n" "\n" == expected && (json.getObjVal? "ok").toOption == some (.bool false) &&
      (json.getObjVal? "code").toOption.isNone do
    throw (IO.userError s!"应拒绝 {why} 且诊断一致，单次 {clean.stderr}，增量 {json.compress.take 300}")

private def declarations (root : FilePath) : IO Unit := do
  IO.FS.createDirAll root
  let file := root / "main.ac"
  let lib := root / "generator.ac"
  IO.FS.writeFile file "import generator; emit!(value); fn main = () -> i32 { value() }"
  let source := "import std.lang.reflect;
    pub fn emit = name: Identifier -> Decl { return quote { fn #name = () -> i32 { 41 } }; }"
  IO.FS.writeFile lib source
  withSession #["--source-root",root.toString,"--emit-c",file.toString] fun s => do
    let prev ← s.build "首次导出声明"
    IO.FS.writeFile lib (source.replace "41" "42")
    let next ← s.build "等长改写公开宏体"
    unless next.parsedFiles == 2 && prev.code != next.code do
      throw (IO.userError "公开类型名不变时，宏体变化也必须使调用方重新展开")
    discard (s.build "改写后的快照可复用" true)
    IO.FS.writeFile lib (source.replace "pub fn" "fn")
    s.reject "MACRO:"

private def edits (root : FilePath) : IO Unit := do
  let app := root / "app"
  let file := app / "main.ac"
  let dep := root / "value.ac"
  IO.FS.createDirAll app
  let source := "import value; fn helper = () -> i32 { 20 } fn main = () -> i32 { add(base(), helper()) }"
  let base := "pub fn base = () -> i32 { 22 }"
  IO.FS.writeFile file source
  IO.FS.writeFile dep base
  withSession #["--source-root",root.toString,"--emit-c",file.toString] fun s => do
    let mut previous := (← s.build "首次构建").code
    discard (s.build "原样重建" true)
    let bad ← s.request "非法命令" "build wrong.exe"
    unless (bad.getObjValAs? Bool "ok").toOption == some false &&
        (bad.getObjValAs? String "error").toOption.any (·.contains "INCREMENTAL") do
      throw (IO.userError "非法命令未被拒绝")
    discard (s.build "请求失败后保留上次快照" true)
    -- 等长改写，既改依赖也改入口。同文件内未动的 main 也应复用。
    for (path,body) in [(dep,base.replace "22" "23"),(file,source.replace "20" "21")] do
      IO.FS.writeFile path body
      let out ← s.build s!"等长编辑 {path}"
      unless out.parsedFiles == 1 && out.reusedFiles == 1 && out.loweredFunctions == 1 &&
          out.reusedFunctions == 2 && out.code != previous do
        throw (IO.userError s!"{path} 等长编辑应只重新解析一个文件、降级一个函数")
      previous := out.code
    let reset ← s.request "清空" "reset"
    unless reset == Json.mkObj [("ok",.bool true)] do throw (IO.userError "reset 响应异常")
    let fresh ← s.build "清空后重建"
    unless fresh.parsedFiles == 2 && fresh.reusedFiles == 0 && fresh.loweredFunctions == 3 &&
        fresh.reusedFunctions == 0 do throw (IO.userError "reset 后应冷启动")
    IO.FS.removeFile dep
    s.reject "IMPORT: MISSING"
    IO.FS.writeFile dep ("import app.main; " ++ base)
    s.reject "IMPORT: CYCLE"
    IO.FS.writeFile dep (base.replace "pub " "")
    s.reject "PRIVATE"
    IO.FS.writeFile dep "pub fn base = n: i32 -> i32 { n }"
    s.reject "ARITY"
    IO.FS.writeFile dep "pub fn base = () -> i32 { let a = heap.new(1); let b = a; a.read() }"
    s.reject "MOVED"
    s.reject "MOVED"
    IO.FS.writeFile dep "pub fn base = () -> i32 { let a = 22; a = a; a }"
    let fixed ← s.build "修复后产生警告"
    unless fixed.warnings.any (·.contains "SELF_ASSIGN") do throw (IO.userError "缺失自赋值警告")
    discard (s.build "命中仍报告警告" true)
    -- 依赖展开消耗了预算，即使入口没改，也须按剩余预算重新解析。
    IO.FS.writeFile dep "fn seed = () -> Expr { quote { 22 } } pub fn base = () -> i32 { seed!() }"
    let expanded ← s.build "依赖引入宏"
    unless expanded.parsedFiles == 2 do throw (IO.userError "未按新 L2 预算解析入口")
    -- 去掉依赖公开的 T 后，入口中的 T 变为隐式类型参数，不能再直接公开该模板。
    IO.FS.writeFile dep "pub struct T { value: i32 }"
    IO.FS.writeFile file "import value; pub fn payload = x: T -> i32 { x.value } fn main = () -> i32 { 42 }"
    discard (s.build "公开类型 T")
    IO.FS.writeFile dep "pub struct U { value: i32 }"
    s.reject "API:"

private def headers (src : FilePath) : IO Unit := do
  let app := src / "app"
  let file := app / "main.ac"
  let near := app / "default.ach"
  IO.FS.createDirAll app
  let template := "fn number = () -> Expr { quote { 42 } }"
  IO.FS.writeFile (src / "default.ach") template
  IO.FS.writeFile file "fn main = () -> i32 { number!() }"
  withSession #["--emit-c",file.toString] fun s => do
    let original ← s.build "父目录宏"
    let canonical := "import std.numeric.int; " ++ template
    IO.FS.writeFile near canonical
    discard (s.build "最近前缀导入标准库")
    IO.FS.writeFile near ("import std.int; " ++ template)
    s.reject "IMPORT"
    IO.FS.writeFile near canonical
    discard (s.build "恢复完整导入路径" true)
    IO.FS.writeFile near (template.replace "42" "43")
    let localOut ← s.build "新增最近前缀"
    unless localOut.code != original.code do throw (IO.userError "最近前缀未生效")
    IO.FS.writeFile near ""
    s.reject "MACRO"
    IO.FS.removeFile near
    let restored ← s.build "删除最近前缀"
    unless restored.code == original.code do throw (IO.userError "父目录前缀未恢复")

-- 包内的文件和导入文字都没变时，清单也能把同一条边指向不同源码根。
private def packages (root : FilePath) : IO Unit := do
  for name in ["app","rope","first","other"] do
    IO.FS.createDirAll (root / name / "src")
    IO.FS.writeFile (root / name / "accord.toml") ""
  let manifest := fun (name : String) => "[dependencies]\ntree = { path = '../" ++ name ++ "' }"
  let config := root / "rope" / "accord.toml"
  let file := root / "app" / "src" / "main.ac"
  IO.FS.writeFile (root / "app" / "accord.toml") "[dependencies]\nrope = { path = '../rope' }"
  IO.FS.writeFile file "import rope.text; fn main = () -> i32 { count() }"
  IO.FS.writeFile (root / "rope" / "src" / "text.ac")
    "let t = import!(tree.value); pub fn count = () -> i32 { t.n() }"
  IO.FS.writeFile config (manifest "first")
  IO.FS.writeFile (root / "first" / "src" / "value.ac") "pub fn n = () -> i32 { 41 }"
  let other := root / "other" / "src" / "value.ac"
  IO.FS.writeFile other "pub fn n = () -> i32 { 42 }"
  withSession #["--emit-c",file.toString] fun s => do
    let old ← s.build "首次读取包依赖"
    discard (s.build "相同包闭包" true)
    IO.FS.writeFile config (manifest "other")
    let next ← s.build "仅替换传递依赖的相对路径"
    unless old.code != next.code && next.reusedFiles == 2 do
      throw (IO.userError "换包后没有正确复用未变文件或仍沿用旧代码")
    IO.FS.writeFile config (manifest "app")
    s.reject "IMPORT: PACKAGE: CYCLE"
    IO.FS.writeFile config (manifest "other")
    discard (s.build "修复清单后复用正确快照" true)
    IO.FS.writeFile other "pub fn n = () -> i32 { 43 }"
    let changed ← s.build "传递依赖内容变化"
    unless changed.code != next.code do throw (IO.userError "包内源文件修改未生效")
    IO.FS.writeFile config ""
    s.reject "IMPORT: MISSING"
  -- 入口和清单不动。传递依赖只改私有 C 结构的声明，热构建也必须更新头文件。
  IO.FS.writeFile config (manifest "other")
  IO.FS.writeFile file "import rope.text; pub fn answer = () -> i32 { count() }"
  let source := "repr(C) struct Frame { word: i32 } impl Copy for Frame {}
    extern \"C\" fn send_frame: (Frame) -> i32 with Gui;
    pub fn n = () -> i32 { send_frame(Frame(42)) }"
  IO.FS.writeFile other source
  withSession #["--allow","Gui","--export-host","--emit-header",file.toString] fun s => do
    let old ← s.build "包内私有 C 结构"
    discard (s.build "复用 C 结构" true)
    IO.FS.writeFile other (source.replace "Frame" "Block")
    let next ← s.build "仅重命名内部结构"
    unless old.code.contains "accord_record_Frame" && next.code.contains "accord_record_Block" &&
        !next.code.contains "accord_record_Frame" do
      throw (IO.userError "头文件使用了旧的结构名")
    discard (s.build "复用新结构" true)

private def permissions (file : FilePath) : IO Unit := do
  let tasks := "import std.concurrency.task; fn inc = n: i32 -> i32 { add(n, 1) }
    fn main = () -> i32 { let n = 41; let j = task.spawn(inc, n); let x = task.result(j); x }"
  IO.FS.writeFile file "fn main = () -> i32 { 42 }"
  withSession #["--check",file.toString] (eof := true) fun s => do
    unless (← s.build "普通检查").code == "OK" do throw (IO.userError "--check 应返回 OK")
    IO.FS.writeFile file tasks
    s.reject "CAPABILITY"
  withSession #["--allow","Thread","--emit-c",file.toString] fun s => do
    discard (s.build "Thread 授权")
    discard (s.build "复用 Thread" true)
    -- 保持签名和 main 不变，仅改变被调函数内的授权要求。
    let api := "extern \"C\" fn read_input: () -> i32 with IO mock const 42;
      fn helper = () -> i32 { 42 } fn main = () -> i32 { helper() }"
    IO.FS.writeFile file api
    discard (s.build "未触达 IO")
    IO.FS.writeFile file (api.replace "{ 42 }" "{ read_input() }")
    s.reject "CAPABILITY"
  withSession #["--host","examples/hosts/input.c","--emit-c","examples/self-move.ac"] fun s => do
    s.reject "C11:"
  let host := file.withExtension "c"
  let adapter := "int32_t accord_host_read_input(void) { return 11; }"
  IO.FS.writeFile host adapter
  withSession #["--allow","IO","--host",host.toString,"--emit-c",file.toString] fun s => do
    let old ← s.build "指定宿主"
    IO.FS.writeFile host (adapter.replace "11" "12")
    let new ← s.build "仅修改宿主"
    unless old.code != new.code do throw (IO.userError "仍使用旧宿主")
    IO.FS.removeFile host
    s.reject (host.fileName.getD ".c")
    IO.FS.writeFile host adapter
    discard (s.build "恢复宿主")

private def exports (file : FilePath) : IO Unit := do
  for mode in ["--emit-header","--emit-lib"] do
    IO.FS.writeFile file "pub fn answer = () -> i32 { 42 }"
    withSession #[mode,file.toString] fun s => do
      discard (s.build mode)
      discard (s.build mode true)
      IO.FS.writeFile file "pub fn bad = p: Owned(i32) -> () { () }"
      s.reject "EXPORT"
    let hosted := "extern \"C\" fn controls: () -> i32 with IO;
      pub fn control = () -> i32 { controls() }"
    IO.FS.writeFile file hosted
    withSession #["--allow","IO","--export-host",mode,file.toString] fun s => do
      discard (s.build "可信回调")
      discard (s.build "可信回调热构建" true)
      IO.FS.writeFile file (hosted.replace "with IO" "with Other")
      s.reject "CAPABILITY"
    IO.FS.writeFile file "pub fn answer = () -> i32 { 42 }"
    withSession #["--allow","IO","--freestanding",mode,file.toString] fun s => do
      discard (s.build "无宿主导出")
      IO.FS.writeFile file hosted
      s.reject "FREESTANDING"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  edits (dir / "local project")
  declarations (dir / "declarations")
  headers (dir / "src")
  packages (dir / "packages")
  permissions (dir / "entry.ac")
  exports (dir / "lib.ac")
  IO.println "Incremental CLI OK: edits, reset, imports, packages, macros, warnings, recovery, grants, host, exports"
