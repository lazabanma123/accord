import Accord.Backend.Native

/-! 两次调用 CLI 原样保存头和库，再把独立 C 调用方与库分别编译、链接。 -/
open System Accord.Native

private def fixtures := FilePath.mk "Tests" / "fixtures"

private def cli (mode : String) (file : FilePath) (flags : Array String := #[]) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args := flags ++ #[mode,file.toString]}

private def emit (dir : FilePath) : IO Unit := do
  for (mode,file) in [("--emit-header","accord-api.h"),("--emit-lib","library.c")] do
    let out ← cli mode (fixtures / "export-chip8.ac")
    unless out.exitCode == 0 && !out.stdout.isEmpty do
      throw (IO.userError s!"{mode} 导出失败 {out.exitCode} {out.stderr}")
    if mode == "--emit-header" && out.stdout.contains " draw(" then
      throw (IO.userError "私有函数 draw 泄漏到头文件")
    IO.FS.writeFile (dir / file) out.stdout
    for (code,source) in [
        ("EXPORT","pub fn bad = p: Owned(i32) -> () { () }"),
        ("ACCESS","repr(C) struct P { x: u8 }\nimpl Copy for P {}\n" ++
          "pub fn bad = p: ref P -> () { p.x = 1; () }")] do
      let path := dir / "bad.ac"
      IO.FS.writeFile path source
      let bad ← cli mode path
      unless bad.exitCode != 0 && bad.stdout.isEmpty && bad.stderr.contains code do
        throw (IO.userError s!"{mode} 应拒绝 {code} 且无产物，得到 {bad.exitCode} {bad.stderr}")

private def runTool (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output {cmd,args,cwd := some dir}
  unless out.exitCode == 0 do
    throw (IO.userError s!"{cmd} {args} ({out.exitCode}) {out.stdout}{out.stderr}")

private def compileUnit (tool : Toolchain) (dir : FilePath) (name : String) : IO Unit := do
  let flags := #["-std=c11","-pedantic-errors","-Wall","-Wextra","-Werror","-O2"]
  let flags := if name == "host" then flags.push "-D_CRT_SECURE_NO_WARNINGS" else flags
  let args := #["-c",name ++ ".c","-o",name ++ ".obj"]
  match tool with
  | .clang => runTool dir "clang" (flags ++ args)
  | .winClang root =>
    runTool dir (root / "bin" / "clang.exe").toString (flags ++ #[
      "--target=x86_64-pc-windows-msvc","-isystem",(root / "include" / "clang").toString] ++ args)
  | .msvc =>
    let flags := #["/nologo","/std:c11","/W3","/WX","/O2","/c"]
    let flags := if name == "host" then flags.push "/D_CRT_SECURE_NO_WARNINGS" else flags
    runTool dir "cl.exe" (flags.push (name ++ ".c"))

private def consumer (tool : Toolchain) (dir : FilePath) (name : String) (source : FilePath) :
    IO FilePath := do
  IO.FS.writeBinFile (dir / (name ++ ".c")) (← IO.FS.readBinFile source)
  compileUnit tool dir name
  let objects := #["library.obj",name ++ ".obj"]
  let exe := if Platform.isWindows then name ++ ".exe" else name
  match tool with
  | .clang => runTool dir "clang" (objects ++ #["-o",exe])
  | .winClang root =>
    runTool dir (root / "bin" / "lld.exe").toString ( #[
      "-flavor","link","/nologo","/out:" ++ exe,"/defaultlib:libcmt","/defaultlib:oldnames"] ++ objects)
  | .msvc => runTool dir "cl.exe" (#["/nologo","/Fe" ++ exe] ++ objects)
  return dir / exe

private def expect (exe : FilePath) (args : Array String) (expected : String) : IO Unit := do
  let out ← IO.Process.output {cmd := exe.toString,args}
  unless out.exitCode == 0 && out.stdout.replace "\r\n" "\n" == expected ++ "\n" &&
      out.stderr.isEmpty do
    throw (IO.userError s!"{exe} 输出不符 {out.exitCode} {out.stdout}{out.stderr}")

-- 从旧项目独立的期望画面读取全部 2048 像素，不能把空白画面误当作通过。
private def expectedFrame (source : FilePath) : IO String := do
  let mut rows : List (Nat × String) := []
  let mut blank := ""
  for line in (← IO.FS.readFile source).lines do
    let [key,tail] := line.trimAscii.toString.splitOn " => \"" | continue
    let row := (tail.takeWhile (· != '"')).toString
    unless row.length == 64 && row.toList.all (fun c => c == '#' || c == '.') do
      throw (IO.userError s!"{source} 期望像素格式异常 {key}")
    if key == "_" then blank := row
    else
      let some i := key.toNat? | throw (IO.userError s!"{source} 期望行号异常 {key}")
      unless i < 32 && row.contains '#' && (rows.lookup i).isNone do
        throw (IO.userError s!"{source} 期望像素行异常 {key}")
      rows := (i,row) :: rows
  unless rows.length == 8 && blank.length == 64 && !blank.contains '#' do
    throw (IO.userError s!"{source} 缺少期望画面")
  return String.intercalate "\n" ((List.range 32).map fun i => (rows.lookup i).getD blank)

private def original (tool : Toolchain) (dir src : FilePath) : IO Unit := do
  let adapter ← IO.FS.readBinFile (fixtures / "export-adapter.h")
  for name in ["standalone.h","chip8.h"] do IO.FS.writeBinFile (dir / name) adapter
  let abi ← consumer tool dir "abi" (src / "test-abi.c")
  expect abi #[] "PASS standalone ABI / reset, isolation, reload, sizeof(Vm)=6218"
  let host ← consumer tool dir "host" (src / "host.c")
  expect host #[(src / "roms" / "ibm.ch8").toString,"24"] (← expectedFrame (src / "logo.ac"))
  IO.println "PASS CHIP-8 test-abi.c + host.c / IBM ROM 24 steps, 2048 pixels"

-- 两个导出入口必须用同一份签名和可达契约拒绝反例。拒绝时不能留下可链接的前缀。
private def checkBytes (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let fixture := fixtures / "export-bytes.ac"
  let flags := #["--allow","ByteVisit"]
  for (mode,file) in [("--emit-header","api.h"),("--emit-lib","library.c")] do
    let reject := fun (source : FilePath) (args : Array String) (code : String) => do
      let bad ← cli mode source args
      unless bad.exitCode == 1 && bad.stdout.isEmpty && bad.stderr.contains code do
        throw (IO.userError s!"{mode} 应拒绝 {code} 且无产物，得到 {bad.exitCode} {bad.stderr}")
    reject fixture #[] "CAPABILITY"
    let seen := "pub fn size = x: ref ByteView -> usize { bytes_len(x) }"
    let source := dir / "probe.ac"
    IO.FS.writeFile source ("import std.platform.bytes;\n" ++ seen)
    let plain ← cli mode source
    unless plain.exitCode == 0 && !plain.stdout.contains "accord_host_" do
      throw (IO.userError s!"{mode} 纯字节入口不需要宿主回调 {plain.stderr}")
    for (code,body) in [
        ("BYTE_VIEW","pub fn bad = x: ByteView -> usize { bytes_len(x) }"),
        ("BYTE_VIEW","pub fn bad = x: mut ByteView -> ByteView { x }"),
        ("BYTE_VIEW","struct Saved { field: ByteView }\n" ++ seen),
        ("BYTE_VIEW","enum Saved { Some(ByteView), None }\n" ++ seen),
        ("BYTE_VIEW","extern \"C\" fn forge: () -> ByteView;\n" ++ seen),
        ("BYTE_VIEW","extern \"C\" fn save: (writeback ByteView) -> () with ByteVisit;\n" ++ seen),
        ("BYTE_VIEW","extern \"C\" fn save: (shared ByteView, usize, usize) -> () with IO;\n" ++ seen),
        ("ACCESS","pub fn bad = x: ref ByteView -> () { bytes_set(x, 0, 42); () }"),
        ("COPY","pub fn bad = x: mut ByteView -> usize { let y = clone(x); bytes_len(y) }"),
        ("BALANCE","pub fn bad = x: mut ByteView -> usize { let y = x; bytes_len(y) }"),
        ("ARITY","fn f = x: mut ByteView -> i: usize -> usize { bytes_get(x, i) }\n" ++
          "pub fn bad = x: mut ByteView -> (usize -> usize) { f(x) }"),
        ("EXPORT","extern \"C\" fn leak: (usize) -> () with ByteVisit;\n" ++
          "extern \"C\" fn cb: (writeback ByteView, usize, usize) -> () with ByteVisit;\n" ++
          "fn helper = x: mut ByteView -> () { cb(x, 0, 1); leak(bytes_address(x)); () }\n" ++
          "pub fn bad = x: mut ByteView -> () { helper(x); () }")] do
      IO.FS.writeFile source ("import std.platform.bytes;\n" ++ body)
      reject source flags code
    let out ← cli mode fixture flags
    unless out.exitCode == 0 && out.stdout.contains "accord_host_touch(ac_slice_u8" &&
        out.stdout.contains "accord_host_inspect(ac_const_slice_u8" do
      throw (IO.userError s!"{mode} 视图导出失败 {out.stderr}")
    IO.FS.writeFile (dir / file) out.stdout
  compileUnit tool dir "library"
  let exe ← consumer tool dir "bytes" (fixtures / "export-bytes.c")
  expect exe #[] "PASS ByteView"
  for (arg,code) in [("null","NULL_ARGUMENT"),("span","BYTE_RANGE"),("wrap","BYTE_RANGE"),
      ("read","BYTE_RANGE"),("write","BYTE_RANGE"),("value","BYTE_VALUE"),
      ("slice","BYTE_RANGE"),("start","BYTE_RANGE"),("alias","ALIAS"),("mixed","ALIAS"),
      ("nested","ALIAS")] do
    let out ← IO.Process.output {cmd := exe.toString, args := #[arg]}
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.trimAscii.toString == code do
      throw (IO.userError s!"{arg} 应拒绝 {code}，得到 {out.exitCode} {out.stdout}{out.stderr}")
  IO.println "PASS ByteView / borrowed storage, range, alias, reentry, visitor permissions, non-escape"

def main (args : List String) : IO Unit := do
  let (tool,args) ← match args with
    | "--msvc" :: tail => pure (Toolchain.msvc,tail)
    | _ => pure (← clang,args)
  let src ← match args with
    | [] => pure none
    | ["--chip8",path] => pure (some (FilePath.mk path))
    | _ => throw (IO.userError "Tests/Checks/CheckExports.lean [--msvc] [--chip8 DIR]")
  checkBytes tool
  IO.FS.withTempDir fun dir => do
    emit dir
    compileUnit tool dir "library"
    let exe ← consumer tool dir "consumer" (fixtures / "export-consumer.c")
    expect exe #[] "PASS exported ABI / layout, reset, isolation, reload, clipping, errors"
    let bad ← IO.Process.output {cmd := exe.toString,args := #["null"]}
    unless bad.exitCode == 1 && bad.stdout.isEmpty && bad.stderr.contains "NULL_ARGUMENT" do
      throw (IO.userError s!"空参数未被拒绝 {bad.exitCode} {bad.stdout}{bad.stderr}")
    IO.println "PASS C11 export / layout, reset, isolation, reload, clipping, errors, negative cases"
    if let some path := src then original tool dir path
