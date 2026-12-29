import Accord.Backend.Native

/-! 一个独立 C 调用方同时链接两个导出库，验证符号隔离、值边界和别名检查。 -/
open System Accord.Native

private def values := r#"
repr(C) packed struct Mixed { tag:u8, fields:Array(i16, 8), number:i64, size:usize }
impl Copy for Mixed {}
pub fn echo_record = src: Mixed -> Mixed { src }
pub fn move_fields = (dst: mut Mixed, src: ref Mixed) -> () { dst = src; () }
pub fn two_reads = (a: ref Mixed,b: ref Mixed) -> i64 { if a.tag == b.tag {return a.number;} b.number }
pub fn exchange_numbers = (left: mut i32,right: mut i32) -> i32 { let t = left; left = right; right = t; left }
pub fn modify = (a: mut Mixed,b: ref u8) -> () { a.tag = b; () }
"#

private def scalar := r#"
pub fn identity64 = i: i64 -> i64 { i }
pub fn identity_unsigned = i: u64 -> u64 { i }
pub fn no_op = () -> () { () }
"#

private def client := r#"
#include "values.h"
#include "values.h"
#include "scalar.h"
#include <assert.h>
#include <stdio.h>
int main(int argc, char **argv) {
    accord_record_Mixed src = {255, {-3, 14, INT16_MIN, 0, INT16_MAX}, INT64_MIN, SIZE_MAX};
    if (argc > 1 && argv[1][0] == 'a') {
        modify(&src, (unsigned char *)&src + 3);
        return 9;
    }
    if (argc > 1 && argv[1][0] == 'n') {
        exchange_numbers(NULL, NULL);
        return 9;
    }
    assert(identity64(INT64_MIN) == INT64_MIN);
    assert(identity_unsigned(UINT64_MAX) == UINT64_MAX);
    no_op();
    accord_record_Mixed out = echo_record(src);
    assert(out.fields[2] == INT16_MIN && out.fields[4] == INT16_MAX);
    assert(out.tag == 255 && out.number == INT64_MIN && out.size == SIZE_MAX);
    accord_record_Mixed dst = {0};
    move_fields(&dst, &src);
    assert(dst.tag == 255 && dst.fields[1] == 14);
    assert(two_reads(&dst, &dst) == INT64_MIN);
    int32_t nums[2] = {7,35};
    assert(exchange_numbers(nums,nums+1) == 35);
    assert(nums[1] == 7 && nums[0] == 35);
    puts("PASS");
    return 0;
}
"#

private def cli (mode : String) (file : FilePath) (args : Array String := #[]) :
    IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString,
    args := args ++ #[mode,file.toString]}

private def emit (dir : FilePath) : IO Unit := do
  IO.FS.writeFile (dir / "client.c") client
  let foreign := "pub fn first = () -> i32 {42}\npub fn second = () -> i32 {read_input()}\n" ++
    "extern \"C\" fn read_input: () -> i32 with IO mock const 42;\n"
  for (mode,ext) in [("--emit-header",".h"),("--emit-lib",".c")] do
    for (name,source) in [("values",values),("scalar",scalar)] do
      let file := dir / (name ++ ".ac")
      IO.FS.writeFile file source
      let out ← cli mode file
      unless out.exitCode == 0 && !out.stdout.isEmpty do
        throw (IO.userError s!"{mode} {name} 导出失败 {out.stderr}")
      IO.FS.writeFile (dir / (name ++ ext)) out.stdout
    for (source,args,expected) in [
        ("fn hidden = () -> i32 {42}",#[],"EXPORT:"),
        ("pub fn free = () -> i32 {42}",#[],"EXPORT:"),
        ("struct P { x:u8 } impl Copy for P {} pub fn bad = p: ref P -> u8 { p.x }",#[],"EXPORT:"),
        ("repr(C) struct P { x:u8 } pub fn bad = p: ref P -> u8 { p.x }",#[],"EXPORT:"),
        (foreign,#[],"CAPABILITY: second"),(foreign,#["--allow","IO"],"EXPORT: second")] do
      let file := dir / "bad.ac"
      IO.FS.writeFile file source
      let bad ← cli mode file args
      unless bad.exitCode == 1 && bad.stdout.isEmpty && bad.stderr.contains expected do
        throw (IO.userError s!"{mode} 应拒绝 {expected}，实际 {bad.exitCode} {bad.stderr}")

private def link (dir : FilePath) (tool : Toolchain) (names : Array String) : IO FilePath := do
  let run := fun (cmd : String) (args : Array String) => do
    discard <| IO.Process.run {cmd,args,cwd := some dir}
  let flags := #["-std=c11","-pedantic-errors","-Wall","-Wextra","-Werror","-O2","-DACCORD_AUDIT"]
  let units := names.map (· ++ ".c")
  match tool with
  | .clang => run "clang" (flags ++ units ++ #["-pthread","-o","client"])
  | .winClang root =>
    run (root / "bin" / "clang.exe").toString (flags ++ #["--target=x86_64-pc-windows-msvc",
      "-isystem",(root / "include" / "clang").toString,"-c"] ++ units)
    run (root / "bin" / "lld.exe").toString (#["-flavor","link","/nologo","/out:client.exe",
      "/defaultlib:libcmt","/defaultlib:oldnames"] ++ names.map (· ++ ".o"))
  | .msvc =>
    run "cl.exe" (#["/nologo","/std:c11","/W3","/WX","/O2","/DACCORD_AUDIT","/Feclient.exe"] ++ units)
  return dir / (if Platform.isWindows then "client.exe" else "client")

private def fixtures := FilePath.mk "Tests" / "fixtures"

private def library (dir src : FilePath) (name : String) (flags : Array String) : IO Unit := do
  for (mode,ext) in [("--emit-header",".h"),("--emit-lib",".c")] do
    let out ← cli mode src flags
    unless out.exitCode == 0 && !out.stdout.isEmpty && !out.stdout.contains "accord_host_unused" do
      throw (IO.userError s!"{mode} {src} 导出失败或引入不可达符号 {out.exitCode} {out.stderr}")
    IO.FS.writeFile (dir / (name ++ ext)) out.stdout

private def reject (src : FilePath) (flags : Array String) (why : String) : IO Unit := do
  for mode in ["--emit-header","--emit-lib"] do
    let out ← cli mode src flags
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains why do
      throw (IO.userError s!"{mode} {src} {flags} 应拒绝 {why} 且无产物，实际 {out.exitCode} {out.stderr}")

private def checkHosted (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let source := fixtures / "export-hosted.ac"
  let host := #["--export-host","--allow","IO"]
  let tasks := #["--allow","Thread"]
  let close := #["--allow","Close"]
  reject source (host ++ tasks) "CAPABILITY: sample 未授权 Close"
  reject source (host ++ close) "CAPABILITY: parallel 未授权 Thread"
  reject source (tasks ++ close ++ #["--allow","IO"]) "--export-host"
  let bad := dir / "bad.ac"
  for (text,reason) in [
      ("extern \"C\" fn controls: () -> i32 with IO;\n" ++
        "pub fn accord_host_controls = () -> i32 { controls() }","冲突"),
      ("import std.platform.process; pub fn argc = () -> i32 { process_argc() }","EXPORT: argc"),
      ("extern \"C\" fn leak: usize -> () with ByteVisit;\n" ++
        "pub fn bad = n: usize -> () { leak(n); () }","EXPORT: bad"),
      ("extern \"C\" fn twice: ((i32 -> i32), i32) -> i32 with IO mock concurrent;\n" ++
        "fn inc = x: i32 -> i32 { add(x, 1) }\npub fn test = () -> i32 { twice(inc, 40) }","并发回调"),
      ("import std.concurrency.task; extern \"C\" fn ext: i32 -> i32 with IO;\n" ++
        "fn worker = x: i32 -> i32 { ext(x) }\n" ++
        "pub fn test = () -> i32 { let t = task.spawn(worker, 0); task.result(t) }","TASK_CAPABILITY"),
      ("import std.concurrency.task; fn worker = x: i32 -> i32 { x }\n" ++
        "pub fn test = () -> i32 { let t = task.spawn(worker, 0); let n = task.result(t); n + task.result(t) }","MOVED"),
      ("extern \"C\" capability struct Task { release wait_task; }\n" ++
        "extern \"C\" fn wait_task: (move Task) -> () sync with Thread mock release;\n" ++
        "extern \"C\" fn result: (move Task) -> i32 sync with Thread mock result;\n" ++
        "extern \"C\" fn spawn: ((i32 -> i32), a: shared Owned(i32)) -> Task depends a with Thread mock spawn;\n" ++
        "fn work = x: i32 -> i32 { x }\n" ++
        "pub fn fake = () -> i32 { let a = heap.new(42); let t = spawn(work, a); result(t) }","同步任务句柄")] do
    IO.FS.writeFile bad text
    reject bad (host ++ tasks ++ #["--allow","ByteVisit"]) reason
  library dir source "hosted" (host ++ tasks ++ close)
  IO.FS.writeFile (dir / "client.c") (← IO.FS.readFile (fixtures / "export-hosted.c"))
  let exe ← link dir tool #["hosted","client"]
  let out ← IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii.toString == "PASS hosted" && out.stderr.isEmpty do
    throw (IO.userError s!"带任务和适配器的库调用异常 {out.exitCode} {out.stdout}{out.stderr}")
  let alias ← IO.Process.output {cmd := exe.toString, args := #["alias"]}
  unless alias.exitCode == 1 && alias.stdout.isEmpty && alias.stderr.trimAscii.toString == "ALIAS" do
    throw (IO.userError s!"回调重入必须拒绝独占别名 {alias.exitCode} {alias.stdout}{alias.stderr}")
  IO.println "PASS C11 library / parallel callers, task snapshots, cleanup, host ABI, serial callback, reentry"

private def checkBatch6 (tool : Toolchain) (root : FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  let sandbox := root / "realtime-sandbox" / "tests"
  let synth := root / "live-synth" / "tests" / "callback.ac"
  reject (sandbox / "export.ac") #[] "CAPABILITY: step"
  reject (sandbox / "moved.ac") #["--allow","Thread"] "MOVED"
  reject synth #["--allow","IO"] "--export-host"
  reject synth #["--export-host"] "CAPABILITY: run_synth"
  library dir (sandbox / "export.ac") "step" #["--allow","Thread"]
  library dir synth "synth" #["--export-host","--allow","IO"]
  IO.FS.writeFile (dir / "client.c") (← IO.FS.readFile (fixtures / "export-batch6.c"))
  let exe ← link dir tool #["step","synth","client"]
  let out ← IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stderr.isEmpty &&
      out.stdout.trimAscii.toString == "PASS G4Batch6: 42, 17, 0 / 2 controls" do
    throw (IO.userError s!"第六批消费者异常 {out.exitCode} {out.stdout}{out.stderr}")
  IO.print out.stdout

def main (args : List String) : IO Unit := do
  let (tool,args) ← match args with
    | "--msvc" :: tail => pure (Toolchain.msvc,tail)
    | _ => pure (← clang,args)
  match args with
  | [] => pure ()
  | ["--batch6",root] => checkBatch6 tool ⟨root⟩
  | _ => throw (IO.userError "Tests/Checks/CheckLibrary.lean [--msvc] [--batch6 DIR]")
  checkHosted tool
  IO.FS.withTempDir fun dir => do
    emit dir
    let exe ← link dir tool #["values","scalar","client"]
    for (args,code,stdout,stderr) in [(#[],0,"PASS\n",""),(#["alias"],1,"","ALIAS\n"),
                                      (#["null"],1,"","NULL_ARGUMENT\n")] do
      let out ← IO.Process.output {cmd := exe.toString,args}
      unless out.exitCode == code && out.stdout.replace "\r\n" "\n" == stdout &&
          out.stderr.replace "\r\n" "\n" == stderr do
        throw (IO.userError s!"{args} 异常 {out.exitCode} {out.stdout}{out.stderr}")
    IO.println "PASS C11 libraries / link, packed arrays, integer limits, aliasing, null, export denials"
