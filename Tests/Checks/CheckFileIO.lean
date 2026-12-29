import Accord.Backend.Native

/-! 所有路径都位于独立临时目录。先验证原样生成的程序，再在测试副本核对关闭与同步。 -/
open System Accord.Native

private def publish := "Tests/fixtures/file-commit.ac"
private def ranges := "Tests/fixtures/file-ranges.ac"
private def appendRecord := "Tests/fixtures/file-append.ac"
private def grant := #["--allow","IO"]
private def original : ByteArray := ⟨#[31,0,10,13,26,255,253,2,19]⟩
private def payload : ByteArray := ⟨(Array.range 4099).map Nat.toUInt8⟩

private def cli (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString,args}

private def emit (src : String) : IO String := do
  let out ← cli (grant ++ #["--emit-c",src])
  unless out.exitCode == 0 && !out.stdout.isEmpty do
    throw (IO.userError s!"{src} 生成失败 {out.exitCode} {out.stderr}")
  return out.stdout

private def reject (args : Array String) (reason : String) : IO Unit := do
  let out ← cli args
  unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains reason do
    throw (IO.userError s!"{args} 应拒绝 {reason}，实际 {out.exitCode} {out.stdout.take 100} {out.stderr}")

private def checkFile (path : FilePath) (bytes : ByteArray) : IO Unit := do
  let got ← IO.FS.readBinFile path
  unless got == bytes do
    throw (IO.userError s!"{path} 内容不符，预期 {bytes.size} 字节，实际 {got.size} 字节")

private def missing (path : FilePath) : IO Unit := do
  if ← path.pathExists then throw (IO.userError s!"不应残留 {path}")

private def permissions (dir : FilePath) : IO Unit := do
  let invalid := dir / "closed.ac"
  for opener in ["io.create","io.open_append"] do
    IO.FS.writeFile invalid ("import std.platform.io;
    fn run = () -> Result((), IoError) {
        let path = io.arg(0).try!();
        let file = " ++ opener ++ "(path, 0, vec.len(path)).try!();
        let closed = io.close(file).try!();
        io.sync(file)
    }
    fn main = () -> i32 { let r = run(); match r { Ok(_) => { return 0; } Err(_) => { return 1; } } }")
    for mode in ["--check","--emit-c"] do
      reject (grant ++ #[mode,invalid.toString]) "MOVED:"
  for mode in ["--check","--emit-c"] do
    reject #[mode,publish] "CAPABILITY:"
    reject #[mode,appendRecord] "CAPABILITY:"
  let target := dir / "未授权.bin"
  IO.FS.writeBinFile target original
  reject #["--native",ranges,"--","#" ++ target.toString ++ "!",target.toString,"!42!"] "CAPABILITY:"
  checkFile target original
  reject #["--native",appendRecord,"--",target.toString,"#" ++ target.toString ++ "!"] "CAPABILITY:"
  checkFile target original

private def run (exe : FilePath) (args : Array String) (code : UInt32) : IO Unit := do
  let out ← IO.Process.output {cmd := exe.toString,args}
  unless out.exitCode == code && out.stdout.isEmpty && out.stderr.isEmpty do
    throw (IO.userError s!"{args} 预期退出 {code}，实际 {out.exitCode} {out.stdout}{out.stderr}")

private def writeRanges (tool : Toolchain) (dir : FilePath) : IO Unit := do
  let exe ← compile tool dir (← emit ranges)
  let dest := dir / "截断 文件.bin"
  let keep := dir / "不可截断.bin"
  IO.FS.writeBinFile keep original
  for body in ["","42","中文 🍻"] do
    IO.FS.writeBinFile dest payload
    run exe #["#" ++ dest.toString ++ "!",keep.toString,"!" ++ body ++ "!"] 0
    checkFile dest body.toUTF8
    checkFile keep original

-- W 表示第一次写入已成功，F 表示 fflush 成功，S 表示系统同步成功，C 表示真实 fclose 成功。
-- 每次只让一个操作报告失败并输出 !。模拟关闭出错时仍调用真实 fclose 消费句柄。
private def observe := r#"
#ifndef _WIN32
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include <unistd.h>
#else
#define _CRT_SECURE_NO_WARNINGS
#include <io.h>
#include <wchar.h>
#endif
#include <stdio.h>
#include <stdlib.h>
static int fault(char stage) {
    const char *p = getenv("ACCORD_FILE_TEST");
    return p && *p == stage;
}
static size_t probe_write(const void *ptr, size_t size, size_t n, FILE *file) {
    static unsigned writes;
    if (file == stdout || file == stderr) return fwrite(ptr, size, n, file);
    if (++writes == 2 && fault('W')) { fputc('!', stderr); return 0; }
    size_t done = fwrite(ptr, size, n, file);
    if (writes == 1 && done && done == n) fputc('W', stderr);
    return done;
}
static int probe_flush(FILE *file) {
    if (file == stdout || file == stderr) return fflush(file);
    if (fault('F')) { fputc('!', stderr); return EOF; }
    int rc = fflush(file);
    if (!rc) fputc('F', stderr);
    return rc;
}
static int probe_sync(int fd) {
    if (fault('S')) { fputc('!', stderr); return -1; }
#ifdef _WIN32
    int rc = _commit(fd);
#else
    int rc = fsync(fd);
#endif
    if (!rc) fputc('S', stderr);
    return rc;
}
static int probe_close(FILE *file) {
    static unsigned closes;
    int rc = fclose(file);
    if (!rc) fputc('C', stderr);
    if (++closes == 2 && fault('C')) { fputc('!', stderr); return EOF; }
    return rc;
}
#ifdef _WIN32
static int probe_remove(const wchar_t *path) {
    if (fault('R')) { fputc('!', stderr); return -1; }
    return _wremove(path);
}
#define _wremove probe_remove
#else
static int probe_remove(const char *path) {
    if (fault('R')) { fputc('!', stderr); return -1; }
    return unlink(path);
}
#define unlink probe_remove
#endif
#undef fwrite
#undef fflush
#undef fclose
#define fwrite probe_write
#define fflush probe_flush
#define fclose probe_close
#ifdef _WIN32
#define _commit probe_sync
#else
#define fsync probe_sync
#endif
"#

private def observed (exe : FilePath) (args : Array String) (fault : String)
    (code : UInt32) (events : String) : IO Unit := do
  let out ← IO.Process.output {cmd := exe.toString,args,env := #[("ACCORD_FILE_TEST",some fault)]}
  let audit := out.stderr.trimAscii.toString
  let fail := IO.userError s!"{fault} 预期 {code} {events} 且槽收支相等，实际 {out.exitCode} {out.stdout}{audit}"
  let some counts := audit.dropPrefix? (events ++ "alloc=") | throw fail
  let [created,freed] := counts.toString.splitOn " free=" | throw fail
  unless out.exitCode == code && out.stdout.isEmpty && created == freed &&
      (created.toNat?.getD 0) > 0 do throw fail

private def writeCases : List (String × UInt32 × String) :=
  [("W",71,"CW!C"),("F",72,"CW!C"),("S",72,"CWF!C"),("C",73,"CWFSC!"),("",0,"CWFSC")]

private def appendFile (tool : Toolchain) (dir : FilePath) : IO Unit := do
  let source := dir / "记录.bin"
  let dest := dir / "已有 日志.bin"
  let args := #[source.toString,"#" ++ dest.toString ++ "!"]
  let code ← emit appendRecord
  let exe ← compile tool dir code
  IO.FS.writeBinFile source original
  run exe #[source.toString,"#!"] 65
  run exe #[source.toString,"#"] 66
  run exe #[source.toString,"#" ++ (dir / "不存在" / "log").toString ++ "!"] 68
  run exe #[source.toString,"#" ++ dir.toString ++ "!"] 69
  missing dest
  run exe args 0
  checkFile dest original
  IO.FS.writeBinFile source ByteArray.empty
  run exe args 0
  checkFile dest original
  IO.FS.writeBinFile source payload
  run exe (args.push "第二个句柄先写") 0
  checkFile dest (original ++ "第二个句柄先写".toUTF8 ++ payload)
  -- 第二块写入前失败只留下第一块。同步或关闭报错时，数据可能已经全部可见。
  let copy ← compile tool dir (observe ++ "\n" ++ code) (audit := true)
  for (fault,status,events) in writeCases do
    IO.FS.writeBinFile dest original
    observed copy args fault status events
    let appended := if fault == "W" then payload.extract 0 1024 else payload
    checkFile dest (original ++ appended)
    checkFile source payload

private def publication (tool : Toolchain) (dir : FilePath) : IO Unit := do
  let source := dir / "原始 输入.bin"
  let temp := dir / "发布 临时 🍻.tmp"
  let dest := dir / "结果 🍻.bin"
  let args := #[source.toString,temp.toString,dest.toString]
  let code ← emit publish
  let exe ← compile tool dir code
  IO.FS.writeBinFile dest original
  run exe #[] 64
  run exe args 68
  missing temp
  checkFile dest original
  -- 已存在的临时文件属于其他写者，独占创建失败后不能删除或截断它。
  IO.FS.writeBinFile source payload
  IO.FS.writeBinFile temp "keep".toUTF8
  run exe args 69
  checkFile temp "keep".toUTF8
  checkFile dest original
  IO.FS.removeFile temp
  let blocked := dir / "不可替换"
  IO.FS.createDirAll blocked
  IO.FS.writeBinFile (blocked / "keep") original
  let blockedArgs := #[source.toString,temp.toString,blocked.toString]
  run exe blockedArgs 74
  missing temp
  -- 同一卷的另一目录原本可以重命名，库仍须拒绝跨目录发布。
  run exe #[source.toString,temp.toString,(blocked / "keep").toString] 74
  checkFile (blocked / "keep") original
  checkFile source payload
  missing temp
  for bytes in [payload,ByteArray.empty,original] do
    IO.FS.writeBinFile source bytes
    run exe args 0
    missing temp
    checkFile source bytes
    checkFile dest bytes
  let fresh := dir / "新目标.bin"
  run exe #[dest.toString,temp.toString,fresh.toString] 0
  checkFile fresh original
  missing temp
  -- 故障注入只用于测试副本。每次启动独立进程，核对临时路径和目标文件实际字节。
  IO.FS.writeBinFile source payload
  let copy ← compile tool dir (observe ++ "\n" ++ code) (audit := true)
  for (fault,status,events) in writeCases do
    observed copy args fault status events
    checkFile source payload
    checkFile dest (if status == 0 then payload else original)
    missing temp
  -- 替换失败后再让删除失败。临时文件仍在，调用方必须能分辨这种情况。
  observed copy blockedArgs "R" 75 "CWFSC!"
  checkFile temp payload
  checkFile (blocked / "keep") original

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckFileIO.lean [--msvc]")
  IO.FS.withTempDir fun dir => do
    permissions dir
    writeRanges tool dir
    appendFile tool dir
    publication tool dir
  IO.println "File IO OK: permissions, binary data, paths, create, append, sync, close, replace, cleanup"
