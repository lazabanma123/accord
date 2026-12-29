import Accord.Backend.Native

/-! 用实际 CLI 导出两个文件。每个对象都应能独立链接，不提供板级头、运行库或入口。
    可选 --kernel DIR 接受 G4Batch6/bare-kernel 的原项目目录。 -/
open System Accord.Native

private def cli (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

private def modes := [("--emit-header", ".h"), ("--emit-lib", ".c")]

private def reject (path : FilePath) : IO Unit := do
  for (cap,src) in [
      ("", "fn alloc = x: i32 -> i32 { let b = heap.new(x); b.read() }
            pub fn bad = x: i32 -> i32 { if x > 0 { return alloc(x); } 0 }"),
      ("", "repr(C) struct Pair { n: i32 } impl Copy for Pair {}
            pub fn bad = p: Pair -> Pair { p }"),
      ("", "struct R { n: i32 } impl Copy for R {}
            pub fn bad = x: i32 -> i32 { let r = R(x); r.n }"),
      ("", "fn plus = x: i32 -> y: i32 -> i32 { x + y }
            fn part = x: i32 -> (i32 -> i32) { plus(x) }
            pub fn bad = x: i32 -> i32 { let f = part(x); f(1) }"),
      ("IO", "extern \"C\" fn readone: i32 -> i32 with IO mock identity;
              pub fn bad = x: i32 -> i32 { readone(x) }"),
      ("ByteVisit", "import std.platform.bytes;
            extern \"C\" fn visit: (shared ByteView, usize, usize) -> () with ByteVisit;
            pub fn bad = x: ref ByteView -> () { visit(x, 0, 0); () }"),
      ("Thread", "import std.concurrency.task;
            fn echo = x: i32 -> i32 { x }
            pub fn bad = x: i32 -> i32 {
              let b = heap.new(x); let t = spawn(echo, b); result(t)
            }")] do
    IO.FS.writeFile path src
    let grants := if cap.isEmpty then #[] else #["--allow",cap]
    for (mode,_) in modes do
      let out ← cli (grants ++ #["--freestanding",mode,path.toString])
      unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains "FREESTANDING" do
        throw (IO.userError s!"{mode} 应拒绝且无产物 {src}，得到 {out.exitCode} {out.stderr}")

private def run (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output {cmd, args, cwd := some dir}
  unless out.exitCode == 0 do
    throw (IO.userError s!"{cmd} {args} ({out.exitCode}) {out.stdout}{out.stderr}")

private def strict (tool : Toolchain) (dir src : FilePath) (name entry : String) : IO Unit := do
  for (mode,ext) in modes do
    let out ← cli #["--freestanding",mode,src.toString]
    unless out.exitCode == 0 && out.stdout.contains (entry ++ "(") &&
        !["stdio.h","stdlib.h","string.h","_Thread_local","accord_host_"].any (out.stdout.contains ·) do
      throw (IO.userError s!"{mode} {src} 导出异常 {out.exitCode} {out.stderr}")
    IO.FS.writeFile (dir / (name ++ ext)) out.stdout
  let (cc,includes) ← match tool with
    | .winClang root => pure ((root / "bin" / "clang.exe").toString,root / "include" / "clang")
    | _ => do
      let resource ← IO.Process.run {cmd := "clang", args := #["-print-resource-dir"]}
      pure ("clang", FilePath.mk resource.trimAscii.toString / "include")
  let flags := #["--target=x86_64-unknown-none-elf","-ffreestanding","-fno-builtin","-nostdinc",
      "-isystem",includes.toString,"-std=c11","-pedantic-errors","-Wall","-Wextra","-Werror"]
  run dir cc (flags ++ #["-x","c","-fsyntax-only",name ++ ".h"])
  for opt in ["-O0","-O2"] do
    let obj := name ++ ".o"
    run dir cc (flags ++ #[opt,"-c",name ++ ".c","-o",obj])
    -- 单独做最终链接。仅 ld -r 成功不能排除未解析的 memset 等隐式调用。
    let link := #["-m","elf_x86_64","--no-undefined","--fatal-warnings","-e",entry,obj,"-o",name ++ ".elf"]
    match tool with
    | .winClang root => run dir (root / "bin" / "lld.exe").toString (#["-flavor","gnu"] ++ link)
    | _ => run dir "ld.lld" link
  IO.println s!"PASS {name} / x86_64 ELF -O0 -O2"

private def probe := r#"
import std.platform.bytes;
fn unused = x: i32 -> i32 { let b = heap.new(x); b.read() }
pub fn bump = n: mut i32 -> () { n = n + 1; () }
pub fn quotient = x: i32 -> i32 { 42 / x }
pub fn flag = x: u8 -> i32 {
    let sum = add_overflow(x, 1);
    if sum.overflow { if sum.value == 0 { return 256; } return -1; }
    let next = as_overflow(i32, sum.value);
    next.value
}
pub fn transfer = (x: ref ByteView, y: mut ByteView, i: usize) -> () {
    bytes_set(y, 0, bytes_get(x, i));
    ()
}
"#

private def client := r#"
#include "probe.h"
#include "probe.c"
int main(int argc, char **argv) {
    int32_t n = 41;
    uint8_t bytes[3] = {1, 42, 0};
    ac_const_slice_u8 x = {bytes, 2};
    ac_slice_u8 y = {bytes + 2, 1};
    if (argc > 1) {
        switch (argv[1][0]) {
        case 'a': transfer(x, (ac_slice_u8){bytes + 1, 1}, 0); break;
        case 'r': transfer(x, y, 2); break;
        case 'n': bump(NULL); break;
        case 'd': (void)quotient(0); break;
        case 'o': n = INT32_MAX; bump(&n); break;
        }
        return 2;
    }
    bump(&n);
    transfer(x, y, 1);
    return n != 42 || bytes[2] != 42 || quotient(-2) != -21 ||
           flag(254) != 255 || flag(255) != 256;
}
"#

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let tool ← clang
  let path := dir / "probe.ac"
  reject path
  IO.FS.writeFile path "pub fn identity = x: i32 -> i32 { x }"
  strict tool dir path "identity" "identity"
  IO.FS.writeFile path probe
  strict tool dir path "probe" "transfer"
  let exe ← compile tool dir client
  run dir exe.toString #[]
  for fault in ["alias","range","null","div","overflow"] do
    let out ← IO.Process.output {cmd := exe.toString, args := #[fault]}
    let expected : UInt32 := if Platform.isWindows then 0xc000001d else 132
    unless out.exitCode == expected do
      throw (IO.userError s!"{fault} 应触发非法指令，得到 {out.exitCode} {out.stderr}")
  IO.println "PASS integer checks, borrowed bytes, traps and rejected dependencies"
  match args with
  | [] => pure ()
  | ["--kernel",root] =>
    let kernel := FilePath.mk root
    strict tool dir (kernel / "probes" / "identity.ac") "identity" "identity"
    strict tool dir (kernel / "src" / "platform.ac") "platform" "arena_boot"
    strict tool dir (kernel / "src" / "kernel.ac") "kernel" "shell"
  | _ => throw (IO.userError "Tests/Checks/CheckFreestanding.lean [--kernel DIR]")
