import Accord.Backend.Native

/-! 先在仓库根目录下运行 lake build accord，再运行 lake env lean --run Tests/Checks/CheckStackReserve.lean。 -/
open System Accord.Native

private def cli (args : Array String) : IO IO.Process.Output :=
  let exe := FilePath.mk ".lake" / "build" / "bin" / (if Platform.isWindows then "accord.exe" else "accord")
  IO.Process.output {cmd := exe.toString, args}

private def reject (args : Array String) (reason : String) : IO Unit := do
  let out ← cli args
  unless out.exitCode == 2 && out.stdout.isEmpty && out.stderr.contains "--stack-reserve" &&
      out.stderr.contains reason do
    throw (IO.userError s!"{args}: expected {reason}, got {out.exitCode} {out.stdout}{out.stderr}")

-- 从当前映像读取 PE32+ 可选头的 SizeOfStackReserve。无需触发真实栈溢出。
private def probe := r#"
#include <string.h>
extern const unsigned char __ImageBase[];
int32_t accord_host_read_input(void) {
    uint32_t pe;
    uint16_t magic;
    uint64_t reserve;
    memcpy(&pe, __ImageBase + 60, sizeof pe);
    const unsigned char *optional = __ImageBase + pe + 24;
    memcpy(&magic, optional, sizeof magic);
    if (magic != 0x20b) return -1;
    memcpy(&reserve, optional + 72, sizeof reserve);
    return reserve <= INT32_MAX ? (int32_t)reserve : -1;
}
"#

private def readReserve (out : IO.Process.Output) : IO Nat := do
  unless out.exitCode == 0 && out.stderr.isEmpty do
    throw (IO.userError s!"link or run failed {out.exitCode} {out.stderr}")
  let some n := out.stdout.trimAscii.toString.toNat?
    | throw (IO.userError s!"invalid PE32+ stack reserve {out.stdout}")
  return n

private def windows : IO Unit := IO.FS.withTempDir fun dir => do
  let adapter := dir / "stack.c"
  IO.FS.writeFile adapter probe
  let flags := #["--allow","IO","--host",adapter.toString]
  let src := "examples/ffi-generated.ac"
  let baseline ← readReserve (← cli (flags ++ #["--native",src]))
  let native ← readReserve (← cli (flags ++ #["--stack-reserve","16777216","--native",src]))
  let exe := dir / "stack test.exe"
  let linked ← cli (#["--stack-reserve","8388608"] ++ flags ++ #["--build",exe.toString,src])
  unless linked.exitCode == 0 do throw (IO.userError linked.stderr)
  let built ← readReserve (← IO.Process.output {cmd := exe.toString})
  unless baseline > 0 && native == 16777216 && built == 8388608 do
    throw (IO.userError s!"stack reserve: default {baseline}, native {native}, build {built}")
  let args ← cli #["--stack-reserve","8388608","--allow","IO","--native",
    "Tests/fixtures/process-args.ac","--","--stack-reserve","123"]
  unless args.exitCode == 0 && args.stdout == "--stack-reserve" && args.stderr == "123" do
    throw (IO.userError "forwarded process arguments changed")
  IO.println s!"Stack reserve OK: default {baseline}, native {native}, build {built}"

def main : IO Unit := do
  let flag := "--stack-reserve"
  let native := #["--native","examples/move.ac"]
  reject #[flag] "缺少"
  for bad in ["-1","1.5","2MB","0x10000","1,2"] do
    reject (#[flag,bad] ++ native) "十进制"
  for bad in ["0","18446744073709551616"] do
    reject (#[flag,bad] ++ native) "字节数"
  reject (#[flag,"65536",flag,"65536"] ++ native) "重复"
  for mode in [#["examples/move.ac"],#["--emit-c","examples/move.ac"],#["--check","examples/move.ac"]] do
    reject (#[flag,"65536"] ++ mode) "--native"
  if Platform.isWindows then windows
  else reject (#[flag,"65536"] ++ native) "Windows"
