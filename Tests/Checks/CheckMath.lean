import Accord.Backend.Native

/-! 真实命名任务走两条执行路径。额外用 Lean Float 对照整个二进制指数范围。 -/
open System Accord.Native

private def cli (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args}

private def success (args : Array String) : IO IO.Process.Output := do
  let out ← cli args
  unless out.exitCode == 0 do throw (IO.userError s!"{args}: {out.exitCode} {out.stderr}")
  return out

private def tasks (tool : Toolchain) : IO Unit := do
  let source := "Tests/fixtures/math-task.ac"
  for mode in ["--check", "--emit-c"] do
    let denied ← cli #[mode, source]
    unless denied.exitCode == 1 && denied.stdout.isEmpty && denied.stderr.contains "CAPABILITY:" &&
        denied.stderr.contains "Thread" do
      throw (IO.userError s!"{mode} 缺 Thread 未被拒绝 {denied.stderr}")
  let args := #["--allow", "Thread"]
  let trace ← success (args ++ #["--trace", source])
  let events := trace.stderr.lines.toList
  unless trace.stdout.trimAscii == "42" && events.countP (·.startsWith "Start task ") == 2 &&
      events.countP (·.startsWith "Join task ") == 2 do
    throw (IO.userError s!"解释任务失败 {trace.stdout}{trace.stderr}")
  let native ← success (args ++ #["--native", source])
  unless native.stdout.trimAscii == "42" do throw (IO.userError s!"原生任务失败 {native.stdout}")
  -- 仅在独立副本中观察线程入口，不能用主线程直接算出两个结果冒充派发。
  let code := (← success (args ++ #["--emit-c", source])).stdout
  let worker := "if (job->typed) job->typed(job, job->result);"
  unless (code.splitOn worker).length == 2 do throw (IO.userError "无法定位原生任务入口")
  let probe := "if (job->typed) { job->typed(job, job->result); fputs(\"worker\\n\", stderr); }"
  IO.FS.withTempDir fun dir => do
    let exe ← compile tool dir (code.replace worker probe)
    let out ← IO.Process.output {cmd := exe.toString}
    unless out.exitCode == 0 && out.stdout.trimAscii == "42" &&
        (out.stderr.lines.toList.filter (·.trimAscii.toString == "worker")).length == 2 do
      throw (IO.userError s!"原生线程数或结果不符 {out.stdout}{out.stderr}")

-- 测试桥只传位串。标准库本身没有导入外部函数，比较器也不参与任务执行。
private def bridge := r#"
import std.numeric.math;
pub fn probe_root = x: u64 -> u64 { f64_to_bits (math.sqrt (f64_from_bits x)) }
pub fn probe_log = x: u64 -> u64 { f64_to_bits (math.log (f64_from_bits x)) }
pub fn probe_exp = x: u64 -> u64 { f64_to_bits (math.exp (f64_from_bits x)) }
"#

private def referenceRows : String := Id.run do
  let mut rows := #[]
  -- 正规指数两端、最小与最大次正规数，尤其覆盖 1 的相邻浮点值。
  for exponent in [:2047] do
    for mantissa in [(1 : UInt64), 0x000fffffffffffff] do
      let bits := (exponent.toUInt64 <<< 52) + mantissa
      let x := Float.ofBits bits
      let y := 0.71 * exponent.toFloat - 745.0
      rows := rows.push ("{" ++ s!"{bits}ULL,{x.sqrt.toBits}ULL,{x.log.toBits}ULL,{y.toBits}ULL,{y.exp.toBits}ULL" ++ "},")
  return String.intercalate "\n" rows.toList

private def reference (tool : Toolchain) : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "probe.ac"
  IO.FS.writeFile path bridge
  let library := (← success #["--emit-lib", path.toString]).stdout
  let table := "static const uint64_t samples[][5] = {\n" ++ referenceRows
  let test := r#"
};
int main(void) {
    for (size_t i = 0; i < sizeof samples / sizeof *samples; ++i) {
        const uint64_t *s = samples[i];
        const uint64_t actual[] = {probe_root(s[0]), probe_log(s[0]), probe_exp(s[3])};
        const uint64_t expected[] = {s[1], s[2], s[4]};
        for (int j = 0; j < 3; ++j) {
            uint64_t a = actual[j], b = expected[j];
            if ((a > b ? a-b : b-a) > 4) {
                fprintf(stderr, "sample %zu op %d expected %llu got %llu\n", i, j,
                        (unsigned long long)b, (unsigned long long)a);
                return 1;
            }
        }
    }
    return 0;
}
"#
  let exe ← compile tool dir (library ++ "\n" ++ table ++ test)
  let out ← IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 do throw (IO.userError s!"标量对照失败 {out.stderr}")

def main : IO Unit := do
  let tool ← clang
  tasks tool
  reference tool
  IO.println "std.numeric.math OK: interpreter, two native tasks, Thread checks, 4094 scalar reference rows"
