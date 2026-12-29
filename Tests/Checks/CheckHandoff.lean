import Accord.Backend.Native

/-! 固定返回值、槽计数和读写值，单独检验实际交接的是哪一个对象。 -/
open System Accord.Native

private def source := "fn inspect = x: ref Owned(i32) -> i32 { x.read() }
fn renew = x: mut Owned(i32) -> () {
    x = heap.new(20);
    x.write(21);
    ()
}
fn finish = x: Owned(i32) -> i32 { x.read() }

fn main = () -> i32 {
    let original = heap.new(21);
    let spare = clone(original);
    renew(original);
    let a = inspect(original);
    let b = finish(spare);
    let i = 0;
    while i < 2 {
        let step = heap.new(i);
        if step.read() == 1 { return add(a, b); }
        i = add(i, 1);
    }
    0
}"

/-- 解释器用当前绑定标记操作。替换先建新槽，移出旧值后才释放。 -/
private def trace := [
  "C heap", "C original = 21", "R original = 21", "C spare = 21",
  "Call renew", "C #new = 20", "Move x -> #old", "Move #new -> x",
  "F #old", "W x = 21", "Return renew",
  "Call inspect", "R x = 21", "Return inspect",
  "Call finish", "R x = 21", "F x", "Return finish",
  "C step = 0", "R step = 0", "F step",
  "C step = 1", "R step = 1", "F step", "F original", "F heap"]

private def checkedC : IO String := IO.FS.withTempDir fun dir => do
  let file := dir / "handoff.ac"
  IO.FS.writeFile file source
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  let cli := fun mode => IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString, args := #[mode,file.toString]}
  let out ← cli "--trace"
  unless out.exitCode == 0 && out.stdout.trimAscii == "42" &&
      out.stderr.lines.toList.map (·.trimAscii.toString) == trace do
    throw (IO.userError s!"移交跟踪不符 {out.exitCode} {out.stdout}{out.stderr}")
  let emitted ← cli "--emit-c"
  unless emitted.exitCode == 0 && emitted.stdout.contains "int main(void)" do
    throw (IO.userError s!"生成失败 {emitted.exitCode} {emitted.stderr}")
  return emitted.stdout

-- 仅测试副本带此表。按分配顺序编号，free 之前删除表项，即使 malloc 复用地址也另发新号。
private def probe := r#"
static const int64_t *live[5];
static unsigned created;

static void note(const char *event, const int64_t *p) {
    for (unsigned i = 0; i < created; ++i) {
        if (live[i] && live[i] == p) {
            fprintf(stderr, "%s %u %lld\n", event, i + 1, (long long)*p);
            if (event[0] == 'F') live[i] = NULL;
            return;
        }
    }
    ac_fail("UNKNOWN_SLOT");
}

static void remember(const int64_t *p) {
    if (created == 5) ac_fail("EXTRA_SLOT");
    live[created++] = p;
    note("C", p);
}

static int64_t observe(const int64_t *p) {
    note("R", p);
    return *p;
}
"#

private def change (code key replacement : String) (count := 1) : IO String := do
  unless (code.splitOn key).length == count + 1 do
    throw (IO.userError s!"整槽 C11 生成形状已变化，预期 {count} 处 {key}")
  return code.replace key replacement

private def instrument (src : String) : IO String := do
  let alloc := "static inline int64_t *ac_new("
  let s ← change src alloc (probe ++ alloc)
  let s ← change s "return p;" "remember(p); return p;"
  let s ← change s "free(p);" "note(\"F\", p); free(p);"
  let s ← change s "r2 = ac_new(*r1);" "note(\"clone\", r1); r2 = ac_new(observe(r1));"
  let s ← change s "(int64_t **out1) {" "(int64_t **out1) { note(\"mut\", *out1);"
  let s ← change s "*out1 = r1;" "*out1 = r1; note(\"back\", *out1);"
  let s ← change s "(const int64_t *r1) {" "(const int64_t *r1) { note(\"ref\", r1);"
  let s ← change s "(int64_t *r1) {" "(int64_t *r1) { note(\"take\", r1);"
  let s ← change s "*r1 = (21LL);" "*r1 = (21LL); note(\"W\", r1);"
  let s ← change s " = *r1;" " = observe(r1);" 2
  change s " = *r7;" " = observe(r7);"

private def run (tool : Toolchain) (src : String) : IO (List String) := IO.FS.withTempDir fun dir => do
  let exe ← compile tool dir src (audit := true)
  let out ← IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii == "42" do
    throw (IO.userError s!"运行结果不符 {out.exitCode} {out.stdout}{out.stderr}")
  return out.stderr.lines.toList.map (·.trimAscii.toString)

private def totals := ["alloc=5 free=5"]

-- 3 是替换时新建的槽。4、5 是两轮循环中同一个局部变量先后持有的对象。
private def expected (old borrowed consumed : Nat) := [
  "C 1 21", "clone 1 21", "R 1 21", "C 2 21",
  s!"mut {old} 21", "C 3 20", s!"F {old} 21", "W 3 21", "back 3 21",
  s!"ref {borrowed} 21", s!"R {borrowed} 21",
  s!"take {consumed} 21", s!"R {consumed} 21", s!"F {consumed} 21",
  "C 4 0", "R 4 0", "F 4 0", "C 5 1", "R 5 1", "F 5 1", s!"F {borrowed} 21"] ++ totals

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => clang
    | ["--msvc"] => do
      unless Platform.isWindows do throw (IO.userError "--msvc requires Windows")
      pure Toolchain.msvc
    | _ => throw (IO.userError "lake env lean --run Tests/Checks/CheckHandoff.lean [--msvc]")
  let good ← checkedC
  -- 只把 renew 的写回目标改成另一个活槽。两者各有一个所有者，后续仍各释放一次。
  let bad ← change good "(&r1);" "(&r2);"
  for code in [good,bad] do
    unless (← run tool code) == totals do throw (IO.userError "未插桩时槽计数不符")
  let actual ← run tool (← instrument good)
  unless actual == expected 1 3 2 do throw (IO.userError s!"资源交接不符 {actual}")
  let wrong ← run tool (← instrument bad)
  unless wrong != actual && wrong == expected 2 1 3 do
    throw (IO.userError s!"未定位错误写回 {wrong}")
  IO.println "Handoff OK: both return 42 and 5/5; wrong writeback changes frees 1,2,4,5,3 to 2,3,4,5,1"
