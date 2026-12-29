import Accord.Interpreter
import Accord.Backend.Native

/-! 区分资源槽计数与临时记录分配，检查内联值和带引用计数的记录能否混用。 -/
open Accord

private def checkNative (tool : Native.Toolchain) (code : String) (slots : Nat) : IO Unit := do
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii == "42" &&
      out.stderr.trimAscii.toString == s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"exit={out.exitCode} {out.stdout}{out.stderr}")

-- 以下探针只插入测试副本。嵌套空值、布局及堆记录都不能缩成几个整数位串。
private def mixed := r#"
typedef struct {
    uint64_t bits;
    int neg;
    uint64_t alignment, cursor;
    struct ac_record *record;
    void *reserved;
} previous_value;
_Static_assert(sizeof(ac_value) <= sizeof(previous_value), "value grew");

int main(void) {
    ac_value zero = ac_num(0, 0), empty = ac_pack(0, NULL);
    ac_value one = ac_pack(1, &zero);
    if (one.record || !ac_plain_number(ac_peek(one, 0))) ac_fail("ZERO");
    ac_value layout = zero;
    layout.alignment = 8;
    ac_value pair = ac_pack(2, (ac_value[]){empty, layout});
    if (!pair.record || ac_plain_number(ac_peek(pair, 0)) ||
        ac_peek(pair, 1).alignment != 8) ac_fail("LAYOUT");
    ac_value four = ac_pack(4, (ac_value[]){zero, zero, zero, ac_num(UINT64_MAX, 1)});
    ac_value last = ac_peek(four, 3);
    if (four.record || four.small_count != 4 || !last.neg || last.bits != UINT64_MAX) ac_fail("FOUR");
    ac_value large = ac_pack(5, (ac_value[]){zero, zero, zero, ac_num(42, 0), zero});
    if (!large.record) ac_fail("FIVE");
    ac_value outer = ac_pack(3, (ac_value[]){one, pair, large});
    ac_value copy = ac_copy(outer);
    ac_value detached = ac_copy(ac_peek(outer, 2));
    ac_drop(outer);
    ac_drop(copy);
    if (ac_peek(detached, 3).bits != 42) ac_fail("VALUE");
    ac_drop(detached);
    if (ac_records) ac_fail("DROP");
"#

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => Native.clang
    | ["--msvc"] => pure Native.Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckSmallRecords.lean [--msvc]")
  let src ← IO.FS.readFile "Tests/fixtures/small-records.ac"
  let p ← IO.ofExcept (checkProgram src)
  let reference ← IO.ofExcept p.run
  unless reference.value == 42 do throw (IO.userError s!"Lean: {reference.value}")
  let code ← IO.ofExcept p.emitC
  let alloc := "static inline ac_value ac_record_new(size_t n) {"
  let entry := "int main(void) {"
  unless (code.splitOn alloc).length == 2 && (code.splitOn entry).length == 2 do
    throw (IO.userError "找不到唯一的记录分配入口或 main")
  -- 即刻释放的记录也算额外分配，不能只检查出口时的存活计数。
  checkNative tool (code.replace alloc (alloc ++ "\n    ac_fail(\"UNEXPECTED_RECORD\");")) 1
  checkNative tool (code.replace entry mixed) 1
  match checkProgram (src.replace "impl Copy for Point {}" "") with
  | .error msg => unless msg.contains "COPY" do throw (IO.userError msg)
  | .ok _ => throw (IO.userError "允许 vec.set 覆盖 Move 元素")
  IO.println "Small records OK: 4096 updates, snapshots, overflow, fallback and Copy rejection"
