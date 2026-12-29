import Accord.Interpreter
import Accord.Backend.Native

/-! 在仓库根目录下运行 lake env lean --run Tests/Checks/CheckSnapshots.lean [--msvc]。 -/
open Accord

-- 第一行只有 -0.0 需要单独存高半字，第二行的两个宽字段必须保留记录。
private def program := r#"
import std.collections.vec;

struct Row { a: i32, b: u32, c: f64, d: i32, e: i64, f: i32, g: i32 }
impl Copy for Row {}

fn exercise = () -> Result i32 AllocError {
    let rows = vec.try_new Row 1 |?;
    let first = Row (-2147483648) 4294967295 (-0.0) (-1) (-7) 3 42;
    let n = vec.try_push rows first |?;
    let saved = vec.get rows 0;
    let second = Row 0 1 1.5 2 (-9223372036854775808) 4 5;
    if vec.set rows 0 second == false { return Ok 1; }
    let latest = vec.get rows 0;
    let popped = vec.pop rows;
    match popped {
        Some v => { if v.g != 5 { return Ok 2; } }
        None => { return Ok 3; }
    }
    match latest {
        Some v => {
            if v.c != 1.5 { return Ok 4; }
            if v.e != (-9223372036854775808) { return Ok 5; }
        }
        None => { return Ok 6; }
    }
    match saved {
        Some v => {
            if v.a != (-2147483648) { return Ok 7; }
            if v.b != 4294967295 { return Ok 8; }
            if f64_to_bits v.c != 0x8000000000000000 { return Ok 9; }
            if v.d != (-1) { return Ok 10; }
            if v.e != (-7) { return Ok 11; }
            if v.f != 3 { return Ok 12; }
            return Ok v.g;
        }
        None => { return Ok 13; }
    }
}

fn run_test = () -> i32 {
    let result = exercise ();
    match result { Ok n => { return n; } Err _ => { return -1; } }
}
"#

private def serialSrc := program ++ "fn main = () -> i32 { run_test () }"

private def taskSrc := "import std.concurrency.task;\n" ++ program ++ r#"
fn plus = a: i32 -> i32 { add a 1 }

fn main = () -> i32 {
    let seed = heap.new 41;
    let job = spawn plus seed;
    let answer = result job;
    if answer != 42 { return 1; }
    run_test ()
}
"#

private def probe := r#"
/* Tests use one ordinary slot repeatedly. Check snapshots after its owner is gone. */
static ac_value snapshot(ac_cell *p, size_t n) {
    if (p->items[0].v.record) ac_fail("VECTOR_RETAIN");
    probing = 1;
    ac_value value = ac_element(p, ac_num(0, 0), 1, 1);
    probing = 0;
    if (value.record || (value.small_count & 7u) != n || ac_rc_key(value) ||
        ac_plain_number(value)) ac_fail("SNAPSHOT");
    return value;
}

static void verify(ac_value v, const ac_value *expected, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        ac_value x = ac_peek(v, i);
        if (!ac_plain_number(x) || x.bits != expected[i].bits ||
            x.neg != expected[i].neg) ac_fail("FIELD_BITS");
    }
    ac_drop(v);
}

/* A noncompressible value still needs its own retain while the slot is alive. */
static void fallback(ac_cell *p, ac_value value) {
    ac_append(p, (ac_slot){.v = value}, 1, 1);
    ac_value saved = ac_element(p, ac_num(0, 0), 1, 1);
    if (!saved.record || saved.record != p->items[0].v.record ||
        saved.small_count || AC_REFS(saved.record) != 2) ac_fail("FALLBACK");
    ac_drop(ac_take(p, 1, 1).v);
    if (AC_REFS(saved.record) != 1) ac_fail("RETAIN");
    ac_drop(saved);
}

static ac_value capture(ac_value *args) { return ac_copy(args[0]); }

int main(int argc, char **argv) {
    (void)argv;
    ac_value layout = {.bits = 1, .alignment = 1};
    ac_cell *p = ac_init_cell(ac_try_cell(), layout);
    ac_value narrow[] = {
        ac_num(UINT64_C(0xffffffff00000000), 1), ac_num(UINT32_MAX, 0),
        ac_num(UINT64_MAX, 1), ac_num(0, 0), ac_num(UINT64_C(0xffffffff80000000), 1),
        ac_num(UINT32_C(0x80000000), 0), ac_num(UINT64_MAX - 3, 1), ac_num(1, 0)
    };
    for (size_t n = 5; n <= 7; ++n) {
        for (size_t k = 0; k < n; ++k) {
            ac_value items[7];
            for (size_t i = 0; i < n; ++i) items[i] = narrow[i];
            items[k] = k % 2 ? ac_num(UINT64_C(0x80000000aabbccdd), 1)
                             : ac_num(UINT64_C(0x7ff80000aabbccdd), 0);
            ac_value first = ac_pack(n, items);
            if (!first.record) ac_fail("PACK");
            ac_append(p, (ac_slot){.v = first}, 1, 1);
            ac_value saved = snapshot(p, n);
            ac_set_element(p, ac_num(0, 0), ac_pack(n, narrow), 1, 1);
            ac_value latest = snapshot(p, n);
            if (argc > 1) {
                (void)ac_peek(latest, n);
                ac_fail("MISSED_FIELD_BOUND");
            }
            ac_set_element(p, ac_num(0, 0), ac_copy(saved), 1, 1);
            verify(ac_take(p, 1, 1).v, items, n);
            verify(saved, items, n);
            verify(latest, narrow, n);
        }
    }
    fallback(p, ac_pack(8, narrow));
    ac_value fn = ac_pack(5, narrow);
    fn.record->code = capture;
    fn.record->arity = 6;
    fallback(p, fn);
    narrow[4] = ac_pack(0, NULL);
    fallback(p, ac_pack(5, narrow));
    narrow[4] = ac_num(0, 0);
    narrow[4].alignment = 8;
    fallback(p, ac_pack(5, narrow));
    struct ac_rc owner = {0};
    narrow[4] = ac_num(0, 0);
    narrow[4].rc = &owner;
    fallback(p, ac_pack(5, narrow));
    narrow[4] = ac_num(UINT64_MAX, 0);
    narrow[0] = ac_num(UINT64_C(0x8000000000000000), 1);
    fallback(p, ac_pack(5, narrow));
    ac_free(p);
    if (ac_records) ac_fail("DROP");
"#

private def check (tool : Native.Toolchain) (code : String) (slots : Nat) (probeBounds := false) : IO Unit := do
  let out ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile tool dir code (audit := true)
    if probeBounds then
      let bad ← IO.Process.output {cmd := exe.toString, args := #["bounds"]}
      unless bad.exitCode == 1 && bad.stdout.isEmpty && bad.stderr.trimAscii == "FIELD" do
        throw (IO.userError s!"字段索引越界必须触发 FIELD，得到 {bad.exitCode} {bad.stderr}")
    IO.Process.output {cmd := exe.toString}
  unless out.exitCode == 0 && out.stdout.trimAscii == "42" &&
      out.stderr.trimAscii.toString == s!"alloc={slots} free={slots}" do
    throw (IO.userError s!"exit={out.exitCode} {out.stdout}{out.stderr}")

def main (args : List String) : IO Unit := do
  let tool ← match args with
    | [] => Native.clang
    | ["--msvc"] => pure Native.Toolchain.msvc
    | _ => throw (IO.userError "Tests/Checks/CheckSnapshots.lean [--msvc]")
  let serial ← IO.ofExcept (checkProgram serialSrc)
  let plain ← IO.ofExcept serial.emitC
  unless plain.contains "#define AC_VECTOR_VALUES 0" do throw (IO.userError "串行路径不应增加压缩成本")
  check tool plain 1
  -- 同一组写入在实际使用任务的翻译单元中才触发压缩。
  let p ← IO.ofExcept (checkProgram taskSrc (grants := ["Thread"]))
  let reference ← IO.ofExcept p.run
  unless reference.value == 42 do throw (IO.userError s!"Lean: {reference.value}")
  let code ← IO.ofExcept p.emitC
  let entry := "int main(void) {"
  let copy := "static inline ac_value ac_copy(ac_value v) {"
  unless code.contains " = ac_element(" && (code.splitOn entry).length == 2 &&
      (code.splitOn copy).length == 2 do throw (IO.userError "没有命中普通向量读取路径")
  unless code.contains "#define AC_VECTOR_VALUES 1" do throw (IO.userError "任务路径未启用快照")
  check tool code 3
  -- 只在 C 测试副本里拦截读快照期间对堆记录的复制。回退路径仍须正确增减引用。
  let instrumented := code.replace copy ("static int probing;\n" ++ copy ++
    "\n    if (probing && v.record) ac_fail(\"SNAPSHOT_RETAIN\");")
  check tool (instrumented.replace entry probe) 4 (probeBounds := true)
  IO.println "Snapshots OK: 5–7 fields, every wide position, signs, overwrite, take and fallbacks"
