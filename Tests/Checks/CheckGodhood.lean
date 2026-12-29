import Tests.RuntimeChecks

/-! 对照显式传参、只注入参数、同时生成入口和注入参数。 -/
open Accord RuntimeChecks

private def body := "{
    let garbage = gc_new(gc, 100);
    let answer = gc_new(gc, 42);
    let root: Option(Gc) = Some(answer);
    let freed = gc_collect(gc, root);
    match freed {
        Some(n) => { if n != 1 { return -1; } }
        None => { return -2; }
    }
    let result = gc_read(gc, answer);
    match result {
        Some(n) => { return n; }
        None => { return -3; }
    }
}"

private def manual := "
fn main = () -> i32 {
    let serial = 0;
    let gc = gc_runtime(serial);
    program(gc)
}
fn program = gc: mut GcRuntime -> i32 " ++ body

private def program := "\nfn program = () -> i32 " ++ body

private def injected := "
inject!(gc, GcRuntime);
fn main = () -> i32 {
    let serial = 0;
    let gc = gc_runtime(serial);
    program()
}" ++ program

-- main 在 inject! 前，必须显式把池交给 program。只有后续声明接受注入。
private def generatedEntry := "
fn summon_garbage_collector = source: Decls -> Decls {
    quote {
        fn main = () -> i32 {
            let serial = 0;
            let runtime = gc_runtime(serial);
            program(runtime)
        }
        inject!(gc, GcRuntime);
        #source
    }
}

summon_garbage_collector!();" ++ program

private def trace (name src : String) : IO (Array String) := do
  let out ← runSample src name 4
  let events := out.events
  unless (← freedPerCall events "gc_collect") == [1] do
    throw (IO.userError s!"{name}: expected one payload release during collection")
  let reads := events.filter fun e => e == "Return gc_collect" || e == "Call gc_read" ||
    e == "Return gc_read" || e.startsWith "R value = "
  unless reads == #["R value = 42", "Return gc_collect", "Call gc_read",
                    "R value = 42", "Return gc_read"] do
    throw (IO.userError s!"{name}: unexpected mark/read sequence {reads}")
  -- quote 会重命名 main 的局部池。核对退出时两次 F 的身份和顺序后，
  -- 只略去这对带局部名字的事件，其余调用、Move、读写和释放逐项对照。
  let "F heap" :: node :: child :: "Return program" :: rest := events.toList.reverse |
    throw (IO.userError s!"{name}: expected pool cleanup before heap release")
  unless node.startsWith "F #" && node.endsWith ".head.Some" &&
      child == node ++ " child depth=1" &&
      !rest.any (·.contains " child depth=") do
    throw (IO.userError s!"{name}: unexpected pool cleanup {child}, {node}")
  return rest.reverse.toArray

private def reject (src code : String) : IO Unit := do
  let .error why := checkSource src | throw (IO.userError s!"expected {code}")
  unless why.contains (code ++ ":") do throw (IO.userError s!"expected {code}, got {why}")

private def operations := "import std.experiments.lang.managed;
fn main = () -> i32 {
    let serial = 0;
    let pool = gc_runtime(serial);
    let a = as_gc(pool, 40);
    let b = as_gc(pool, 2);
    let sum = add(pool, a, b);
    match sum {
        None => { return -1; }
        Some(h) => {
            let answer = gc_read(pool, h);
            match answer {
                Some(n) => { return n; }
                None => { return -2; }
            }
        }
    }
}"

private def checkOperations : IO Unit := do
  let out ← runSample operations "As/Add" 6
  unless (out.events.filter (·.startsWith "R value = ")) ==
      #["R value = 40", "R value = 2", "R value = 42"] do
    throw (IO.userError s!"unexpected reads {out.events}")
  for bad in ["let other = gc_runtime(serial); let b = as_gc(other, 2);",
              "let b = as_gc(pool, 2); let root: Option(Gc) = Some(a); gc_collect(pool, root);"] do
    let src := operations.replace "let b = as_gc(pool, 2);" bad
    let result ← IO.ofExcept (runSource src)
    unless result.value == -1 do throw (IO.userError "Add accepted a foreign or stale handle")
  let .error msg := runSource (operations.replace "pool, 40" "pool, 2147483647") |
    throw (IO.userError "Add must check overflow")
  unless msg.contains "OVERFLOW:" do throw (IO.userError msg)
  IO.println "As/Add: 42, foreign and stale handles rejected, checked overflow"

private def plain := "fn increment = x: i32 -> i32 { add(x, 1) }
fn program = () -> i32 {
    let start = 40;
    increment(increment(start))
}"

private def lifted := "import std.experiments.lang.lift;
fn main = () -> i32 {
    let serial = 0;
    let pool = gc_runtime(serial);
    let answer = program(pool);
    match answer {
        None => { return -1; }
        Some(h) => {
            let result = gc_read(pool, h);
            match result {
                Some(n) => { return n; }
                None => { return -2; }
            }
        }
    }
}
lift_i32!();
inject!(gc, GcRuntime);
"

private def checkLift : IO Unit := do
  let original ← IO.ofExcept (runSource (plain ++ "\nfn main = () -> i32 { program() }"))
  let out ← runSample (lifted ++ plain) "lift_i32!" 10
  unless original.value == out.value &&
      (out.events.filter (· == "Call #impl[Add,Gc].add")).size == 2 &&
      (out.events.filter (· == "Call #impl[As,i32].as_gc")).size == 5 do
    throw (IO.userError "increment must use both managed operations")
  for src in ["fn program = () -> i32 { add(add(43, -2), 1) }",
              "fn start = () -> i32 { 42 } fn program = () -> i32 { start() }",
              "fn plus = a: i32 -> b: i32 -> i32 { return add(a, b); }
               fn program = () -> i32 { plus(40, 2) }"] do
    let result ← IO.ofExcept (runSource (lifted ++ src))
    unless result.value == 42 do throw (IO.userError s!"wrong lift: {src}")
  for src in ["pub fn program = () -> i32 { 42 }",
              "fn program = () -> Bool { true }",
              "fn program = () -> i32 { let gc = 42; gc }",
              "fn program = () -> i32 { foreign(42) }",
              "fn program = () -> i32 { if true { return 42; } 0 }",
              "fn program = () -> i32 { return 1; 42 }"] do
    reject (lifted ++ src) "REFLECT"
  IO.println "lift_i32!: two increments, nested add, zero/multiple arguments, rejected unsupported forms"

private def gcHeader := "import std.forbidden.gc;\nsummon_garbage_collector!();\n"

private def checkRoot : IO Unit := do
  for (src,slots,freed) in [(plain,10,4), ("fn program = () -> i32 { 42 }",2,0),
      ("fn program = () -> i32 { let live = 42; let garbage = 7; live }",4,1)] do
    let out ← runSample (gcHeader ++ src) "summon_garbage_collector!" slots
    unless (← freedPerCall out.events "gc_collect") == [freed] do
      throw (IO.userError s!"wrong root or sweep count for {src}")
    let calls := out.events.filter fun e => ["Return program","Call gc_collect",
      "Return gc_collect","Call gc_read","Return gc_read","F heap"].contains e ||
      e.contains " child depth="
    let "F heap" :: child :: "Return gc_read" :: "Call gc_read" :: "Return gc_collect" ::
        "Call gc_collect" :: "Return program" :: before := calls.toList.reverse |
      throw (IO.userError s!"unexpected collection point {calls}")
    unless child.endsWith " child depth=1" && !before.any (·.contains " child depth=") do
      throw (IO.userError s!"wrong final cleanup {calls}")
  -- 刻意漏根。资源检查仍能通过，读回必须失败，不能拿常量 42 冒充。
  let template ← IO.FS.readFile "stdlib/forbidden/gc.ac"
  let broken := template.replace "let root: Option(Gc) = Some(h);" "let root: Option(Gc) = None;"
  let lost ← IO.ofExcept (runSource (broken ++ "\nsummon_garbage_collector!();\n" ++ plain) true)
  unless lost.value == -3 && (← freedPerCall lost.events "gc_collect") == [5] do
    throw (IO.userError "missing-root control should lose all five payloads")
  IO.println "automatic result root: 4/0/1 swept, exactly one retained, missing root detected"

def main (args : List String) : IO Unit := do
  let runtime ← IO.FS.readFile "examples/runtimes/default.ach"
  let withDI := "import std.lang.di;\n" ++ runtime
  let generated := withDI ++ generatedEntry
  if args == ["--source"] then
    IO.println generated
    return
  checkOperations
  checkLift
  checkRoot
  let reference ← trace "manual" (runtime ++ manual)
  for (name,src) in [("inject!",withDI ++ injected), ("summon_garbage_collector!",generated)] do
    unless (← trace name src) == reference do
      throw (IO.userError s!"{name}: trace differs from manual handoff")
  reject (generated.replace "program(runtime)" "program()") "ARITY"
  reject (generated.replace "let garbage" "let stolen = gc; let garbage") "MOVED"
  IO.println "manual = inject! = summon_garbage_collector!: 42, sweep 1, exit 1, 4 slots, OOM with 3"
  IO.println "Rejected missing runtime (ARITY) and use after move (MOVED)"
