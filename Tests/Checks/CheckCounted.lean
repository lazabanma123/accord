import Accord.Interpreter
import Tests.RuntimeChecks

/-! 运行 lake env lean --run Tests/Checks/CheckCounted.lean。只通过 std.runtime.rc 的公开入口操作两个池。 -/
open System Accord RuntimeChecks

private def reject (label code : String) (decl := "") : IO Unit := do
  let src := "import std.runtime.rc; " ++ decl ++ "
    fn main = () -> i32 {
        let serial = 0;
        let p = rc_runtime(serial);
        let h = rc_new(p, 42);
        " ++ code ++ "
        0
    }"
  match checkSource src with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")
  | .error msg =>
    unless msg.contains "PRIVATE" do
      throw (IO.userError s!"{label}: unexpected diagnostic {msg}")
  IO.FS.withTempDir fun dir => do
    let file := dir / "reject.ac"
    IO.FS.writeFile file src
    let exe := if Platform.isWindows then "accord.exe" else "accord"
    let out ← IO.Process.output {
      cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
      args := #["--source-root",dir.toString,"--emit-c",file.toString]}
    unless out.exitCode == 1 && out.stdout.isEmpty && out.stderr.contains "PRIVATE" do
      throw (IO.userError s!"{label}: CLI {out.exitCode} {out.stderr}")

def main : IO Unit := do
  -- 两池首项的池内编号相同。不同的载荷检出错池访问，相同的载荷检出过期编号复活。
  let scenario ← IO.FS.readFile "examples/counted-weak.ac"
  let program ← IO.ofExcept (checkProgram scenario)
  unless primitiveOnly program.code.items && !program.sourceModule.libraries.contains "runtime.tracing" do
    throw (IO.userError "std.runtime.rc: unexpected runtime support")
  let out ← IO.ofExcept (program.run true)
  unless out.value == 42 do throw (IO.userError s!"std.runtime.rc: returned {out.value}")
  -- 临时借读自动归还一次。其余依次是错池拒收、原件、副本、新建对象、另一池的对象。
  unless out.events.count "Call rc_settle" == 1 && out.events.count "Return rc_settle" == 1 do
    throw (IO.userError "counted-weak: expected one automatic release")
  let frees ← freedPerCall out.events "rc_return"
  unless frees == [0,0,1,1,1] do
    throw (IO.userError s!"std.runtime.rc: unexpected payload releases {frees}")
  let code ← IO.ofExcept (program.emitC false)
  if code.contains "struct ac_rc" || code.contains "ac_rc_start(" then
    throw (IO.userError "std.runtime.rc: generated C still contains the old Rc runtime")
  let auto ← IO.FS.readFile "examples/counted-scope.ac"
  let run ← runSample auto "counted-scope" 4
  let settled ← freedPerCall run.events "rc_settle"
  unless settled == [0,0,1,1] do
    throw (IO.userError s!"counted-scope: unexpected payload releases {settled}")
  IO.println s!"counted-scope: {run.value}, automatic releases {settled}"
  reject "forge strong" "let forged = Strong(1, 1);"
  reject "forge weak" "let forged = Weak(1, 1);"
  reject "clone strong" "let duplicate = clone(h);"
  reject "clone wrapper" "let box = Wrapped(h); let duplicate = clone(box);"
    "struct Wrapped { item: Strong }"
  reject "clone pool" "let duplicate = clone(p);"
  reject "clone option" "let opt: Option(Strong) = Some(h); let duplicate = clone(opt);"
  reject "unpack strong" "let Strong(tag, id) = h;"
  reject "read fields" "let tag = h.tag;"
  reject "weak field" "let w = rc_weak(h); let id = w.id;"
  reject "weak write" "let w = rc_weak(h); w.tag = 2;"
  reject "nested write" "let holder = Saved(rc_weak(h)); holder.key.id = 2;"
    "struct Saved { key: Weak } impl Copy for Saved {}"
  reject "invent Copy" "let alias = h; let n = rc_count(p, h);" "impl Copy for Strong {}"
  reject "derive Copy" "let alias = h; let n = rc_count(p, h);"
    "import std.lang.reflect; derive!(Copy, Strong);"
  reject "call private settlement" "rc_settle(p, h);"
  reject "call private helper" "let next = rc_insert(p, 7);"
  reject "forge tracing handle" "let forged = Gc(1, 1);" "import std.runtime.tracing;"
  reject "mark outside collection" "let g = gc_runtime(serial); gc_mark(g, 1);" "import std.runtime.tracing;"
  IO.println s!"std.runtime.rc: {out.value}, payload releases {frees}, rejected 17 invalid programs"
