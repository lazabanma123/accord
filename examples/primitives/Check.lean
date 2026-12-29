import Std

/- 只观察真实 CLI，不给 Accord 程序提供任何运行时操作。 -/
private def run (name : String) (args : Array String) (exitCode : UInt32 := 0) :
    IO IO.Process.Output := do
  let bin := if System.Platform.isWindows then "accord.exe" else "accord"
  let path := s!"examples/primitives/{name}.ac"
  let out ← IO.Process.output {cmd := s!".lake/build/bin/{bin}", args := args.push path}
  unless out.exitCode == exitCode do
    throw (IO.userError s!"{name} {args}: exit={out.exitCode}\n{out.stdout}{out.stderr}")
  return out

private def expect (name : String) (out : IO.Process.Output) (answer : String) : IO Unit := do
  unless out.stdout.trimAscii.toString == answer do
    throw (IO.userError s!"{name}: expected {answer}, got {out.stdout}{out.stderr}")

def main : IO Unit := do
  for (name, answer, slots) in [("counted","42",1),("tracegc","42",10),("slab","42",2),
      ("borrow","42",1),("resume","42",2),("interleave","35",1),("atomic-slot","42",2)] do
    let trace ← run name #["--trace"]
    expect name trace answer
    let events := trace.stderr.lines.toList.map (·.trimAscii.toString)
    if name == "tracegc" then
      let frees := events.filter (· == "F value")
      unless frees.length == 5 do throw (IO.userError s!"载荷释放次数 {frees.length}，预期 5")
    if name == "atomic-slot" then
      let reads := (events.filter (·.startsWith "R ")).map fun line => (line.splitOn " = ").getLast?
      let frees := events.filter (fun e => e.startsWith "F " && e != "F heap")
      unless reads == [some "7",some "35",some "35",some "7"] && frees.length == 4 do
        throw (IO.userError s!"单槽交接的读取或清理错误 {events}")
    if name == "counted" then
      let order := events.filter (fun e => e == "Call start" || e == "F #old")
      unless order == ["Call start","F #old","Call start","F #old"] do
        throw (IO.userError s!"单槽回收顺序错误 {order}")
    expect name (← run name #["--heap-limit",toString slots]) answer
    let low ← run name #["--heap-limit",toString (slots - 1)] 1
    unless low.stderr.contains "OOM:" do throw (IO.userError low.stderr)
    IO.println s!"{name}: {answer}, heap={slots}"
  for (name,code) in [("release-pool","INTERFACE"),("shared-write","ACCESS")] do
    let out ← run name #["--check"] 1
    unless out.stderr.contains (code ++ ":") do throw (IO.userError out.stderr)
    IO.println s!"{name}: {code}"
