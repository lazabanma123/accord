import Std

/- 在仓库根目录下运行 lake env lean --run examples/primitives/RuntimeChecks.lean。
   只改用例入口，所有分配、归还与读写都交给同一个 Accord CLI。 -/
open System

private def replaceOnce (s marker value : String) : IO String := do
  let [a,b] := s.splitOn marker | throw (IO.userError s!"需要唯一的 {marker}")
  return a ++ value ++ b

private def check (dir : FilePath) (name source expected : String)
    (tokens : List String := []) : IO Unit := do
  let file := dir / s!"{name}.ac"
  IO.FS.writeFile file source
  let bin := if Platform.isWindows then "accord.exe" else "accord"
  let reject := expected == "ARENA_ESCAPE"
  let mode := if reject then "--check" else "--trace"
  let out ← IO.Process.output {cmd := s!".lake/build/bin/{bin}", args := #[mode,file.toString]}
  let events := out.stderr.lines.toList.map (·.trimAscii.toString)
  let reads := events.filter (·.startsWith "R token = ")
  let ok := if reject then
      out.exitCode == 1 && out.stderr.contains "ARENA_ESCAPE:" && out.stdout.isEmpty
    else
      out.exitCode == 0 && out.stdout.trimAscii.toString == expected &&
      reads == tokens.map ("R token = " ++ ·) &&
      (events.filter (· == "F token")).length == tokens.length &&
      !out.stderr.contains "Rc start" && !out.stderr.contains "Rc retain"
  unless ok do throw (IO.userError s!"{name} expected {expected}, got {out.stdout}{out.stderr}")
  IO.println s!"{name}: {expected}"

def main : IO Unit := do
  let src ← IO.FS.readFile "examples/primitives/rc-runtime.ac"
  let cases ← IO.FS.readFile "examples/primitives/rc-runtime-cases.ac.inc"
  let [defs,mainBody] := src.splitOn "fn main =" | throw (IO.userError "缺少双池入口")
  let [single,branch] := cases.splitOn "fn choose =" | throw (IO.userError "缺少分支")
  let [choice,esc] := branch.splitOn "fn escape =" | throw (IO.userError "缺少逃逸反例")
  let pair := "fn main =" ++ mainBody
  IO.FS.withTempDir fun dir => do
    check dir "two" src "32" ["11","11","22"]
    let base := defs ++ single
    for (test,value,keys) in [("scoped","42",["11"]),("exhausted","0",["11"]),
        ("stale_count","1",["11"]),("plain_clone","-1",["11","11"])] do
      let code ← replaceOnce base "scoped rt" (test ++ " rt")
      check dir test (code ++ "fn main = () -> i32 { single () }") value keys
    check dir "same_tag" (base ++ (← replaceOnce pair "run x y" "same_tag x y")) "99" ["11","11"]
    let joined := defs ++ "fn choose =" ++ choice ++ (← replaceOnce pair "run x y" "branch x y")
    let unchanged ← replaceOnce joined "right.tickets = pool;" "let spare = pool;"
    check dir "joined_no_replace" unchanged "11" ["11"]
    let direct ← replaceOnce joined "choose true left right" "left.new 32"
    check dir "direct" direct "11" ["11"]
    check dir "joined" joined "ARENA_ESCAPE"
    check dir "replace_parent" (← replaceOnce direct "right.tickets =" "left.tickets =") "ARENA_ESCAPE"
    check dir "escape" (defs ++ "fn escape =" ++ esc) "ARENA_ESCAPE"
