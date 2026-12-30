import Accord.Interpreter

/- 在仓库根目录下运行 lake env lean --run examples/primitives/ReleaseChecks.lean。
   只通过实验入口配置三项函数名，所有权移交仍由普通编译和执行流程检查。 -/
open Accord

private def change (s before after : String) : IO String := do
  let [a,b] := s.splitOn before | throw (IO.userError s!"需要唯一的 {before}")
  return a ++ after ++ b

private def run (src : String) (caller : Option String) : Check Output := do
  let some target := caller | return ← runSource src true
  let ps ← ScopedRelease.checkSource src ⟨target,"new","settle"⟩
  interpret ps true

private def verify (label src : String) (caller : Option String) (value : Int)
    (calls returns tokens cleared : Nat) : IO Unit := do
  let out ← match run src caller with
    | .error e => throw (IO.userError s!"{label}: {e}")
    | .ok r => pure r
  let count := fun event => (out.events.filter (· == event)).size
  let hooks := out.events.filter (·.startsWith "Call #impl[Release,")
  unless out.value == value && hooks.size == tokens && count "Call settle" == calls &&
      count "Call give_back" == returns && count "F token" == tokens &&
      count "F #old" == cleared do throw (IO.userError s!"{label}: {repr out}")
  IO.println s!"{label} = {value}, settle={calls}, give_back={returns}, tokens={tokens}, cleared={cleared}"

private def reject (src caller handler reason : String) : IO Unit := do
  if let .error e := checkSource src then throw (IO.userError s!"原程序未通过: {e}")
  match ScopedRelease.checkSource src ⟨caller,"new",handler⟩ with
  | .error e =>
    unless e.contains reason do throw (IO.userError e)
    IO.println s!"{caller}: {e}"
  | .ok _ => throw (IO.userError s!"意外接受 {caller}")

def main : IO Unit := do
  let src ← IO.FS.readFile "examples/primitives/rc-runtime.ac"
  let cases ← IO.FS.readFile "examples/primitives/rc-runtime-cases.ac.inc"
  let tests ← IO.FS.readFile "examples/primitives/rc-scoped.ac.inc"
  let extra ← IO.FS.readFile "examples/primitives/rc-release.ac.inc"
  let [defs,driver] := src.splitOn "fn main =" | throw (IO.userError "缺少双池入口")
  let [one,_] := cases.splitOn "fn choose =" | throw (IO.userError "缺少单池入口")
  let [common,_] := tests.splitOn "fn uncertain =" | throw (IO.userError "缺少对照")
  let base := defs ++ one ++ common ++ extra
  let single := base ++ "\nfn main = () -> i32 { single () }"
  let observe ← change single "value = scoped rt;" "value = observed rt;"
  verify "original" observe none 1 0 0 1 0
  verify "manual" (← change observe "let n = early rt;" "let n = manual rt;") none 0 0 1 1 1
  verify "auto" observe "early" 0 1 1 1 1
  -- 移交合法不代表库维护了计数。这里仍应通过编译，外层会看到泄漏的计数。
  verify "missing decrement" (← change observe "rt.count = rt.count - 1;" "")
    "early" 1 1 1 1 0
  -- 强制原池拒收。适配器必须取回 Some back，负标签来自该凭证，不能重试。
  verify "refused" (← change observe "let refused = rt.give_back h;"
    "rt.tag = 22; let refused = rt.give_back h;") "early" (-11) 1 1 1 0
  let failed ← change single "value = scoped rt;" "value = early rt;"
  verify "failed" (← change failed "made = Arena.try_new 4;" "made = Arena.try_new 1;")
    "early" (-2) 0 0 0 0
  for (flag,expected) in [("true",1),("false",-7)] do
    let path ← change single "value = scoped rt;" s!"value = snapshot rt {flag};"
    verify s!"snapshot {flag}" path "snapshot" expected 1 1 1 1
  let pair := base ++ "\nfn main =" ++ driver
  verify "same tag" (← change pair "run x y" "paired x y") "early" 99 1 2 2 2
  verify "renamed" (← change pair "run x y" "renamed x y") "renamed" 42 1 1 1 1
  reject observe "early" "give_back" "归还需要"
  reject (← change observe "let moved = first;" "let moved = clone first;") "early" "settle" "显式交接"
  reject (← change observe "let moved = first;" "let settle = 1; let moved = first;")
    "early" "settle" "遮蔽"
