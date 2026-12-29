import Accord.Interpreter

/-! 运行时原型共用的指令、堆配额与回收检查。 -/
namespace RuntimeChecks
open Accord

-- 只依赖默认检查与解释入口。用正面清单检查所有过程（含未走到的分支）。
-- 不能靠 std.experiments.runtime.rc、宿主、任务、向量或额外存储操作绕过本实验。
def primitiveOnly (ps : Array Procedure) : Bool :=
  ps.all fun p => p.code.allOps fun op =>
    match op with
    | .mem .. | .port .. | .vacant .. | .fresh .. | .push .. | .get .. | .set ..
    | .binary .. | .pack .. | .field .. | .drop | .invoke .. | .ret | .seal ..
    | .openCell .. | .inactive .. | .gather .. => true
    | _ => false

-- 观察真实载荷的 F。重建链表外壳或最终销毁整池都不能冒充一次及时回收。
def freedPerCall (events : Array String) (name : String) : IO (List Nat) := do
  let mut out := #[]
  let mut active := false
  let mut n := 0
  for e in events do
    if e == "Call " ++ name then
      if active then throw (IO.userError s!"nested {name}")
      active := true
      n := 0
    if e == "F value" then
      unless active do throw (IO.userError s!"unexpected payload release outside {name}")
      n := n + 1
    if e == "Return " ++ name then
      unless active do throw (IO.userError s!"unexpected return from {name}")
      active := false
      out := out.push n
  if active then throw (IO.userError s!"missing return from {name}")
  return out.toList

def runSample (src : SourceText) (name : String) (limit : Nat) : IO Output := do
  let ps ← IO.ofExcept (checkSource src)
  unless primitiveOnly ps do throw (IO.userError s!"{name}: unexpected runtime support")
  let out ← IO.ofExcept (interpret ps true 1000000 (some limit))
  unless out.value == 42 do throw (IO.userError s!"{name}: returned {out.value}")
  let .error why := interpret ps false 1000000 (some (limit-1)) |
    throw (IO.userError s!"{name}: expected OOM with {limit-1} slots")
  unless why.contains "OOM:" do throw (IO.userError why)
  return out

end RuntimeChecks
