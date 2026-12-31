import Accord.Interpreter
import Accord.IR.ActiveCalls

/-! 供仓库内示例和外部路径包复用的投影、堆配额与回收检查。 -/
namespace RuntimeChecks
open Accord

-- 只依赖默认检查与解释入口。用正面清单检查所有过程（含未走到的分支）。
-- 不能依赖宿主、任务、向量或额外存储操作绕过本实验。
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

-- 枚举计算指令，新增构造时必须显式决定是否直接产生整槽操作。
-- 对没有直接映射的指令，只统计出现情况，不推断它没有资源影响。
private def mapping : Op → String × Bool
  | .mem .. => ("mem",true)
  | .port .. => ("port",true)
  | .acquire .. => ("acquire",true)
  | .vacant .. => ("vacant",true)
  | .fresh .. => ("fresh",true)
  | .duplicate .. => ("duplicate",true)
  | .push .. => ("push",false)
  | .get .. => ("get",false)
  | .set .. => ("set",false)
  | .binary .. => ("binary",false)
  | .text .. => ("text",false)
  | .floating .. => ("floating",false)
  | .convert .. => ("convert",false)
  | .pack .. => ("pack",false)
  | .field .. => ("field",false)
  | .drop => ("drop",false)
  | .function .. => ("function",false)
  | .apply .. => ("apply",false)
  | .invoke _ args target fields _ =>
    ("invoke",args.any (·.1.heap) || target.isSome || (fields.getD []).any (·.2.resource))
  | .ret => ("ret",false)
  | .seal _ fields => ("seal",fields.any (·.2.resource))
  | .openCell _ fields _ => ("openCell",fields.any (·.2.resource))
  | .inactive .. => ("inactive",false)
  | .gather .. => ("gather",false)
  | .host .. => ("host",false)
  | .worker .. => ("worker",false)
  | .launch .. => ("launch",false)
  | .available => ("available",false)
  | .storage .. => ("storage",false)
  | .elements (.append _ _ ty) _ | .elements (.take _ _ ty _) _ => ("elements",ty.resource)
  | .elements .. => ("elements",false)

private def collectOps (seen : List String) (ops : List Op) :=
  ops.foldl (fun acc op => acc.insert (mapping op).1) seen

def collect (seen : List String) : Code → List String
  | .block ops => collectOps seen ops
  | .seq a b | .branch a b => collect (collect seen a) b
  | .loop test body => collect (collectOps seen test) body
  | .exit _ => seen

structure Counts where
  seen : List String := []
  direct : Nat := 0
  returns : Nat := 0
  loops : Nat := 0
  replay : Nat := 0
  callsWithNames : Nat := 0
  emptyEntries : Nat := 0
  sharedFormals : Nat := 0
  resourceResults : Nat := 0
  dependentResults : Nat := 0
  withPayload : Nat := 0
  unresolved : Nat := 0

def Counts.total (s : Counts) := s.direct + s.returns + s.loops + s.replay

def classify (file : String) (ps : Array Procedure) (init : Counts) : IO Counts := do
  let mut s := init
  unless PortScan.audit ps do
    let problem := (ps.find? fun p => !PortScan.checkOne ps p).map (·.name)
    throw (IO.userError s!"{file}/{problem.getD "?"}: call port mismatch")
  let views := ps.map ReturnCheck.view
  let candidates := Active.infer ps
  for p in ps do
    unless Active.validate candidates p do throw (IO.userError s!"{file}/{p.name}: unresolved return inputs")
    unless p.code.allOps (fun op => (Active.access op).isNone) do
      s := {s with withPayload := s.withPayload + 1}
      let gaps := (Active.report candidates p).unresolved
      unless gaps.isEmpty do
        s := {s with unresolved := s.unresolved + 1}
        throw (IO.userError s!"{file}/{p.name}: unresolved accesses {gaps}")
    unless p.accessOK do throw (IO.userError s!"{file}/{p.name}: resource access mismatch")
    unless p.code.allOps (CallCheck.closure ps) do throw (IO.userError s!"{file}/{p.name}: closure mismatch")
    unless p.code.allOps (CallCheck.check ps) do throw (IO.userError s!"{file}/{p.name}: call mismatch")
    unless FrameInputs.check ps p do throw (IO.userError s!"{file}/{p.name}: missing call inputs")
    unless CallStack.check p do throw (IO.userError s!"{file}/{p.name}: missing value arguments")
    unless p.code.allOps (ReturnCheck.check views) do throw (IO.userError s!"{file}/{p.name}: return mismatch")
    unless ReturnControl.check p do throw (IO.userError s!"{file}/{p.name}: return control mismatch")
    unless ExitPorts.check p do throw (IO.userError s!"{file}/{p.name}: exit ports mismatch")
    if p.modes.contains .shared then s := {s with sharedFormals := s.sharedFormals + 1}
    if p.output.isSome then
      unless Activation.checked p do
        throw (IO.userError s!"{file}/{p.name}: unresolved single result origin")
      let used := (Activation.demand p).any fun i =>
        i != 0 && p.modes[i-1]?.any Passing.heap
      s := {s with resourceResults := s.resourceResults + 1
                   dependentResults := s.dependentResults + (if used then 1 else 0)}
    unless p.code.allOps (fun
      | op@(.invoke ..) => (PortScan.mentioned op).isEmpty
      | _ => true) do s := {s with callsWithNames := s.callsWithNames + 1}
    if PortScan.usesEmpty ps p.name then s := {s with emptyEntries := s.emptyEntries + 1}
    unless p.code.allOps (fun op => (mapping op).2 == !op.effects.isEmpty) do
      throw (IO.userError s!"{file}/{p.name}: unexpected instruction mapping")
    s := {s with seen := collect s.seen p.code}
    let q := p.code.project
    unless q.check do throw (IO.userError s!"{file}/{p.name}: projection failed")
    if q.strict?.isSome then s := {s with direct := s.direct + 1}
    else if q.routesReturns then s := {s with returns := s.returns + 1}
    else if q.routesExits then s := {s with loops := s.loops + 1}
    else
      IO.println s!"replay {file}/{p.name}"
      s := {s with replay := s.replay + 1}
  return s

end RuntimeChecks
