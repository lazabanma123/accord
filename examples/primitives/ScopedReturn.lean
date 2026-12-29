import Accord.Interpreter

/- 实验入口。只对固定 RcRuntime 协议中选定的函数做单次改写，成功凭证不逃逸。
   不修改 Release 接口，不给任何源码函数隐式授权。 -/
open Accord

namespace ScopedReturn

-- 先算返回值，再交回凭证。错误码只用于实验中观察池拒收。
private def finish (rt h pos : Token) (value : Expr) : Array Stmt :=
  let name := fun s => {pos with text := s}
  let answer := name "#answer"
  let back := name "#rejected"
  #[.bind answer (some .i32) value,
    .bind back none (.call (name "give_back") #[.var rt,.var h]),
    .cases pos back #[
      (name "Some",some (name "_"),#[.ret pos (.num pos (-900))]),
      (name "None",none,#[.ret pos (.var answer)])]]

-- 条件和返回值不能偷偷做第二次移交。
private partial def passive : Expr → Bool
  | .num .. | .bool .. | .var .. | .field .. | .read .. => true
  | .binary _ a b => passive a && passive b
  | _ => false

-- 只处理没有重名的直线 Move 和在叶子处返回的分支。
-- 不猜测未知调用会不会换掉父对象、复制或消费凭证。
private partial def returns (rt handle : Token) (body : Array Stmt) : Check (Array Stmt) := do
  let mut out := #[]
  let mut h := handle
  for stmt in body, i in [:body.size] do
    let last := i+1 == body.size
    match stmt with
    | .bind dst _ rhs =>
      if [rt.text,h.text,"give_back","_"].contains dst.text then throw "SCOPE: 绑定遮蔽"
      match rhs with
      | .var src =>
        unless src.text == h.text do throw "SCOPE: 未知移交"
        h := dst
      | .call fn #[.var p,.var x] =>
        unless fn.text == "read" && p.text == rt.text && x.text == h.text do
          throw "SCOPE: 未知调用"
      | _ => throw "SCOPE: 不支持的凭证操作"
      out := out.push stmt
    | .ret pos value =>
      unless last do throw "SCOPE: 返回后仍有语句"
      unless passive value do throw "SCOPE: 返回表达式需要单独检查"
      return out ++ finish rt h pos value
    | .cases pos src arms =>
      unless last do throw "SCOPE: 只支持尾部 match"
      let mut lowered := #[]
      for (tag,x,arm) in arms do
        if x.any (fun t => [rt.text,h.text,"give_back"].contains t.text) then
          throw "SCOPE: 模式遮蔽"
        lowered := lowered.push (tag,x,← returns rt h arm)
      return out.push (.cases pos src lowered)
    | .branch pos cond a b =>
      unless last && passive cond do throw "SCOPE: 只支持无调用的尾部 if"
      return out.push (.branch pos cond (← returns rt h a) (← returns rt h b))
    | _ => throw "SCOPE: 不支持的控制流"
  throw "SCOPE: 缺少显式出口"

private def requirePool (f : Func) (rt : Token) : Check Unit := do
  unless f.intents.lookup rt.text == some .writeback &&
      f.params.any (fun (x,ty) => x.text == rt.text && ty == .named "RcRuntime") do
    throw "SCOPE: 需要唯一的 mut 来源"

private abbrev Arms := Array (Token × Option Token × Array Stmt)

-- 每条路径已确定一个接收者。无论直接创建还是通过函数选择，都在这里处理 Ok。
private def cleanup (f : Func) (rt result pos : Token) (arms : Arms) : Check Stmt := do
  requirePool f rt
  if result.text == rt.text || result.text == "give_back" || f.params.any (·.1.text == "give_back") then
    throw "SCOPE: 来源或归还函数被遮蔽"
  unless arms.size == 2 && arms.any (·.1.text == "Ok") && arms.any (·.1.text == "Err") do
    throw "SCOPE: 需要显式的 Ok 和 Err"
  let mut lowered := #[]
  for (tag,x,body) in arms do
    if tag.text == "Ok" then
      let some h := x | throw "SCOPE: 缺少凭证名"
      if [rt.text,"give_back","_"].contains h.text then throw "SCOPE: 无效的凭证名"
      lowered := lowered.push (tag,x,← returns rt h body)
    else lowered := lowered.push (tag,x,body)
  return .cases pos result lowered

-- 识别选择函数的一个返回点，按提供者的形参位置找调用方的实际池。
-- 标签由实际创建分支构造，不依赖池的整数 tag，也不在调用者重算条件。
private def route (producer : Func) (args : Array Expr) (tag : Token) (stmt : Stmt) :
    Check (Token × Array Stmt) := do
  let .ret pos e@(.call issue #[.var formal,_]) := stmt | throw "SCOPE: 分支未直接发出凭证"
  unless ["new","share"].contains issue.text do throw "SCOPE: 未知的凭证来源"
  requirePool producer formal
  let some i := producer.params.findIdx? (·.1.text == formal.text) | throw "SCOPE: 缺少池形参"
  let some (.var actual) := args[i]? | throw "SCOPE: 池实参必须是直接绑定"
  let ticket := {pos with text := "#issued"}
  return (actual,#[.bind ticket none e, .ret pos (.call tag #[.var ticket])])

-- 为这个调用单独生成一个普通枚举和选择函数，其他调用沿用原签名。
private def routed (m : Accord.Module) (f producer : Func) (args : Array Expr)
    (result pos : Token) (arms : Arms) : Check (Accord.Module × Array Stmt) := do
  let #[.branch p cond #[yes] #[],no] := producer.body
    | throw "SCOPE: 只支持两个直接返回的分支"
  unless passive cond && producer.ffi.isNone && producer.clauses.isEmpty &&
      !producer.total && args.size == producer.params.size do throw "SCOPE: 无法特化选择函数"
  let name := fun s => {pos with text := s}
  let origin := name "#Origin"
  let a := name "#First"
  let b := name "#Second"
  let (yesPool,yes) ← route producer args a yes
  let (noPool,no) ← route producer args b no
  let d : EnumDef := {name := origin, variants := #[(a,producer.result),(b,producer.result)]}
  let choose := {producer with
    name := name "#routed", exported := false
    result := .named origin.text, body := #[.branch p cond yes no]}
  let tmp := name "#route"
  let code := #[Stmt.bind tmp none (.call choose.name args), .cases pos tmp #[
    (a,some result,#[← cleanup f yesPool result pos arms]),
    (b,some result,#[← cleanup f noPool result pos arms])]]
  return ({m with enums := m.enums.push d, funcs := m.funcs.push choose},code)

def prepare (m : Accord.Module) (target : String) : Check Accord.Module := do
  let some i := m.funcs.findIdx? (·.name.text == target) | throw "SCOPE: 未找到目标"
  let f := m.funcs[i]!
  let #[.bind result none (.call make args), .cases pos scrut arms] := f.body
    | throw "SCOPE: 需要创建后立即 match"
  unless result.text == scrut.text && f.result == .i32 do throw "SCOPE: 需要匹配创建结果并返回 i32"
  let (m,body) ← if make.text == "new" then do
      let #[.var rt,_] := args | throw "SCOPE: 缺少直接接收者"
      pure (m,#[f.body[0]!,← cleanup f rt result pos arms])
    else do
      let some producer := m.funcs.find? (·.name.text == make.text) | throw "SCOPE: 未知的选择函数"
      routed m f producer args result pos arms
  return {m with funcs := m.funcs.set! i {f with body}}

end ScopedReturn

-- 与普通检查器入口共用特化、资源投影、授权和执行器。只在特化后改写选定函数。
private def runCase (src : String) (target : Option String) : Check Output := do
  let m ← Stage.prepare src
  let m ← match target with
    | none => pure m
    | some name => do
      let _ ← compile m
      ScopedReturn.prepare m name
  interpret (← compile m) true

private def verify (label src : String) (target : Option String) (answer : Int)
    (returns tokens : Nat) (frees : Nat := returns) : IO Unit := do
  let out ← match runCase src target with
    | .ok out => pure out
    | .error e => throw (IO.userError s!"{label}: {e}")
  let count := fun s => (out.events.filter (· == s)).size
  unless out.value == answer && count "Call give_back" == returns && count "F token" == tokens &&
      count "F #old" == frees do throw (IO.userError s!"{label}: {repr out}")
  IO.println s!"{label} = {out.value}, give_back={returns}, tokens={tokens}"

-- 先确认原程序通过检查，再确认拒绝来自改写边界。
private def unsupported (src target reason : String) : IO Unit := do
  match runCase src target with
  | .error e =>
    unless e == "SCOPE: " ++ reason do throw (IO.userError e)
    IO.println s!"{target} rejected: {e}"
  | .ok _ => throw (IO.userError s!"意外改写 {target}")

private def replaceOnce (s before after : String) : IO String := do
  let [a,b] := s.splitOn before | throw (IO.userError s!"需要唯一的 {before}")
  return a ++ after ++ b

def main : IO Unit := do
  let src ← IO.FS.readFile "examples/primitives/rc-runtime.ac"
  let cases ← IO.FS.readFile "examples/primitives/rc-runtime-cases.ac.inc"
  let tests ← IO.FS.readFile "examples/primitives/rc-scoped.ac.inc"
  let [defs,mainBody] := src.splitOn "fn main =" | throw (IO.userError "缺少双池入口")
  let [one,branch] := cases.splitOn "fn choose =" | throw (IO.userError "缺少单池入口")
  let [choose,_] := branch.splitOn "fn branch =" | throw (IO.userError "缺少分支")
  let base := defs ++ one ++ "\nfn choose =" ++ choose ++ tests
  let driver := base ++ "\nfn main = () -> i32 { single () }"
  let single ← replaceOnce driver "scoped rt;" "stale_count rt;"
  verify "original" single none 1 0 1
  verify "manual" (← replaceOnce single "answer = early rt;" "answer = manual rt;") none 0 1 1
  verify "auto" single "early" 0 1 1
  -- 归还目标和调用次数都正确，仍可能漏掉池内的计数更新。
  let broken ← replaceOnce single "rt.count = rt.count - 1;" ""
  verify "missed decrement" broken "early" 1 1 1 0
  for (pick,expected) in [("true",1),("false",-7)] do
    let code ← replaceOnce driver "scoped rt;" s!"snapshot rt {pick};"
    verify s!"snapshot {pick}" code "snapshot" expected 1 1
  let failed ← replaceOnce driver "scoped rt;" "early rt;"
  verify "new failed" (← replaceOnce failed "arena.try_new 4;" "arena.try_new 1;") "early" (-2) 0 0
  let pair := base ++ "\nfn main =" ++ (← replaceOnce mainBody "run x y" "paired x y")
  verify "two pools" pair "early" 99 2 2
  let shadow ← replaceOnce single "let moved = first;" "let rt = first;"
  let shadow ← replaceOnce shadow "let value = rt.read moved;" "let value: Option i32 = Some 32;"
  unsupported shadow "early" "绑定遮蔽"
  let cloned ← replaceOnce single "let moved = first;" "let moved = clone first;"
  unsupported cloned "early" "不支持的凭证操作"
  -- 包装层只转发结果，实验未获得它的来源摘要。不能直接挑选一个 mut 实参。
  let wrapped ← replaceOnce driver "let made = choose flag a b;" "let made = relay flag a b;"
  unsupported (wrapped ++ "
fn relay = flag: Bool -> a: mut RcRuntime -> b: mut RcRuntime -> Result (Rc i32) AllocError {
    choose flag a b
}") "uncertain" "只支持两个直接返回的分支"
  for pick in ["true","false"] do
    let routed ← replaceOnce pair "paired x y" s!"routed_new x y {pick}"
    verify s!"unmodified {pick}" routed none (-11) 0 2
    verify s!"new {pick}" routed "uncertain" 32 2 2
    let share ← replaceOnce pair "paired x y" s!"routed_share x y {pick}"
    let room ← replaceOnce share "let b = arena.try_new 4;" "let b = arena.try_new 8;"
    verify s!"share {pick}" room "use_copy_here" (if pick == "true" then 12 else 21) 3 3 2
    let full ← replaceOnce share "let a = arena.try_new 8;" "let a = arena.try_new 4;"
    verify s!"share full {pick}" full "use_copy_here" (-2) 2 2
