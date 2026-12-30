import Accord.Interpreter
import Accord.Source
import Accord.IR.ActiveCalls
import Accord.Proof.PortEntry
import Accord.Proof.Soundness
import Tests.RuntimeChecks

/-! 对最终 Procedure 复查资源投影。按程序统计，同名的库过程在不同程序中分别计入。
    运行 lake env lean --run Tests/Checks/CheckProjection.lean。拒绝类别和原生对照由 CheckC11 检查。 -/
open Accord

-- 同一行可以只保护前缀。交换位置或向受保护列装入占位都必须使复核失败。
private def protectedRow : Active.Table := {bound := some 1}
private def recordFields : Active.Fields := [(7,.cell .i32), (8,.cell .i32)]
#guard Active.packs protectedRow {holes := [8]} (.seal 1 recordFields)
#guard !Active.packs protectedRow {holes := [7]} (.seal 1 recordFields)
#guard !Active.packs {bound := none} {holes := [8]} (.seal 1 recordFields)
#guard Active.extracted protectedRow (.openCell 1 recordFields []) == [8]
#guard !Active.packs protectedRow {} (.elements (.swapLast 1 2) {size := 8,alignment := 8})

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

private def collect (seen : List String) : Code → List String
  | .block ops => collectOps seen ops
  | .seq a b | .branch a b => collect (collect seen a) b
  | .loop test body => collect (collectOps seen test) body
  | .exit _ => seen

private structure Counts where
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

private def Counts.total (s : Counts) := s.direct + s.returns + s.loops + s.replay

private def classify (file : String) (ps : Array Procedure) (init : Counts) : IO Counts := do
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

-- 直接检查代表程序的端口。只依赖名字之间的关系，不固定降解器的编号。
private def proc (ps : Array Procedure) (name : String) : IO Projection := do
  let some p := ps.find? (·.name == name) | throw (IO.userError s!"missing {name}")
  return p.code.project

open SHITalgebra.Owner in
private def linear : Projection → Option (List Instr)
  | .block xs => some xs
  | .seq a b => List.append <$> linear a <*> linear b
  | .exit .returned => some []
  | _ => none

private def sample (name : String) (ps : Array Procedure) : IO Unit := do
  let some ops := linear (← proc ps "main") | throw (IO.userError name)
  let ok := match name, ops with
    | "move", [.create 0 ..,.create a ..,.move x y,.read r,.write w _,.read z,.free f,.free 0] =>
      a == x && [r,w,z,f].all (· == y)
    | "clone", [.create 0 ..,.create a ..,.read r,.create b ..,.write w _,.read s,.read t,.free x,.free y,.free 0] =>
      a != b && [r,s,y].all (· == a) && [w,t,x].all (· == b)
    | "capture", [.create 0 ..,.create a ..,.move x y,.write w _,.move u v,.read r,.free f,.free 0] =>
      [x,v,r,f].all (· == a) && y == w && y == u
    | "resource-calls", [.create 0 ..,.create a ..,.write w _,.read x,.read y,.free f,.free 0] =>
      [w,x,y,f].all (· == a)
    | "tasks", [.create 0 ..,.create a ..,.read r,.create b ..,.move x y,.read s,.create c ..,
        .move u v,.free f,.move m n,.free g,.write w _,.read z,.free h,.free 0] =>
      [r,s,w,z,h].all (· == a) && b == x && y == m && n == g && c == u && v == f
    | _,_ => false
  unless ok do throw (IO.userError s!"{name}: unexpected projection {repr ops}")
  if name == "move" then
    -- 减掉目标清理会被拒绝。减掉读仍可闭合，因此上面的读端口断言不可省略。
    let missingFree := ops.filter fun i => match i with | .free x => x == 0 | _ => true
    let missingRead := ops.eraseP fun i => i matches .read _
    let closed := fun xs => Projection.check (.seq (.block xs) (.exit .returned))
    if closed missingFree || !closed missingRead then throw (IO.userError "unexpected mutation result")

private def split? : Projection → Option (Projection × Projection)
  | .branch yes no => some (yes,no)
  | .seq a b => split? a <|> split? b
  | _ => none

-- 同一源码经默认入口和显式配置后，只有成功臂新增对池的写回。
private def route (src : SourceText) (original : Array Procedure) : IO Unit := do
  let .ok routed := ScopedRelease.checkSource src ⟨"sample","issue","settle"⟩ ["Audio"]
    | throw (IO.userError "route failed")
  let _ ← classify "release-route (opt-in)" routed {}
  for (ps,auto) in [(original,false),(routed,true)] do
    let some (yes,no) := split? (← proc ps "sample")
      | throw (IO.userError "unexpected release-route branch")
    let some ok := linear yes | throw (IO.userError "success arm")
    let some err := linear no | throw (IO.userError "error arm")
    let correct := match ok,err with
      | [.create h ..,.move a b,.write rt _,.free f],
        [.create _ ..,.free _,.free pool,.free 0] => auto && a == h && b == f && rt == pool
      | [.create h ..,.move a b,.free f], [.create _ ..,.free _,.free _,.free 0] =>
        !auto && a == h && b == f
      | _,_ => false
    unless correct do throw (IO.userError s!"release-route {auto}: {repr ok} {repr err}")

open RuntimeChecks

-- 槽表复用向量元素与分配原语。除 std.concurrency.task 平台入口外，不能调用其他宿主。
private def poolOps (ps : Array Procedure) : Bool :=
  ps.all fun p => p.code.allOps fun op =>
    match op with
    | .host spec _ => spec.caps == ["Thread"] &&
        ["spawn","spawn_owned","result","wait_task"].contains spec.symbol
    | .apply .. => ["spawn","spawn_owned"].contains p.name
    | .storage .valid | .storage .request | .storage .size | .storage .alignment |
      .storage (.packValue _) | .storage (.unpackValue _) | .elements .. |
      .available | .acquire .. | .worker .. | .launch .. | .convert .. |
      .mem .. | .port .. | .vacant .. | .fresh .. | .push .. | .get .. | .set .. |
      .binary .. | .pack .. | .field .. | .drop | .invoke .. | .ret | .seal .. |
      .openCell .. | .inactive .. | .gather .. => true
    | _ => false

private def runtimeSample (src : SourceText) (name : String) : IO Unit := do
  let limit := if name == "rc" then 6 else if name == "gc" then 12 else 4
  let out ← runSample src name limit
  if name == "mixed" then
    -- 额外对照：显式传参和 Iteration 28 的两项注入必须给出同一条轨迹。
    let some (_,header) := src.header | throw (IO.userError "missing runtime definitions")
    let body := (src.body.replace "tracer: mut GcRuntime -> counts: mut RcRuntime -> " "").replace
      "combine(tracer, counts, 35)" "combine(35)"
    let injected := "import std.lang.di;\n" ++ header ++
      "\ninject!(counts,RcRuntime); inject!(tracer,GcRuntime);\n" ++ body
    let .ok generated := checkSource injected | throw (IO.userError "runtime injection failed")
    unless primitiveOnly generated && (interpret generated true 1000000 (some limit)).toOption == some out do
      throw (IO.userError "injected runtime differs from explicit handoff")
    IO.println "mixed: explicit = injected"
  else
    let rc := name == "rc"
    let counts ← freedPerCall out.events (if rc then "rc_return" else "gc_collect")
    unless counts == (if rc then [0,0,1,1,1,1] else [0,2,0,4]) do
      throw (IO.userError s!"{name}: unexpected release counts {counts}")
    IO.println s!"{name}: payload releases {counts}"

-- 写回、循环体和测试三处应分别撤销旧标签。位置来自真实调用的返回列。
private inductive Damage where
  | afterLookup | writeback | test | body
  deriving BEq, Repr

private def innerTag : Op → List Nat
  | .invoke t _ _ (some (_::(x,ty)::_)) _ =>
    if t.text == "lookup" && !ty.resource then [x] else []
  | _ => []

private def overwrite (damage : Damage) (x : Nat) : Code → Code
  | .block ops => .block (ops.flatMap fun op => match damage,op with
    | .afterLookup,_ => if (innerTag op).contains x then [op,.push 0,.set x] else [op]
    | .writeback,.invoke t ((.update,_)::rest) target cols slots =>
      if t.text == "decrease" then [.invoke t ((.update,x)::rest) target cols slots] else [op]
    | _,_ => [op])
  | .branch a b => .branch (overwrite damage x a) (overwrite damage x b)
  | .seq a b => .seq (overwrite damage x a) (overwrite damage x b)
  | .loop test b =>
    match damage with
    | .test => .loop (.push 0 :: .set x :: test) b
    | .body => .loop test (.seq (.block [.push 0,.set x]) b)
    | _ => .loop test b
  | .exit e => .exit e

private def spoiled (ps : Array Procedure) (damage : Damage) :=
  ps.map fun p =>
    match p.name, Active.collect innerTag p.code with
    | "use",[x] => {p with code := overwrite damage x p.code}
    | _,_ => p

-- 投影闭合、出入栈平衡，也不能把占位当作活槽读写。
private def inactive (w : Bool) : Array Procedure :=
  let change : List Op := if w then [.push 9,.mem (.write 1 0) "a"] else [.mem (.read 1) "a",.drop]
  let ops : List Op := [.push 0,.mem (.create 0 0 0) "heap",.vacant 1 1] ++ change ++
       [.mem (.free 1) "a",.mem (.free 0) "heap",.push 42,.ret]
  #[⟨"main",0,[],[],none,.seq (.block ops) (.exit .returned),#[],[],{}⟩]

private def inactiveSamples : IO Unit := do
  for write in [false,true] do
    let ps := inactive write
    let _ ← IO.ofExcept (checkProcedures ps)
    let .error msg := ResourceCheck.certify ps | throw (IO.userError "inactive name passed")
    unless msg.startsWith "RESOURCE_INACTIVE: main" && msg.contains "[1]" do
      throw (IO.userError msg)
    let .error err := interpret ps | throw (IO.userError "inactive name read or written")
    unless err.startsWith "RESOURCE:" do throw (IO.userError err)

private def activeSamples : IO Unit := do
  inactiveSamples
  for file in ["active-nested","active-reversed","active-control"] do
    let src ← SourceText.load s!"Tests/fixtures/{file}.ac"
    let ps ← IO.ofExcept (checkSource src)
    let out ← IO.ofExcept (interpret ps true 1000000 none [])
    unless Active.check ps && out.value == 42 && out.events.count "Call pass" == 1 do
      throw (IO.userError s!"{file}: missing active payload")
    let changes : List Damage := match file with
      | "active-nested" => [.afterLookup]
      | "active-control" => [.writeback,.test,.body]
      | _ => []
    for damage in changes do
      let bad := spoiled ps damage
      unless (checkProcedures bad).toOption.isSome && !Active.check bad do
        throw (IO.userError s!"{file}/{repr damage}: overwritten tag trusted or earlier checks changed")
      let .error msg := ResourceCheck.certify bad | throw (IO.userError "forged tag passed")
      unless msg.startsWith "RESOURCE_RETURN:" do throw (IO.userError msg)
      let .error err := interpret bad true 1000000 none []
        | throw (IO.userError s!"{file}/{repr damage}: missing inactive owner error")
      unless err.contains "被调者遗留非活跃位置" do throw (IO.userError err)
  IO.println "Active: nested, reversed and loop cases returned 42, four changed tags and two inactive accesses rejected"

private def argumentSamples : IO Unit := do
  for (file,name) in [("active-argument","recover"),("active-exit","plain")] do
    let src ← SourceText.load s!"Tests/fixtures/{file}.ac"
    let ps ← IO.ofExcept (checkSource src)
    let out ← IO.ofExcept (interpret ps true 1000000 none [])
    unless Active.check ps && out.value == 42 && out.events.count s!"Call {name}" == 2 do
      throw (IO.userError s!"{file}: both return paths must be exercised")
    let table := Active.infer ps
    let some p := ps.find? (·.name == name) | throw (IO.userError s!"missing {name}")
    if name == "recover" then
      -- 两个实参数值夹住中间的枚举，第三列是资源，不弹出栈上的值。
      let row : Active.Case := {holes := [3], facts := [(1,17),(2,1),(4,0),(5,25)]}
      unless table.entries.contains ("recover",row) do
        throw (IO.userError "recover: incorrect tag or argument order")
      let unknown := {table with entries := [("recover",{row with facts := []})]}
      let forged := {table with entries := [("recover",{row with facts := [(2,0)]})]}
      if Active.validate unknown p || Active.validate forged p ||
          ps.all (Active.validate {table with entries := []}) then
        throw (IO.userError "recover: unproven, false or missing tag was trusted")
    else
      if Activation.checked p || ps.all (Active.validate {table with rows := []}) then
        throw (IO.userError "plain: return path must depend on verified rows")
  IO.println "Active: argument order and branch results checked, bad candidates rejected"

private def closureSample : IO Unit := do
  let src ← SourceText.load "Tests/fixtures/apply-frame.ac"
  let prog ← IO.ofExcept (checkProgram src)
  let ps := prog.code.items
  let some p := ps.find? (·.name == "run") | throw (IO.userError "missing run")
  unless Active.check ps && !(p.code.allOps fun | .apply .. => false | _ => true) do
    throw (IO.userError "expected checked dynamic application")
  let result ← IO.ofExcept (prog.run true 1000 (some 1))
  unless result.value == 42 && result.events == #["C heap","C a = 84","R a = 84","F a","F heap"] do
    throw (IO.userError s!"unexpected closure trace {result.events}")
  let failing := {src with body := src.body.replace "ratio, 2" "ratio, 0"}
  let broken ← IO.ofExcept (checkProgram failing)
  let .error err := broken.run true 1000 (some 1) | throw (IO.userError "missing closure failure")
  unless Active.check broken.code.items && err.contains "DIV_ZERO" do throw (IO.userError err)
  IO.println "Closure: only full application allocated, success cleaned up and failure kept DIV_ZERO"

def main : IO Unit := do
  closureSample
  activeSamples
  argumentSamples
  let floats := "Tests/fixtures/f64-cell.ac"
  let fp ← IO.ofExcept (checkSource (← IO.FS.readFile floats) (grants := ["Thread"]))
  let mut tally ← classify floats fp {}
  unless tally.seen.contains "floating" do throw (IO.userError "缺少浮点计算指令")
  let text := "Tests/fixtures/string83.ac"
  let strings ← IO.ofExcept (checkSource (← IO.FS.readFile text))
  tally ← classify text strings tally
  unless tally.seen.contains "text" do throw (IO.userError "缺少静态字符串指令")
  let mut accepted := 0
  let mut rejected := 0
  let mut probes := 0
  for dir in ["examples","examples/primitives","examples/invalid","examples/modules/src","examples/runtimes"] do
    for file in (← System.FilePath.readDir dir).qsort (·.fileName < ·.fileName) do
      unless file.fileName.endsWith ".ac" do continue
      let src ← SourceText.load file.path
      let .ok ps := checkSource src (limits := {steps := 1000000}) (grants := ["Audio","Thread","IO"]) |
        rejected := rejected + 1
        continue
      tally ← classify file.path.toString ps tally
      accepted := accepted + 1
      let name := (file.fileName.dropEnd 3).toString
      if dir == "examples" && name == "ecs" then
        -- 仅允许普通集合与函数调用样例已经使用的指令，包含未走到的分支。
        let vec ← IO.ofExcept (checkSource (← SourceText.load "examples/collection-methods.ac"))
        let allowed := vec.foldl (fun acc p => collect acc p.code) []
        let used := ps.foldl (fun acc p => collect acc p.code) []
        unless used.contains "elements" && used.all (allowed.contains ·) do
          throw (IO.userError s!"ecs: expected collection instructions, got {used}, allowed {allowed}")
        probes := probes + 1
      if dir == "examples" && name == "try-bind" then
        -- 同时比较显式匹配，防止模板吞掉失败、重复求值或改变清理顺序。
        let mut body := src.body
        for rhs in ["request","Vec.try_new(i32, 2048)","Vec.try_new(i32, 16)",
            "machine()","vec.try_push(vm.regs, 42)"] do
          body := body.replace (rhs ++ ".try!()")
            ("match " ++ rhs ++ " { Ok(v) => v, Err(e) => { return Err(e); } }")
        if body == src.body || body.contains "try!" then throw (IO.userError "try-bind: 更新显式匹配对照")
        let explicit ← IO.ofExcept (checkProgram {src with body})
        let original ← IO.ofExcept (checkProgram src)
        unless (← IO.ofExcept original.emitC) == (← IO.ofExcept explicit.emitC) do
          throw (IO.userError "try-bind: 模板和显式匹配生成的 C 不同")
        -- 第一次失败后不再求值。此前取得的每个缓冲区都要在相应出口释放。
        for limit in [:5] do
          let out ← IO.ofExcept (interpret ps true (heapLimit := some limit))
          unless (← IO.ofExcept (explicit.run true (heapLimit := some limit))) == out do
            throw (IO.userError s!"try-bind: limit={limit} 显式匹配与模板的轨迹不同")
          let calls := out.events.countP (·.startsWith "Call Vec.try_new[")
          let frees := out.events.countP (fun e => e.startsWith "F " && e != "F heap")
          unless out.value == (if limit < 4 then -1 else 42) &&
              calls == min (limit + 1) 4 && frees == limit do
            throw (IO.userError s!"try-bind: limit={limit}, calls={calls}, frees={frees}, value={out.value}")
        probes := probes + 1
      if dir == "examples/runtimes" then
        runtimeSample src name
        probes := probes + 1
      if dir == "examples" && name == "multi-root" then
        let out ← runSample src name 13
        unless (← freedPerCall out.events "gc_collect_many") == [1,0,0,4] do
          throw (IO.userError "multi-root: invalid collection or leaked marks")
        probes := probes + 1
      if dir == "examples" && name == "counted-scope" then
        let out ← runSample src name 4
        unless (← freedPerCall out.events "rc_settle") == [0,0,1,1] do
          throw (IO.userError "counted-scope: invalid automatic release")
        probes := probes + 1
      if dir == "examples" && name == "counted-weak" then
        let out ← runSample src name 4
        unless (← freedPerCall out.events "rc_return") == [0,0,1,1,1] do
          throw (IO.userError "counted-weak: invalid counts")
        probes := probes + 1
      if dir == "examples" && name == "godhood" then
        let out ← runSample src name 10
        unless (← freedPerCall out.events "gc_collect") == [4] do
          throw (IO.userError "godhood: expected four unreachable payloads")
        probes := probes + 1
      if dir == "examples" && name == "parallel-pool" then
        unless poolOps ps do throw (IO.userError "parallel-pool: unexpected backend support")
        let out ← IO.ofExcept (interpret ps true 1000000 none ["Thread"])
        unless out.value == 42 && out.events.count "FFI spawn" == 2 &&
            out.events.count "FFI result" == 2 && out.events.count "Call slotmap.remove" == 2 do
          throw (IO.userError "parallel-pool: missing worker or removal")
        probes := probes + 1
      if dir == "examples" && ["rc","rc-return"].contains name && !primitiveOnly ps then
        throw (IO.userError s!"{name}: std.runtime.rc needs non-primitive operations")
      if dir == "examples" && name == "parallel-pool" && primitiveOnly ps then
        throw (IO.userError "parallel-pool: host/worker calls passed the primitive-only check")
      if dir == "examples" && name == "release-route" then
        route src ps
        probes := probes + 1
      if dir == "examples" && ["move","clone","capture","resource-calls","tasks"].contains name then
        sample name ps
        probes := probes + 1
  IO.println s!"instructions={tally.seen.length}: {tally.seen.mergeSort}"
  IO.println s!"port audit: procedures={tally.total} with-call-names={tally.callsWithNames} empty-entries={tally.emptyEntries}"
  IO.println s!"payload audit: procedures={tally.withPayload} unresolved={tally.unresolved}"
  unless tally.withPayload ≥ 160 && tally.unresolved == 0 do
    throw (IO.userError "整槽读写的有效列覆盖减少")
  IO.println s!"access audit: with-shared={tally.sharedFormals} with-resource-result={tally.resourceResults} need-arguments={tally.dependentResults}"
  unless tally.sharedFormals > 0 && tally.resourceResults > 0 do
    throw (IO.userError "missing shared or resource result samples")
  unless tally.callsWithNames > 0 && tally.emptyEntries > accepted do
    throw (IO.userError "缺少带资源交接的调用或空帧函数入口")
  IO.println s!"checked={accepted} rejected={rejected} procedures={tally.total} direct={tally.direct} returns={tally.returns} loops={tally.loops} replay={tally.replay} probes={probes}"
  unless accepted == 90 && rejected == 41 && probes == 16 && tally.seen.length == 30 do
    throw (IO.userError "样例覆盖变化，请与 CheckC11 的清单核对")
