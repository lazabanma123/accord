import Accord.Interpreter
import Accord.Backend.C11Export
import Accord.Backend.Native
import Accord.Source
import Lean.Data.Json

/-! 一次会话固定一个入口和一组选项。只保留最后一次成功的快照，不把检查结论写到磁盘。 -/
namespace Accord.Incremental
open System
open Lean (Json toJson)

inductive Mode where
  | inspect
  | check
  | emitC
  | library (header : Bool)
  | build (dest : FilePath)

structure Config where
  mode : Mode
  file : FilePath
  root : Option FilePath
  limits : Stage.Limits
  grants : List String
  host : Option FilePath
  stackReserve : Option UInt64
  exportHost : Bool
  freestanding : Bool

def diagnostic (src : SourceText) (msg : String) : String :=
  let located := fun (u : Accord.SourceUnit) =>
    msg.startsWith (u.file ++ ":") || u.header.any (fun h => msg.startsWith (h.1 ++ ":"))
  if located src.toSourceUnit || src.modules.any (fun p => located p.2) then msg
  else s!"{src.file}:{msg}"

def attachHost (code : String) : Option String → String
  | none => code
  | some src => code ++ "\n#line 1 \"accord-host.c\"\n" ++ src ++ "\n"

private structure Product where
  parts : Stage.Cache
  lower : LowerCache
  code : String
  warnings : Array String
  functions : Nat
  inspection : Option Json

private structure Snapshot extends Product where
  source : SourceText
  deps : SourceText.ImportsCache
  adapter : Option String
  binary : Option ByteArray

-- 入口摘要和授权检查使用同一条规则。各过程只列直接依赖，按需展开时无需重新编译。
private def inspectionJson (m : Module) (checked : CheckedProcedures) : Json := Id.run do
  let summary := Boundary.summarize checked.items
  let mut sites : Std.HashMap String Token := {}
  for f in m.funcs do sites := sites.insert f.name.text f.name
  let mut functions := #[]
  for p in checked.items do
    let (calls,hosts,alloc) := Boundary.direct p
    let caps := (hosts.flatMap External.caps).eraseDups.mergeSort
    let mut fields := [
      ("name",toJson p.name), ("calls",toJson calls),
      ("directCapabilities",toJson caps), ("directAlloc",toJson alloc)]
    if let some t := sites[p.name]? then
      fields := [("file",toJson t.file), ("line",toJson t.line), ("column",toJson t.col)] ++ fields
    -- 清理可能在当前过程中直接调用宿主，保留每项能力对应的一个来源。
    if !caps.isEmpty then
      let sources := caps.filterMap fun cap =>
        (hosts.find? (·.caps.contains cap)).map fun h => (cap,toJson h.symbol)
      fields := ("sources",Json.mkObj sources) :: fields
    functions := functions.push (Json.mkObj fields)
  return Json.mkObj [
    ("capabilities",toJson summary.capabilities), ("alloc",toJson summary.alloc),
    ("trusted",toJson summary.trusted), ("functions",.arr functions)]

-- 即使所有过程都命中，也重新检查组合后的模块。只有源文件闭包完全相同才能跳过这一步。
private def prepare (cfg : Config) (src : SourceText) (old : Option Snapshot)
    (reported : IO.Ref (Array String)) : IO (Product × Nat × Nat) := do
  let parts := (old.map (·.parts)).getD Stage.Cache.empty
  let lower := (old.map (·.lower)).getD LowerCache.empty
  if let .library header := cfg.mode then
    let (code,parts,lower,files,reused,fresh) ← IO.ofExcept ((C11Export.emitCached src
      header cfg.limits cfg.grants cfg.exportHost cfg.freestanding parts lower).mapError (diagnostic src))
    return (⟨parts,lower,code,#[],reused+fresh,none⟩,files,reused)
  if cfg.mode matches .inspect then
    let (m,checked,parts,lower,files,reused,fresh) ←
      IO.ofExcept ((analyzeProgramCached src cfg.limits parts lower).mapError (diagnostic src))
    let warnings := checked.items.flatMap (·.warnings)
    reported.set warnings
    return (⟨parts,lower,"",warnings,reused+fresh,some (inspectionJson m checked)⟩,files,reused)
  let (program,parts,lower,files,reused,fresh) ←
    IO.ofExcept ((checkProgramCached src cfg.limits cfg.grants parts lower).mapError (diagnostic src))
  let warnings := program.code.items.flatMap (·.warnings)
  reported.set warnings
  let code ← if cfg.mode matches .check then pure "OK" else
    IO.ofExcept ((program.emitC cfg.host.isSome).mapError (fun msg => s!"{cfg.file}:{msg}"))
  return (⟨parts,lower,code,warnings,reused+fresh,none⟩,files,reused)

private def build (cfg : Config) (old : Option Snapshot) (dest : Option FilePath)
    (reported : IO.Ref (Array String)) : IO (Snapshot × Json) := do
  let (src,deps) ← SourceText.loadCached cfg.file cfg.root
    ((old.map (·.deps)).getD SourceText.ImportsCache.empty)
  let files := src.modules.size + 1
  let same := old.filter (·.source == src)
  let (out,used,kept) ← match same with
    | some prev => do
      reported.set prev.warnings
      pure (prev.toProduct,files,prev.functions)
    | none => prepare cfg src old reported
  -- 宿主可包含外部头文件，即使适配器文字相同也必须重编译 C。
  let adapter ← cfg.host.mapM IO.FS.readFile
  let code := attachHost out.code adapter
  let hit := same.any (·.adapter == adapter)
  let cached := old.bind fun s => if s.code == out.code then s.binary else none
  let binary ← match dest with
    | none => pure none
    | some path => Native.buildCached code path cfg.stackReserve cfg.host.isNone cached
  let result := Json.mkObj [
    ("ok",toJson true),("hit",toJson hit),("nativeHit",toJson cached.isSome),
    ("output",toJson (dest.map (·.toString))),("warnings",toJson out.warnings),
    ("code",toJson (if dest.isSome then "" else code)),
    ("parsedFiles",toJson (files-used)),("reusedFiles",toJson used),
    ("loweredFunctions",toJson (out.functions-kept)),("reusedFunctions",toJson kept)]
  let result := match out.inspection with
    | some info => result.setObjVal! "inspection" info
    | none => result
  return (⟨out,src,deps,adapter,binary⟩,result)

private def destination (mode : Mode) (cmd : String) : IO (Option FilePath) := do
  if let .build path := mode then
    if cmd == "build" then return some path
    if cmd.startsWith "build " && cmd.length > 6 then return some ⟨(cmd.drop 6).toString⟩
  if cmd == "build" then return none
  throw (IO.userError "INCREMENTAL: 需要 build、reset 或 quit")

private def failure (e : IO.Error) (reported : IO.Ref (Array String)) : IO Json := do
  return Json.mkObj [("ok",toJson false),("error",toJson e.toString),
    ("warnings",toJson (← reported.get))]

def inspectFile (file : FilePath) (root : Option FilePath) (limits : Stage.Limits) : IO UInt32 := do
  let cfg : Config := ⟨.inspect,file,root,limits,[],none,none,false,false⟩
  let reported ← IO.mkRef #[]
  try
    let (_,json) ← build cfg none none reported
    IO.println json.compress
    return 0
  catch e =>
    IO.println (← failure e reported).compress
    return 1

def run (cfg : Config) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut last := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let cmd := ((line.dropSuffix "\n").dropSuffix "\r").toString
    if cmd == "quit" then break
    let mut response := Json.mkObj [("ok",toJson true)]
    if cmd == "reset" then
      last := none
    else
      -- 与单次 CLI 相同，后端或发布失败时保留本次检查已经产生的警告。
      let reported ← IO.mkRef #[]
      try
        let (next,json) ← build cfg last (← destination cfg.mode cmd) reported
        last := some next
        response := json
      catch e =>
        response ← failure e reported
    stdout.putStrLn response.compress
    stdout.flush

end Accord.Incremental
