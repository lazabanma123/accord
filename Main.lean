import Accord.Interpreter
import Accord.Api
import Accord.Backend.C11
import Accord.Backend.Native
import Accord.Backend.C11Export
import Accord.Incremental

private def compareApi (old current : Accord.Api.Snapshot) : Except String String := do
  let changes := Accord.Api.changes old current
  unless changes.isEmpty do throw ("API_BREAK\n" ++ String.intercalate "\n" changes)
  return "OK"

private def report (result : Except String String) : IO UInt32 := do
  match result with
  | .error msg => IO.eprintln msg; return 1
  | .ok msg => IO.println msg; return 0

private def usage : IO UInt32 := do
  IO.eprintln "用法  lake env lean --run Main.lean [--source-root DIR] [--l2-steps N] [--l2-heap N] [--l2-instances N] [--allow CAP] [--host FILE.c] [--check|--emit-c|--native|--build OUTPUT|--trace|--heap-limit N|--api|--trust|--layout] FILE.ac"
  IO.eprintln "      --host 仅用于 C11 生成与原生执行。只传入你信任的 C 适配器。"
  IO.eprintln "      --stack-reserve BYTES  放在 --native 或 --build 前，指定 Windows x64 Clang 栈预留字节数。"
  IO.eprintln "      --native FILE.ac -- ARG...  向导入 std.platform.process 或 std.platform.io 的原生程序传参。"
  IO.eprintln "      --emit-header FILE.ac  |  --emit-lib FILE.ac  从 pub 函数生成 C 头文件或库源码。"
  IO.eprintln "      --freestanding  导出只依赖编译器内置头的整数与 ByteView 子集。"
  IO.eprintln "      --export-host  导出带可信 C 适配器的接口，仍须 --allow 授权。"
  IO.eprintln "      --incremental  固定入口与选项，从标准输入接收 build、reset、quit，逐行返回 JSON。"
  IO.eprintln "                     支持 --inspect、--check、--emit-c、--emit-lib、--emit-header、--build OUTPUT。"
  IO.eprintln "      --inspect FILE.ac  输出静态检查与能力需求 JSON，不授权、不生成程序。"
  IO.eprintln "      --check-api OLD.json FILE.ac  |  --api-diff OLD.json NEW.json"
  return 2

private def runFile (argv : List String) : IO UInt32 := do
  let mut limits : Accord.Stage.Limits := {}
  let mut root : Option System.FilePath := none
  let mut args := argv
  let mut grants := []
  let mut host : Option System.FilePath := none
  let mut stackReserve : Option UInt64 := none
  let mut incremental := false
  let mut freestanding := false
  let mut exportHost := false
  while args.head?.any (fun k => k.startsWith "--l2-" ||
      ["--incremental","--freestanding","--export-host","--allow","--source-root","--host","--stack-reserve"].contains k) do
    if let "--incremental" :: rest := args then
      if incremental then return ← usage
      incremental := true
      args := rest
      continue
    if let "--freestanding" :: rest := args then
      if freestanding || exportHost then return ← usage
      freestanding := true
      args := rest
      continue
    if let "--export-host" :: rest := args then
      if exportHost || freestanding then return ← usage
      exportHost := true
      args := rest
      continue
    if let "--stack-reserve" :: values := args then
      if stackReserve.isSome then throw (IO.userError "--stack-reserve 不能重复指定")
      let val :: rest := values | throw (IO.userError "--stack-reserve 缺少字节数")
      let some n := val.toNat? | throw (IO.userError "--stack-reserve 需要十进制正整数")
      unless 0 < n && n < UInt64.size do
        throw (IO.userError "--stack-reserve 字节数应在 1 到 18446744073709551615 之间")
      stackReserve := some n.toUInt64
      args := rest
      continue
    let key :: val :: rest := args | return ← usage
    if key == "--host" then
      if host.isSome then return ← usage
      host := some ⟨val⟩
      args := rest
      continue
    if key == "--source-root" then
      if root.isSome then return ← usage
      root := some ⟨val⟩
      args := rest
      continue
    if key == "--allow" then
      grants := val :: grants
      args := rest
      continue
    let some n := val.toNat? | return ← usage
    match key with
    | "--l2-steps" => limits := {limits with steps := n}
    | "--l2-heap" => limits := {limits with heap := n}
    | "--l2-instances" => limits := {limits with instances := n}
    | _ => return ← usage
    args := rest
  let mut forwarded := #[]
  if let "--native" :: file :: "--" :: rest := args then
    forwarded := rest.toArray
    args := ["--native",file]
  let emitC := args.head?.any (["--emit-c","--native","--build"].contains ·)
  if stackReserve.isSome then
    unless args.head?.any (["--native","--build"].contains ·) do
      throw (IO.userError "--stack-reserve 仅用于 --native 或 --build")
    unless System.Platform.isWindows do
      throw (IO.userError "--stack-reserve 仅支持 Windows x64 Clang")
  if host.isSome && !emitC then return ← usage
  if (exportHost || freestanding) && !args.head?.any (["--emit-header","--emit-lib"].contains ·) then
    return ← usage
  if let ["--inspect",file] := args then
    if !grants.isEmpty then return ← usage
    if !incremental then return ← Accord.Incremental.inspectFile ⟨file⟩ root limits
  if incremental then
    let (mode,file) ← match args with
      | ["--check",file] => pure (Accord.Incremental.Mode.check,file)
      | ["--inspect",file] => pure (.inspect,file)
      | ["--emit-c",file] => pure (.emitC,file)
      | ["--emit-lib",file] => pure (.library false,file)
      | ["--emit-header",file] => pure (.library true,file)
      | ["--build",dest,file] => pure (.build ⟨dest⟩,file)
      | _ => return ← usage
    Accord.Incremental.run {
      mode, file := ⟨file⟩, root, limits, grants, host, stackReserve, exportHost, freestanding }
    return 0
  -- 两份摘要都是 JSON，不经过源码查找或宏展开。
  if let ["--api-diff",old,file] := args then
    let before ← IO.FS.readFile old
    let after ← IO.FS.readFile file
    return ← report (do compareApi (← Accord.Api.decode before) (← Accord.Api.decode after))
  let load := fun (file : String) => Accord.SourceText.load ⟨file⟩ root
  if let [flag,file] := args then
    if flag == "--emit-header" || flag == "--emit-lib" then
      let src ← load file
      match Accord.C11Export.emit src (flag == "--emit-header") (limits := limits) (grants := grants)
          (allowHost := exportHost) (freestanding := freestanding) with
      | .error msg => IO.eprintln (Accord.Incremental.diagnostic src msg); return 1
      | .ok code => IO.print code; return 0
  if let ["--trust",file] := args then
    return ← report ((Accord.Api.entry (← load file) limits).map (·.pretty))
  if let ["--layout",file] := args then
    return ← report (Accord.Api.layouts (← load file) limits)
  if let ["--api",file] := args then
    let src ← load file
    return ← report ((Accord.Api.snapshot src (limits := limits)).map fun s => (Lean.toJson s).pretty)
  if let ["--check-api",old,file] := args then
    let before ← IO.FS.readFile old
    let src ← load file
    return ← report (do
      let base ← Accord.Api.decode before
      compareApi base (← Accord.Api.snapshot src (limits := limits)))
  let (file, checkOnly, traceEvents, limit) ← match args with
    | ["--emit-c", path] | ["--native", path] | ["--build", _, path] => pure (path,false,false,none)
    | ["--check", path] => pure (path,true,false,none)
    | ["--trace", path] => pure (path,false,true,none)
    | ["--heap-limit", n, path] => do
      let some k := n.toNat? | return ← usage
      pure (path,false,false,some k)
    | [path] => if path.startsWith "--" then return ← usage else pure (path,false,false,none)
    | _ => return ← usage
  let src ← load file
  match Accord.checkProgram src (limits := limits) (grants := grants) with
  | .error msg =>
    IO.eprintln (Accord.Incremental.diagnostic src msg)
    return 1
  | .ok program =>
    for p in program.code.items do
      for warning in p.warnings do IO.eprintln warning
    if emitC then
      match program.emitC host.isSome with
      | .error msg => IO.eprintln s!"{file}:{msg}"; return 1
      | .ok code =>
        -- 只有完成入口授权和后端检查后才读取显式指定的宿主实现。
        let code := Accord.Incremental.attachHost code (← host.mapM IO.FS.readFile)
        match args with
        | ["--native", _] =>
          if !forwarded.isEmpty && !program.sourceModule.libraries.contains "platform.process" then
            IO.eprintln "参数转发需要 import std.platform.process; 或 import std.platform.io;"
            return 2
          return ← Accord.Native.run code forwarded stackReserve
        | ["--build", dest, _] => Accord.Native.build code ⟨dest⟩ stackReserve; return 0
        | _ => IO.print code; return 0
    if checkOnly then
      IO.println "OK"
      return 0
    match program.run traceEvents (heapLimit := limit) with
    | .error msg => IO.eprintln s!"{file}:{msg}"; return 1
    | .ok out =>
      for event in out.events do IO.eprintln event
      IO.println out.value
      return 0

def main (args : List String) : IO UInt32 := do
  try runFile args catch err =>
    IO.eprintln err
    if err.toString.startsWith "IMPORT:" then return 1
    return 2
