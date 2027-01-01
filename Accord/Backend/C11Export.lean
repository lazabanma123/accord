import Accord.Frontend.Stage
import Accord.Backend.C11

/-! 从已检查的公开函数导出 C11 声明与包装。C 调用者借出存储直到调用返回，
    普通值在参数检查完成后读入快照，正常出口写回。ByteView 原地访问。 -/
namespace Accord.C11Export

open C11Host

private def validateName (n : String) : Check Unit := do
  if !declarable n || n.startsWith "_" || n.startsWith "ac_" || n.startsWith "AC_" ||
      n.startsWith "accord_record_" || ["main", "malloc", "free", "realloc", "calloc",
      "exit", "printf", "fprintf", "memcpy", "memset", "size_t", "stdin", "stdout", "stderr"].contains n then
    throw s!"不支持的 C 导出名 {n}"

private def checkValue (sig : Signature) (ty : Ty) : Check Unit := do
  match ty with
  | .integer .. => pure ()
  | .named n =>
    unless sig.records.any (fun d => d.name.text == n && d.copyable) &&
        sig.layouts.any (·.record == n) do throw s!"{n} 需要 repr(C) 和 Copy"
  | _ => throw s!"不能导出类型 {ty}，目前只支持整数和 repr(C) Copy 结构体"

private structure Wrapper where
  layouts : List CLayoutDecl
  declarations : List String
  helpers : List String
  prototype : String
  definition : String
  disjoint : Bool

-- 比较地址差，避免地址加长度回绕。仅用于采用平坦地址空间的目标。
private def overlapCheck := r#"static int ac_overlap(const void *x, size_t nx, const void *y, size_t ny) {
    uintptr_t a = (uintptr_t)x, b = (uintptr_t)y;
    return a <= b ? b - a < nx : a - b < ny;
}"#

private def wrap (m : Module) (f : Func) (p : Procedure) (idx : Nat) (track freestanding : Bool) :
    Check Wrapper := do
  let n := f.name.text
  validateName n
  if f.ffi.isSome || f.instantiatedAt.isSome then throw "只能导出具体的 Accord 函数"
  if f.clauses.any (!·.post) then throw "请先用普通函数检查调用前置条件"
  let sig := signature m f
  if freestanding && (sig.result :: sig.args).any (· matches .named ..) then
    throw "FREESTANDING: 导出端口只支持整数、空返回值和 ByteView 借用"
  if sig.result != .unit then checkValue sig sig.result
  for arg in sig.args do
    if arg != ByteView.ty then checkValue sig arg
  unless p.arity == sig.args.length && p.modes.length == p.arity && p.output.isNone &&
      p.code.allOps (fun op => !(op matches .gather ..)) do throw "降级后的函数端口与 C 签名不符"
  let declarations := (← typeDecls sig).map Prod.snd
  let mut writes := [sig.result]
  let mut params := #[]
  let mut pointers : List (String × Bool) := []
  let mut guards := #[]
  let mut before := #[]
  let mut args := #[]
  let mut after := #[]
  let mut disjoint := false
  let mut loans := false
  for (arg,ty) in f.params, mode in p.modes, i in [:p.arity] do
    let intent := (f.intents.lookup arg.text).getD .byValue
    let write := intent == .writeback
    let ptr := intent != .byValue
    let bytes := ty == ByteView.ty
    let expected := if bytes then (if write then Passing.owned else .shared)
                    else if write then .update else .value
    unless mode == expected do
      throw s!"参数 {arg.text} 的移交方式与声明不符"
    let name := s!"arg{i}"
    let localName := s!"value{i}"
    if track && ptr then
      if !loans then
        guards := guards.push (if freestanding then "ac_loan *ac_live_loans = NULL;"
          else "ac_loan *saved = ac_live_loans;")
        loans := true
      let range := if bytes then s!"{name}.ptr, {name}.len" else s!"{name}, sizeof *{name}"
      guards := guards.push s!"ac_loan loan{i};"
      guards := guards.push s!"ac_enter_loan(&ac_live_loans, &loan{i}, {range}, {if write then 1 else 0});"
    if bytes then
      unless track && ptr do throw "BYTE_VIEW: 只支持 ref 或 mut 形参"
      params := params.push s!"{ByteView.slice write} {name}"
      let writable := if write then name ++ ".ptr" else "NULL"
      before := before.push (s!"ac_byte_window view{i} = " ++ "{" ++ s!"{name}.ptr, {writable}, {name}.len" ++ "};")
      before := before.push (s!"ac_cell cell{i} = " ++ "{.handle = " ++ s!"&view{i}" ++ "};")
      before := before.push s!"ac_cell *{localName} = &cell{i};"
      args := args.push (if write then "&" ++ localName else localName)
      continue
    let t ← sig.ctype ty
    let c := if write then s!"{t} *" else if ptr then s!"const {t} *" else t ++ " "
    params := params.push (c ++ name)
    if ptr then
      guards := guards.push s!"if (!{name}) ac_fail(\"NULL_ARGUMENT\");"
      guards := guards.push s!"if ((uintptr_t){name} % _Alignof({t})) ac_fail(\"ALIGNMENT\");"
      for (other,mutating) in pointers do
        if write || mutating then
          disjoint := true
          guards := guards.push s!"if (ac_overlap({name}, sizeof *{name}, {other}, sizeof *{other})) ac_fail(\"ALIAS\");"
      if !track then pointers := (name,write) :: pointers
    let input := if ptr then "*" ++ name else name
    before := before.push s!"ac_value {localName} = {← fromC sig ty input};"
    args := args.push (if write then "&" ++ localName else localName)
    if write then
      writes := ty :: writes
      after := after.push s!"*{name} = {← toC sig ty localName};"
      if !freestanding then after := after.push s!"ac_drop({localName});"
  let result ← sig.ctype sig.result
  let fields := if params.isEmpty then "void" else String.intercalate ", " params.toList
  let proto := s!"{result} {n}({fields})"
  let call := s!"ac_value answer = ac_fn{idx}({String.intercalate ", " args.toList});"
  if sig.result != .unit then
    after := after.push s!"{result} output = {← toC sig sig.result "answer"};"
  if freestanding then
    if sig.result == .unit then after := after.push "(void)answer;"
  else
    after := after.push "ac_drop(answer);"
    if loans then after := after.push "ac_live_loans = saved;"
  let body := guards ++ before ++ #[call] ++ after
  let mut defn := proto ++ " {\n"
  if !freestanding then
    defn := defn ++ "#ifdef ACCORD_AUDIT\n    size_t a = ac_allocations, r = ac_releases, v = ac_records;\n#endif\n"
  for line in body do defn := defn ++ "    " ++ line ++ "\n"
  if !freestanding then
    defn := defn ++ "#ifdef ACCORD_AUDIT\n    if (ac_allocations - a != ac_releases - r || ac_records != v) ac_fail(\"LEAK\");\n#endif\n"
  if sig.result != .unit then defn := defn ++ "    return output;\n"
  let helpers := (← writers sig writes).map Prod.snd
  return ⟨sig.layouts,declarations,helpers,proto ++ ";",defn ++ "}",disjoint⟩

-- 头文件与实现使用同一条检查路径，拒绝无法实际生成的声明。
private def generate (m : Module) (ps : Array Procedure) (grants : List String)
    (header allowHost freestanding : Bool) : Check String := do
  if freestanding && allowHost then throw "FREESTANDING: 不支持 --export-host"
  let mut roots := #[]
  let entries := m.funcs.filter fun f => f.exported && f.library.isNone
  let views := entries.any (·.params.any (·.2 == ByteView.ty))
  let taskLibrary := m.libraries.contains "concurrency.task"
  let mut hosts : Array C11Host.Binding := #[]
  let mut byteOps := []
  for f in entries do
    let n := f.name.text
    if f.projection.isSome then
      throw (f.name.error s!"EXPORT: {n} 的词法借用出口不能跨越 C ABI")
    let some i := ps.findIdx? (·.name == n) | throw s!"EXPORT: 找不到过程 {n}"
    let deps := Boundary.summarize ps n m
    let missing := deps.capabilities.filter (!grants.contains ·)
    unless missing.isEmpty do
      throw (f.name.error s!"CAPABILITY: {n} 未授权 {String.intercalate ", " missing}")
    -- 只有内置平台声明和编译器生成的专用过程可以走任务 ABI。
    -- 每个入口先核对全部能力，再合并相同的外部声明和布局。
    for symbol in deps.trusted do
      let err := fun reason => f.name.error s!"EXPORT: {n} 调用 {symbol}，{reason}"
      let some g := m.funcs.find? (·.name.text == symbol) | throw (err "缺少声明")
      if freestanding then
        let action := ByteView.action? g
        if action.isNone || action matches some (.visit _) then
          throw (f.name.error s!"FREESTANDING: {n} 不支持宿主调用或任务 {symbol}")
      if taskLibrary && (g.library == some "concurrency.task" || (TypedTask.start? symbol).isSome ||
          (TypedTask.result? symbol).isSome) then continue
      let name := "accord_host_" ++ symbol
      if entries.any (·.name.text == name) then throw (err s!"与导出名 {name} 冲突")
      if let some op := ByteView.action? g then
        unless views && declarable symbol do throw (err "不可导出的字节调用")
        byteOps := (symbol,op) :: byteOps
        continue
      unless allowHost do throw (err "需要 --export-host 并链接可信的 C 适配器")
      let some spec := g.ffi | throw (err "缺少外部契约")
      if g.library.isSome || spec.caps.contains "ByteVisit" then
        throw (err "普通 C 适配器不能接管平台或字节访问契约")
      unless hosts.any (·.name == name) do
        hosts := hosts.push (← (binding m spec).mapError err)
    roots := roots.push i
  if roots.isEmpty then throw "EXPORT: 没有可导出的 pub 函数"
  -- 普通宿主也可能在本次调用返回前重新进入另一个带指针的导出入口。
  let track := views || (!hosts.isEmpty && entries.any (·.intents.any (·.2 != .byValue)))
  let mut wrappers := #[]
  for f in entries, i in roots do
    match wrap m f ps[i]! i track freestanding with
    | .error e => throw (f.name.error s!"EXPORT: {f.name.text} {e}")
    | .ok w => wrappers := wrappers.push w
  let ws := wrappers.toList
  checkRecordNames (ws.flatMap Wrapper.layouts ++ hosts.toList.flatMap (·.sig.layouts))
  byteOps := byteOps.reverse.eraseDups
  let callbacks := byteOps.filterMap fun (name,op) => ByteView.prototype? name op
  let slices := if views then ByteView.types :: callbacks else []
  let types := (ws.flatMap Wrapper.declarations ++ hosts.toList.flatMap Binding.types).eraseDups
  let defs := types ++ hosts.toList.map Binding.prototype ++ ws.map Wrapper.prototype
  let api := "#include <stddef.h>\n#include <stdint.h>\n\n" ++ String.intercalate "\n" (slices ++ defs) ++ "\n"
  let helpers := (ws.flatMap Wrapper.helpers).eraseDups
  let checks := if track then [overlapCheck, ByteView.tracking freestanding]
                else if ws.any Wrapper.disjoint then [overlapCheck] else []
  let preamble := if views then slices ++ [ByteView.window] else []
  -- 宿主和包装可能共用同一结构或数组写回函数。交给生成器按声明去重。
  let preamble := if hosts.isEmpty then preamble else preamble ++ types ++ helpers
  let publicDecls := if !hosts.isEmpty then String.intercalate "\n" (ws.map Wrapper.prototype)
                    else if views then String.intercalate "\n" defs ++ "\n" else api
  let body := String.intercalate "\n\n" ((if hosts.isEmpty then helpers else []) ++
    checks ++ ws.map Wrapper.definition)
  let host := if hosts.isEmpty then none else some m
  let code ← C11.emitLibrary ps roots (publicDecls ++ "\n" ++ body ++ "\n") byteOps preamble host (taskLibrary && !freestanding) freestanding
  if !header then return code
  let guardName := s!"ACCORD_HEADER_{hash api}"
  return s!"#ifndef {guardName}\n#define {guardName}\n{api}#endif\n"

def emit (src : SourceText) (header : Bool) (target : IntTarget := {}) (limits : Stage.Limits := {})
    (grants : List String := []) (allowHost : Bool := false) (freestanding := false) : Check String := do
  let m ← Stage.prepare src target limits
  let (code,_) ← compileChecked m false
  generate m code.items grants header allowHost freestanding

def emitCached (src : SourceText) (header : Bool) (limits : Stage.Limits) (grants : List String)
    (allowHost freestanding : Bool) (parts : Stage.Cache) (previous : LowerCache) :
    Check (String × Stage.Cache × LowerCache × Nat × Nat × Nat) := do
  let (m,parts,files) ← Stage.prepareCached src limits parts
  let (code,_,next,reused,lowered) ← compileCached m false previous
  let out ← generate m code.items grants header allowHost freestanding
  return (out,parts,next,files,reused,lowered)

end Accord.C11Export
