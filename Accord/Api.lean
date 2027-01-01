import Accord.Frontend.Stage
import Lean.Data.Json

/-! 公开契约比较。已特化的导出按实例记录具体要求，借用来源仍只供外部摘要比较。 -/
namespace Accord.Api
open Lean (ToJson FromJson)

structure Contract where
  name : String
  groups : List (List String)
  result : String
  records : List String
  capabilities : List String
  requirements : List String
  sources : List String
  trusted : List String := []
  contracts : List String := []
  deriving Inhabited, ToJson, FromJson, BEq

structure Snapshot where
  version : Nat
  exports : List Contract
  deriving ToJson, FromJson, BEq

def decode (s : String) : Check Snapshot := do
  let json ← Lean.Json.parse s
  let version : Nat ← Lean.fromJson? (← json.getObjVal? "version")
  if version != 1 && version != 2 then throw "API: 不支持的摘要版本"
  let mut json := json
  if version == 1 then
    let exports ← (← json.getObjVal? "exports").getArr?
    let updated ← exports.mapM fun c => do
      let obj ← c.getObj?
      if obj.contains "trusted" || obj.contains "contracts" then throw "API: v1 不支持外部契约"
      return Lean.Json.obj ((obj.insert "trusted" (.arr #[])).insert "contracts" (.arr #[]))
    json := json.setObjVal! "exports" (.arr updated)
  let snap : Snapshot ← Lean.fromJson? json
  let names := snap.exports.map (·.name)
  if names.eraseDups.length != names.length then throw "API: 重复导出"
  return snap

def changes (old current : Snapshot) : List String := Id.run do
  let mut messages := #[]
  for prev in old.exports do
    let some now := current.exports.find? (·.name == prev.name) | do
      messages := messages.push s!"{prev.name} removed"
      continue
    if prev.groups != now.groups || prev.result != now.result then
      messages := messages.push s!"{prev.name} signature changed"
    if prev.records.mergeSort != now.records.mergeSort then
      messages := messages.push s!"{prev.name} record layout or Copy changed"
    for (label,a,b) in [("capabilities",prev.capabilities,now.capabilities),
                       ("requirements",prev.requirements,now.requirements),
                       ("sources",prev.sources,now.sources),
                       ("trusted",prev.trusted,now.trusted),
                       ("contracts",prev.contracts,now.contracts)] do
      for x in b.eraseDups do
        -- 新增出口保证或 total 承诺不会扩大调用者的责任。删除旧承诺在下方检查。
        if label == "requirements" && (x.startsWith "ensures " || x.startsWith "total ") then continue
        unless a.contains x do messages := messages.push s!"{prev.name} {label} +{x}"
    for x in prev.requirements.eraseDups do
      if (x.startsWith "ensures " || x.startsWith "total ") && !now.requirements.contains x then
        messages := messages.push s!"{prev.name} requirements -{x}"
  return messages.toList

private partial def recordsOf (m : Module) (ty : Ty) (seen : List String) : List String := Id.run do
  match ty with
  | .cell a => return recordsOf m a seen
  | .arrow args r => return (r :: args).foldl (fun acc a => recordsOf m a acc) seen
  | .handle n _ => if seen.contains n then return seen else return n :: seen
  | .named n =>
    if seen.contains n then return seen
    if (m.opaqueOwner? n).isSome then return n :: seen
    let fields := match m.record? n with
      | some d => d.fields
      | none => ((m.enums.find? fun (e : EnumDef) => e.name.text == n).map EnumDef.variants).getD #[]
    return fields.foldl (fun acc field => recordsOf m field.2 acc) (n :: seen)
  | _ => return seen

private def passingLabel : Passing → String
  | .value => ""
  | .update => "update "
  | .shared => "shared "
  | .owned => "writeback "
  | .taken => "move "

-- 依赖别名只参与 Accord 名字解析，外部签名和布局使用同一份 C 声明。
private def externalType (m : Module) (ty : Ty) : String :=
  match ty with
  | .named n => ((m.cLayout? n).map (·.name.text)).getD n
  | _ => toString ty

-- 模拟返回值不属于契约。保留跨边界的类型、交接、回调与布局约定。
private def externalContract (m : Module) (symbol : String) : Check String := do
  let some f := m.funcs.find? (·.name.text == symbol) | throw "API: 外部符号未声明"
  let some s := f.ffi | throw "API: 缺少外部契约"
  let mut fields := #[]
  for (_,a) in f.params, mode in s.modes do
    fields := fields.push (passingLabel mode ++ externalType m a)
  let mut text := s!"{symbol}({String.intercalate ", " fields.toList}) -> {externalType m f.result}"
  if let some i := s.depends then text := text ++ s!" depends #{i}"
  if s.sync then text := text ++ " sync"
  if s.callback then text := text ++ " " ++ s.model
  if !s.caps.isEmpty then text := text ++ " with " ++ String.intercalate "," s.caps
  for n in (recordsOf m f.signature []).mergeSort do
    if m.handles.any (·.name.text == n) then continue
    let some d := m.record? n | throw "API: 外部布局缺失"
    let some decl := m.cLayout? n | throw (d.name.error "API: 外部布局缺失")
    text := text ++ " " ++ Foreign.layoutText decl (← Foreign.layout m d)
    for (k,t) in d.fields do text := text ++ s!" {k.text}={t}"
  return text

def entry (src : SourceText) (limits : Stage.Limits := {}) : Check Lean.Json := do
  let ps ← compile (← Stage.prepare src {} limits)
  let s := Boundary.summarize ps
  return Lean.Json.mkObj [("capabilities", Lean.toJson s.needs), ("trusted", Lean.toJson s.trusted)]

def layouts (src : SourceText) (limits : Stage.Limits := {}) : Check String := do
  let m ← Stage.prepare src {} limits
  discard (compile m false)
  let mut lines := #[]
  for d in m.records do
    if let some decl := m.cLayout? d.name.text then
      lines := lines.push (Foreign.layoutText decl (← Foreign.layout m d))
  return String.intercalate "\n" lines.toList

-- 对外描述源级借用契约。内部选择列的数量、字段名和分支编号不属于公共 API。
private def resultText (m : Module) (f : Func) : Check String := do
  let some loan := f.projection | return toString f.result
  let s ← LoanPaths.signature m f loan 0
  let item := (if loan.mode == .readOnly then "ref " else "mut ") ++ toString s.payload
  match loan.carrier with
  | .direct => return item
  | .optional => return s!"Option({item})"
  | .fallible =>
    let some (_,a) := s.wrapper.bind fun d => d.variants.find? (·.1.text == s.bad)
      | throw (f.name.error "API: 借用出口缺少失败类型")
    return s!"Result({item}, {a})"

def snapshot (src : SourceText) (target : IntTarget := {}) (limits : Stage.Limits := {}) : Check Snapshot := do
  let m ← Stage.prepare src target limits
  let (ps,logic) ← compileWithLogic m false
  let mut exports := #[]
  for f in m.funcs do
    if !f.exported then continue
    let mut layouts := #[]
    for name in (recordsOf m f.signature []).mergeSort do
      if (m.opaqueOwner? name).isSome then
        layouts := layouts.push s!"opaque struct {name}"
        continue
      if let some h := m.handles.find? (·.name.text == name) then
        let kind := if h.capability then "capability " else ""
        let cleanup ← externalContract m h.release.text
        layouts := layouts.push s!"{kind}opaque {name} release {cleanup}"
        continue
      if let some e := m.enums.find? (·.name.text == name) then
        let vs := e.variants.toList.map fun (k,t) =>
          if e.nullary.contains k.text then k.text else s!"{k.text}: {t}"
        layouts := layouts.push ("enum " ++ name ++ " { " ++ String.intercalate ", " vs ++ " }")
        continue
      let some d := m.record? name | throw "API: 未知类型"
      if let some decl := m.cLayout? name then
        layouts := layouts.push (Foreign.layoutText decl (← Foreign.layout m d))
      let fields := d.fields.toList.map fun (k,t) => s!"{k.text}: {t}"
      layouts := layouts.push (name ++ (if d.copyable then ": Copy" else "") ++
        " { " ++ String.intercalate ", " fields ++ " }")
    let some p := ps.find? (·.name == f.name.text) | throw "API: 缺少过程"
    let mut modes := p.modes
    let mut widths := p.widths
    let mut groups := #[]
    for group in f.groups do
      let mut types := #[]
      for (x,ty) in group do
        let width := widths.headD 1
        widths := widths.drop 1
        let parts := modes.take width
        if parts.length != width then throw "API: 缺少参数契约"
        modes := modes.drop width
        let mode := if parts.contains .taken then Passing.taken
          else if parts.contains .owned || (parts.contains .update && parts.contains .shared) then .owned
          else if parts.contains .shared then .shared
          else if parts.contains .update then .update else .value
        let label := match f.intents.lookup x.text,ty with
          | some .readOnly,_ => "shared "
          | some .byValue,.named n =>
            if (m.record? n).any (!·.copyable) || m.enums.any (·.name.text == n) then "move "
            else passingLabel mode
          | _,_ => passingLabel mode
        types := types.push (label ++ toString ty)
      groups := groups.push types.toList
    let summary := Boundary.summarize ps f.name.text m
    let c : Contract := {
      name := f.name.text
      groups := groups.toList
      result := ← resultText m f
      records := layouts.toList
      capabilities := summary.needs
      trusted := summary.trusted
      contracts := ← summary.trusted.mapM (externalContract m)
      requirements := (f.constraints.map fun (d,x) => d.text ++ " " ++ x.text) ++ logic.api f.name.text
      sources := (if f.projection.isSome then ["success borrows parameter #1"] else []) ++
        (p.loans.map fun (field,src) => match src with
        | .localSlot i => s!"result[{field}] depends #{i}"
        | .inherited i => s!"result[{field}] inherits #{i}").mergeSort }
    exports := exports.push c
  return ⟨2,exports.toList.mergeSort (fun a b => a.name ≤ b.name)⟩

end Accord.Api
