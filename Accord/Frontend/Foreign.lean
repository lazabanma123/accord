import Accord.IR.ByteView

/-! 单模块的 C 边界。声明决定资源交接，mock 只描述有限的模拟行为。 -/
namespace Accord.Foreign

structure Layout where
  size : Nat
  alignment : Nat
  offsets : List (String × Nat)
  deriving Inhabited, Repr, BEq

private def roundUp (x a : Nat) := (x + a - 1) / a * a

-- Vec 特化时可能还没做按值递归检查。每条字段路径至多经过模块中的每份声明一次，
-- 同一份子记录在不同字段中复用已算出的布局，避免重复展开整棵字段树。
private def measure (m : Module) (d : RecordDef) (remaining : Nat) :
    StateT (Std.HashMap String Layout) (Except String) Layout := do
  if let some l := (← get)[d.name.text]? then return l
  let reprC := m.cLayout? d.name.text
  let pack := (reprC.map CLayoutDecl.pack).getD 0
  let align := (reprC.map CLayoutDecl.align).getD 0
  if d.fields.isEmpty then throw (d.name.error "LAYOUT: 空结构体需要明确的存储表示")
  let mut size := 0
  let mut alignment := max 1 align
  let mut fields := #[]
  for (k,a) in d.fields do
    let (element,count) := match a with
      | .fixedArray kind n => (Ty.integer kind,n)
      | _ => (a,1)
    if reprC.isSome && element.intKind?.isNone then throw (k.error "LAYOUT: 原型只支持整数 C 字段")
    let (bytes,natural) ← match element.byteWidth? m.target with
      | some width => pure (width * count,width)
      | none => do
        let .named name := a | throw (k.error "LAYOUT: 需要标量、定长整数数组或 Copy 结构体")
        let some child := m.records.find? (·.name.text == name)
          | throw (k.error s!"LAYOUT: 未知记录布局 {name}")
        unless child.copyable do throw (k.error s!"COPY: {name} 未声明 Copy")
        let n+1 := remaining | throw (k.error "COPY: 按值递归")
        let inner ← measure m child n
        pure (inner.size,inner.alignment)
    let step := if pack == 0 then natural else min natural pack
    size := roundUp size step
    fields := fields.push (k.text,size)
    size := size + bytes
    alignment := max alignment step
  let total := roundUp size alignment
  unless (m.target.range .usize).fits total do throw (d.name.error "LAYOUT: 结构体大小超出 usize")
  let result : Layout := ⟨total,alignment,fields.toList⟩
  modify (·.insert d.name.text result)
  return result

def valueLayout (m : Module) (d : RecordDef) : Except String Layout :=
  (measure m d m.records.size).run' {}

def layout (m : Module) (d : RecordDef) : Except String Layout := do
  unless (m.cLayout? d.name.text).isSome do
    throw (d.name.error "LAYOUT: 缺少 C 布局声明")
  valueLayout m d

def layoutText (decl : CLayoutDecl) (l : Layout) :=
  let fields := l.offsets.map fun (k,n) => s!"{k}@{n}"
  s!"repr(C) {decl.name.text} size={l.size} align={l.alignment} " ++ String.intercalate " " fields

private def allowed (m : Module) (t : Ty) : Bool :=
  match t with
  | .named n => (m.cLayout? n).isSome && m.records.any (fun d => d.name.text == n && d.copyable)
  | .integer .. | .handle .. => true
  | _ => false

-- 同步义务由类型的清理契约决定，与具体类型名无关。
def syncHandle (m : Module) (a : Ty) : Bool :=
  match a with
  | .handle _ close => m.funcs.any fun f => f.name.text == close && f.ffi.any (·.sync)
  | _ => false

private def validate (m : Module) (f : Func) (s : External) : Except String Func := do
  let err := fun msg => f.name.error ("FFI: " ++ msg)
  if f.name.text == "main" then throw (err "main 不能由外部声明")
  let args := f.params.toList.map Prod.snd
  let r := f.result
  let cb := Ty.arrow [.i32] .i32
  let taskCall := args == [cb,.ownedI32] && syncHandle m r &&
    (if s.depends.isSome then s.depends == some 2 else s.modes.getLast? == some .taken)
  for a in args, mode in s.modes do
    if a.resource != mode.heap then throw (err "资源形参须显式指定 shared、writeback 或 move")
    if !allowed m a && !((s.callback || taskCall) && a == cb) && a != .ownedI32 then
      throw (err s!"不支持的参数 {a}，按值结构需要 repr(C) 和 Copy")
  unless allowed m r || r == .unit do throw (err s!"不支持的返回类型 {r}")
  for a in r :: args do
    if let .handle n _ := a then
      if m.handles.any (fun h => h.name.text == n && h.capability) && s.caps.isEmpty then
        throw (err s!"操作 {n} 需要显式 with 能力")
  let consumes := s.modes == [.taken]
  if let some i := s.depends then
    unless i > 0 && args[i-1]? == some Ty.ownedI32 && s.modes[i-1]? == some .shared &&
        syncHandle m r && ["","spawn"].contains s.model do
      throw (err "DEPENDS: 需要 shared Owned(i32) 来源和带 sync 清理的返回句柄")
  if s.sync then
    unless consumes && args.any (syncHandle m) && (r == .i32 || r == .unit) &&
        ["","result","release"].contains s.model do
      throw (err "SYNC: 同步必须消费一个有等待义务的句柄")
  else if args.any (syncHandle m) then
    throw (err "SYNC: 外部函数接管任务必须显式同步")
  if syncHandle m r && !["","spawn"].contains s.model then
    throw (err "TASK: 任务只能由启动操作产生")
  let compatible : Bool := match s.model with
    | "spawn" => taskCall || (args == [.ownedI32] && syncHandle m r &&
        (s.depends.isSome || s.modes == [.taken]))
    | "result" => s.sync && r == .i32
    | "" => !s.callback
    | "const" | "available" => args == [] && r == .i32
    | "open" => args == [] && (r matches .handle ..)
    | "read" => s.modes == [.shared] && r == .i32
    | "write" => s.modes == [.owned,.value] && args[1]? == some Ty.i32 && r == .unit
    | "consume" => consumes && r == .unit
    | "release" | "unregister" => consumes && r == .unit &&
        m.handles.any (fun h => h.release.text == s.symbol)
    | "add" => args == [.i32,.i32] && r == .i32
    | "identity" => args == [r] && (!r.resource || consumes)
    | "register" => consumes && args == [.ownedI32] && (r matches .handle ..)
    | "serial" | "concurrent" => args == [cb,.i32] && r == .i32
    | _ => false
  unless compatible do throw (err s!"mock {s.model} 与签名或资源交接不一致")
  if !(m.target.range .i32).fits s.value then throw (err "模拟值超出 i32")
  if s.model == "register" then
    let .handle _ close := r | throw (err "需要注册句柄")
    unless m.funcs.any (fun g => g.name.text == close && g.ffi.any (·.model == "unregister")) do
      throw (err "注册句柄必须配对 unregister")
  if s.callback then
    -- 两次调用共享一个环境。已知闭包复用 Expand 的实例化与形参权限推导。
    let k := f.params[0]!.1
    let x := f.params[1]!.1
    let y := {k with text := "#first"}
    return {f with body := #[.bind y none (.call k #[.var x]),.ret k (.call k #[.var y])]}
  return f

def prepare (m : Module) : Except String Module := do
  if m.libraries.contains "platform.bytes" then
    for d in m.records do
      for (k,t) in d.fields do
        if ByteView.contains t then throw (k.error "BYTE_VIEW: 不能保存临时借用字段")
    for d in m.enums do
      for (k,t) in d.variants do
        if ByteView.contains t then throw (k.error "BYTE_VIEW: 不能保存临时借用载荷")
    for f in m.funcs do ByteView.validate f
  for decl in m.layouts do
    let some d := m.records.find? (·.name.text == decl.record) | throw (decl.name.error "LAYOUT: 未声明的类型")
    discard (layout m d)
  let mut seen := []
  for h in m.handles do
    let n := h.name.text
    if seen.contains n || m.records.any (·.name.text == n) || m.enums.any (fun d =>
        d.name.text == n || d.variants.any (·.1.text == n)) || m.funcs.any (·.name.text == n) then
      throw (h.name.error "DUPLICATE: 外部句柄类型重名")
    seen := n :: seen
    if h.release.text == ByteView.handle.release.text && n == ByteView.handle.name.text then continue
    let some f := m.funcs.find? (·.name.text == h.release.text)
      | throw (h.release.error "FFI: 缺少外部清理声明")
    let some s := f.ffi | throw (h.release.error "FFI: 清理必须是外部声明")
    unless f.params.toList.map Prod.snd == [.handle n h.release.text] &&
        s.modes == [.taken] && f.result == .unit && ["","release","unregister"].contains s.model do
      throw (h.release.error s!"FFI: 清理需要 (move {n}) -> ()")
  let mut fs := #[]
  for f in m.funcs do
    if let some s := f.ffi then fs := fs.push (← validate m f s)
    else fs := fs.push f
  return {m with funcs := fs}

end Accord.Foreign
