import Accord.IR.Plan
import Accord.Frontend.Expand

/-! 检查类型和 Copy 资格。Owned 的载荷打包与向量的元素布局各用自己的表示。 -/
namespace Accord

def Module.record? (m : Module) (n : String) := m.records.find? (·.name.text == n)

-- 可执行签名不允许未特化的类型应用。字段布局另由 Expand.validate 检查。
partial def Lower.checkResolved (p : Token) : Ty → Check Unit
  | .applied n _ => throw (p.error s!"TYPE: 未解析的类型构造器 {n}")
  | .arrow ps r => do
    for a in ps do checkResolved p a
    checkResolved p r
  | _ => pure ()

-- Copy 只由检查器授予。沿声明追到叶子，拒绝未标记的内层、资源和按值递归。
partial def checkPlain (m : Module) (t : Token) (ty : Ty) : Check Unit := do
  match ty with
  | .applied .. =>
    let _ ← Expand.inlineNames m t ty
    throw (t.error s!"COPY: {ty} 尚不支持 Copy")
  | .handle .. => throw (t.error "COPY: 外部句柄含唯一所有权")
  | .storage => throw (t.error "COPY: Buffer 含唯一所有权")
  | .cell _ => throw (t.error "COPY: Owned 含唯一所有权")
  | .arrow args result =>
    for a in args do checkPlain m t a
    checkPlain m t result
  | .named n =>
    if m.enums.any (·.name.text == n) then throw (t.error s!"COPY: {n} 未声明 Copy")
    let some d := m.record? n | throw (t.error s!"TYPE: 未声明的类型 {n}")
    unless d.copyable do throw (t.error s!"COPY: {n} 未声明 Copy")
  | _ => pure ()

def Lower.cellLayout (m : Module) (p : Token) (ty : Ty) : Check CellLayout := do
  if let some w := ty.byteWidth? m.target then return {size := w, alignment := w}
  let .named n := ty | throw (p.error "TYPE: 需要标量或扁平 Copy 结构体")
  checkPlain m p ty
  let some d := m.record? n | throw (p.error "TYPE: 未知载荷类型")
  let l ← Foreign.valueLayout m d
  let fields ← d.fields.toList.mapM fun (k,a) => do
    let some w := a.byteWidth? m.target | throw (k.error "LAYOUT: 暂只支持标量字段")
    let signed := a.intKind?.any fun kind => (m.target.range kind).lo < 0
    return (w * 8,signed)
  return {size := l.size, alignment := l.alignment, fields}

def Lower.packOps (l : CellLayout) : List Op :=
  if l.fields.isEmpty then [] else [.storage (.packValue l.fields)]

-- 共享子结构只展开一次，避免把有共同叶子的类型图展开成指数大小的树。
private partial def visitRecord (m : Module) (d : RecordDef) (path done : List String) :
    Check (List String) := do
  let n := d.name.text
  if done.contains n then return done
  if path.contains n then throw (d.name.error "COPY: 按值递归")
  let mut checked := done
  let mut fields := #[]
  for (k,ty) in d.fields do
    if fields.contains k.text then throw (k.error "DUPLICATE: 字段重名")
    fields := fields.push k.text
    if let .arrow .. := ty then throw (k.error "COPY: 暂不支持函数字段")
    if d.copyable then checkPlain m k ty
    if let .named child := ty then
      if m.enums.any (·.name.text == child) then continue
      let some inner := m.record? child | throw (k.error "TYPE: 未知字段类型")
      checked ← visitRecord m inner (n :: path) checked
  return n :: checked

def validateRecords (m : Module) : Check Unit := do
  let mut names := #[]
  for d in m.records do
    if names.contains d.name.text || m.funcs.any (·.name.text == d.name.text) then
      throw (d.name.error "DUPLICATE: 类型或构造器重名")
    names := names.push d.name.text
  let mut done := []
  for d in m.records do done ← visitRecord m d [] done

def elementLayout (fs : Module) (t : Token) (a : Ty) : Check CellLayout := do
  -- Vec 按原值存取。单标量的普通 Copy 包装与内层标量大小、对齐一致。
  -- 只在计算步长时使用此等价，不能改变 Owned 的打包方式或 C 布局。
  if let .named n := a then
    if let some d := fs.record? n then
      checkPlain fs t a
      let fields := d.fields.map fun (k,b) => Id.run do
        let .named inner := b | return (k,b)
        let some child := fs.record? inner | return (k,b)
        let #[(_,scalar)] := child.fields | return (k,b)
        if child.copyable && !fs.layouts.any (·.1 == inner) && (scalar.byteWidth? fs.target).isSome then
          return (k,scalar)
        return (k,b)
      let l ← Foreign.valueLayout fs {d with fields}
      -- 按原始字段判断。仅有一个标量的嵌套包装在值层仍保留一层记录。
      let layout : CellLayout := {size := l.size, alignment := l.alignment}
      if d.fields.size > 4 || l.size > 32 then return layout
      let mut columns := #[]
      for (_,ty) in d.fields, (_,offset) in l.offsets do
        let some bytes := ty.byteWidth? fs.target | return layout
        let signed := ty.intKind?.any fun kind => (fs.target.range kind).lo < 0
        columns := columns.push ({offset,bytes,signed} : Column)
      return {layout with elements := .flat columns.toList}
  if a.payload?.isSome then return ← Lower.cellLayout fs t (.integer .usize)
  let layout ← Lower.cellLayout fs t a
  let signed := a.intKind?.any fun kind => (fs.target.range kind).lo < 0
  return {layout with elements := .scalar signed}

end Accord
