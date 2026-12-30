import Accord.IR.CheckedState
import Accord.IR.Allocation
import Accord.Frontend.Expand
import Accord.Frontend.Parent
import Accord.Frontend.Foreign
import SHITalgebra.Derived.L1.L1Resume
import Accord.IR.Loans
import Accord.IR.Logic

/-! 值操作与资源指令共用一棵控制流树。E 只检查资源投影。
    每个过程有独立的名字空间，直接调用按契约交接默认堆上的整槽。 -/
namespace Accord
open SHITalgebra
open Owner.Creation (Event)

structure Binding where
  token : Token
  id : Nat
  ty : Ty
  label : String
  deriving Inhabited

structure Context where
  library : Option String := none
  modes : Modes := []
  closers : List (String × External) := []
  releases : List ReleasePlan := []
  params : List Passing := []
  output : Option Nat := none
  externalHeap : Bool := false
  vars : List Binding := []
  state : CheckedState := .start
  owners : List Nat := []
  nextId : Nat := 1
  numbers : Std.HashSet Nat := {}
  scopeStart : Nat := 1
  moved : List (Nat × Token) := []
  -- 原绑定编号与闭包环境叶子编号，按捕获的逆序交还。两个编号均在本帧有效。
  restores : List (Nat × Nat) := []
  captureNames : List String := []
  readOnly : List Nat := []

def Context.lookup (c : Context) (x : Token) : Check Binding := do
  -- 最近的声明即使已移交也遮蔽外层。位置随绑定标识保存。
  let some b := c.vars.find? (·.token.text == x.text)
    | throw (x.error s!"UNBOUND: {x.text}")
  if (c.restores.lookup b.id).isSome then
    throw (x.error s!"CAPTURE_BUSY: {x.text} 正由闭包独占，退出闭包作用域后才能访问")
  if let some atMove := c.moved.lookup b.id then
    throw (x.error s!"MOVED: {x.text} 已移交（声明 {b.token.location}，移交 {atMove.location}）")
  if b.ty.resource && (c.state.env b.id).isNone then
    throw (x.error s!"RESOURCE: {x.text} 缺少有效所有者")
  return b

def Context.bind (c : Context) (x : Token) (ty : Ty) : Check (Context × Nat) := do
  let prior := c.vars.find? (·.token.text == x.text)
  if let some b := prior then
    if b.id ≥ c.scopeStart && ((c.moved.lookup b.id).isNone || (c.restores.lookup b.id).isSome) then
      throw (x.error s!"DUPLICATE: {x.text}（声明 {b.token.location}）")
  let id := c.nextId
  let label := if prior.isSome then s!"{x.text}@{x.line}:{x.col}" else x.text
  let numbers := if ty matches .integer _ | .bool | .f64 then c.numbers.insert id else c.numbers
  return ({c with vars := ⟨x,id,ty,label⟩ :: c.vars, nextId := id+1, numbers},id)

def Context.advance (c : Context) (t : Token) (ev : Event) : Check Context := do
  let some st := c.state.advance ev
    | throw (t.error "RESOURCE: 无法执行资源移交或分配")
  return {c with state := st, owners := Owner.bindings [ev.instr] ++ c.owners}

def Context.label (c : Context) (id : Nat) : String :=
  if id == 0 then "heap" else
    ((c.vars.find? (·.id == id)).map (·.label)).getD s!"#{id}"

def Context.freeSlot (c : Context) : Nat := c.state.freeSlot

private def respects (params : List Passing) (readonly : List Nat) (op : Op) : Bool :=
  let writable := fun id => id == 0 || (params[id-1]? != some .shared && !readonly.contains id)
  match op with
  | .mem (.write x _) _ | .mem (.free x) _ | .mem (.move x _) _ | .set x => writable x
  | .elements (.append _ x ty) _ => !ty.resource || writable x
  | .seal _ fields => fields.all fun (x,ty) => !ty.resource || writable x
  | .openCell id _ _ => writable id
  | .invoke _ args .. => args.all fun (mode,x) => !mode.exclusive || writable x
  | _ => true

-- 只有真正的释放执行清理。port 归还给调用者时仍由外层负责。
private def release (c : Context) (ty : Ty) (id : Nat) (label : String) : List Op :=
  let free := Op.mem (.free id) label
  match ty with
  | .handle _ close => (c.closers.lookup close).toList.map (fun s => .host s (some id)) ++ [free]
  | _ => [free]

-- 按内部字段名识别整组清理。普通调用接管所有资源字段，调用方只注销端口。
private def releaseCode (c : Context) (frees : List Owner.Instr) :
    Check Code := do
  let mut pieces : Array Code := #[]
  let mut done := []
  let mut ops := #[]
  for i in frees do
    let .free x := i | throw "RELEASE: 清理列表含有非释放指令"
    if done.contains x then continue
    let binding := c.vars.find? (·.id == x)
    let some ⟨method,fields,tags⟩ := binding.bind fun b =>
        c.releases.find? fun plan => plan.fields.any (·.text == b.token.text)
      | do
        let ty := (binding.map Binding.ty).getD .unit
        ops := ops ++ (release c ty x (c.label x)).toArray
        continue
    let mut args := #[]
    let mut inputs := #[]
    let mut ids := #[]
    for field in fields do
      let b ← c.lookup field
      if b.ty.resource then
        unless frees.any (fun op => match op with | .free y => y == b.id | _ => false) do
          throw (field.error "RELEASE: 清理需要完整的所有权")
        args := args.push (Passing.taken,b.id)
        ids := ids.push b.id
        done := b.id :: done
      else
        inputs := inputs.push (Op.get b.id)
        args := args.push (.value,0)
    unless c.modes.lookup method.text == some (args.toList.map Prod.fst) do
      throw (method.error "RELEASE: 清理方法必须接管全部资源字段")
    let call := inputs.push (.invoke method args.toList none none [])
    let active := call.push .drop
    if tags.isEmpty then
      ops := ops ++ active
    else
      -- 复用枚举标签。非活动路径只注销占位，执行器会检查这些位置确实为空。
      -- 与 match 同样在分流前交出端口，每个叶分支接回并清空，汇合时无余项。
      let mut resume := #[]
      for id in ids do
        let some slot := c.state.env id | throw (method.error "RELEASE: 缺少载荷")
        ops := ops.push (.port (.free id))
        resume := resume.push (Op.port (.create id slot 0))
      let empty := .inactive ids.toList :: ids.toList.map fun id => Op.mem (.free id) (c.label id)
      let vacant := Control.block (resume.toList ++ empty)
      let mut guarded := Control.block (resume.toList ++ active.toList)
      for (tag,i) in tags do
        let b ← c.lookup tag
        let test := [Op.get b.id, .push i, .binary tag .eq (IntTarget.range {} .i32)]
        guarded := .seq (.block test) (.branch guarded vacant)
      pieces := (pieces.push (.block ops.toList)).push guarded
      ops := #[]
  let tail := Control.block ops.toList
  return pieces.foldr Control.seq tail

-- 先清理实际跨出的作用域。只有最终目标要求保留的绑定才参与配平。
private structure Boundary where
  entry : Context
  isLoop : Bool := false

-- 合并连续的直线段，保持出口的清理序列可直接核对。
private def prependCleanup (a b : Code) : Code :=
  match a,b with
  | .block xs,.block ys => .block (xs ++ ys)
  | _,.block [] => a
  | _,_ => .seq a b

private def closeScopes (c : Context) (t : Token) (frames : List Boundary)
    (dest : Option Exit) (keep : List Nat := []) : Check (CheckedState × Code) := do
  let mut st := c.state
  let mut chunks : Array Code := #[]
  let mut moved := c.moved
  let mut pending := c.restores
  for frame in frames do
    let mut returns := #[]
    let base := frame.entry
    -- 生成环境 Release 的归还部分。按 ID 而非拼写定位，未调用的闭包也要归还。
    while !pending.isEmpty && pending.head!.2 ≥ base.nextId do
      let (home,field) := pending.head!
      pending := pending.tail
      let some b := c.vars.find? (·.id == field) | throw (t.error "CAPTURE: 缺少写回字段")
      if b.ty.resource then
        let ev := Event.move field home
        let some out := st.advance ev | throw (t.error "BALANCE: 闭包必须归还完整的 mut 捕获")
        st := out
        returns := returns.push (Op.mem ev.instr s!"{b.label} -> {c.label home}")
        moved := moved.filter (·.1 != home)
      else
        returns := returns.push (.get field) |>.push (.set home)
    let locals := (L1.Resume.locals base.state.toState c.owners).filter (!keep.contains ·)
    let some (out, ops) := st.unwind locals
      | throw (t.error "SCOPE: 无法清理局部对象")
    -- 归还之后、释放之前的表才是本层清理方法读取的环境。按层拼接，避免把外层归还提前。
    if !returns.isEmpty then chunks := chunks.push (.block returns.toList)
    if !ops.isEmpty then
      chunks := chunks.push (← releaseCode {c with state := st, moved, restores := pending} ops)
    st := out
    if dest.isNone || (frame.isLoop && dest != some .returned) then
      if moved.any (fun (id,_) => id < base.nextId && (base.moved.lookup id).isNone) then
        throw (t.error "SCOPE: 外层值发生移交")
      unless (base.owners ++ c.owners).all (fun x => (out.env x).isSome == (base.state.env x).isSome) do
        throw (t.error "SCOPE: 外层绑定未恢复")
      return (out, chunks.foldr prependCleanup (.block []))
  unless dest == some .returned do
    throw (t.error "LOOP: break 和 continue 只能用于循环内")
  let ports := keep.map fun id => Op.port (.free id)
  return (st, chunks.foldr prependCleanup (.block ports))

-- 显式离开时先执行沿途的归还与清理。正常落空还要把状态交给外层。
private def exitCode (c : Context) (t : Token) (frames : List Boundary)
    (dest : Exit) (keep : List Nat := []) : Check Code := do
  let (_,cleanup) ← closeScopes c t frames (some dest) keep
  return .seq cleanup (.exit dest)

def requireTy (t : Token) (want got : Ty) : Check Unit := do
  if want != got then throw (t.error s!"TYPE: 需要 {want}，实际为 {got}")

def expectOwned (c : Context) (t : Token) : Check Binding := do
  let b ← c.lookup t
  unless b.ty.payload?.isSome do throw (t.error s!"TYPE: 需要 Owned 值，实际为 {b.ty}")
  return b

private def expectOwner (c : Context) (t : Token) : Check Binding := do
  let b ← c.lookup t
  unless b.ty.resource do throw (t.error "TYPE: 需要资源")
  return b

def Module.record? (m : Module) (n : String) := m.records.find? (·.name.text == n)

def findFn (m : Module) (t : Token) : Check Func := do
  let some f := m.funcs.find? (·.name.text == t.text)
    | throw (t.error s!"UNBOUND: 找不到函数 {t.text}")
  return f

-- Copy 只由检查器授予。沿声明追到叶子，拒绝未标记的内层、资源和按值递归。
-- 可执行签名不允许未特化的类型应用。字段布局另由 Expand.validate 检查。
private partial def checkResolved (p : Token) : Ty → Check Unit
  | .applied n _ => throw (p.error s!"TYPE: 未解析的类型构造器 {n}")
  | .arrow ps r => do
    for a in ps do checkResolved p a
    checkResolved p r
  | _ => pure ()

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

private def cellLayout (m : Module) (p : Token) (ty : Ty) : Check CellLayout := do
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

private def packOps (l : CellLayout) : List Op :=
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

def Context.local? (c : Context) (x : Token) := c.vars.any (·.token.text == x.text)

def resolveValue (m : Module) (c : Context) (x : Token) : Check (Ty × List Op) := do
  -- heap 是根服务。点调用传递标准库的空值，局部名称不能截获生成的构造器。
  if x.text == "heap" && m.libraries.contains "memory.alloc" then
    unless (m.record? "HeapAlloc").any (fun d => d.copyable && d.fields.isEmpty) do
      throw (x.error "TYPE: 根分配器需要空的 HeapAlloc 值")
    return (.named "HeapAlloc",[.pack 0])
  if c.local? x then
    let b ← c.lookup x
    if b.ty.resource then throw (x.error s!"TYPE: {b.ty} 不能当作普通值读取")
    checkPlain m x b.ty
    return (b.ty,[.get b.id])
  let f ← findFn m x
  if !f.clauses.isEmpty || f.total then
    throw (x.error "LIR: 带契约的函数暂只支持直接调用")
  if f.direct c.modes then throw (x.error "CALL: 资源或写回函数暂不支持捕获或间接调用")
  return (f.signature,[.function x.text])

-- 类型只在当前表达式中传播，已绑定的名字、字段与用户函数都有独立类型。
private def primitiveCall (fs : Module) (c : Context) (t : Token) : Bool :=
  !c.local? t && (fs.record? t.text).isNone && !fs.funcs.any (·.name.text == t.text)

private partial def literalArithmetic (fs : Module) (c : Context) : Expr → Bool
  | .num .. => true
  | .call t #[a] => t.text == "bit_not" && primitiveCall fs c t && literalArithmetic fs c a
  | .binary t a b | .call t #[a,b] =>
    match Binary.parse t.text with
    | some op => !op.comparison && op != .addOverflow && primitiveCall fs c t &&
        literalArithmetic fs c a && literalArithmetic fs c b
    | none => false
  | _ => false

-- 资源闭包已展开为直接调用。
private def directFn? (fs : Module) (c : Context) (t : Token) : Option Func := do
  guard (!c.local? t)
  let f ← fs.funcs.find? (·.name.text == t.text)
  guard (f.direct c.modes)
  return f

-- 形参编号取声明顺序，普通值在栈上。所有实参准备完毕才移交所有权。
private def arguments (c : Context) (t : Token) (f : Func)
    (args : Array Expr) (lower : Expr → Ty → Check (Ty × List Op)) :
    Check (List Op × List (Passing × Nat)) := do
  if (c.closers.lookup f.name.text).isSome then throw (t.error "FFI: release 只由作用域清理调用")
  unless args.size == f.params.size do
    throw (t.error "ARITY: 含资源或写回的函数必须一次提供全部实参")
  let some modes := c.modes.lookup t.text | throw (t.error "缺少参数契约")
  let mut ops := #[]
  let mut actuals : Array (Passing × Nat) := #[]
  let mut readers := []
  for arg in args, (formal,ty) in f.params, mode in modes do
    if mode == .value then
      if f.intents.lookup formal.text == some .readOnly then
        let source := match arg with
          | .var x | .field x _ => some x
          | _ => none
        if let some x := source then
          let b ← c.lookup x
          if actuals.any (fun (p,id) => id == b.id && p.exclusive) then
            throw (x.error "ALIAS: ref 与独占实参重叠")
          readers := b.id :: readers
      let (got,part) ← lower arg ty
      requireTy t ty got
      if f.ffi.any (!·.callback) && (ty matches .arrow ..) then
        let [.function name 0] := part
          | throw (t.error "TASK: 任务入口需要静态可知的普通函数")
        ops := ops.push (.worker t name)
      else ops := ops ++ part.toArray
      actuals := actuals.push (.value,0)
    else
      let .var x := arg | throw (t.error "ARG: 资源或写回实参需要已绑定的名字")
      let b ← c.lookup x
      requireTy x ty b.ty
      if (mode.exclusive && readers.contains b.id) ||
          actuals.any (fun (p,id) => id == b.id && (p.exclusive || mode.exclusive)) then
        throw (x.error s!"ALIAS: {x.text} 与独占实参重叠")
      actuals := actuals.push (mode,b.id)
  return (ops.toList,actuals.toList)

-- 只在投影中登记本帧可见的责任。转出/转入对应本表的删除/新增，
-- 运行期由 invoke 接管原槽，不能再次释放、分配或扣除堆配额。
private def invoke (c : Context) (t : Token) (f : Func) (ops : List Op)
    (args : List (Passing × Nat)) (fields : Option (List (Token × Ty)) := none) :
    Check (Context × List Op × Option Token) := do
  unless fields.map (·.map Prod.snd) == f.outputs do
    throw (t.error "TYPE: 复合返回值须整体绑定")
  let mut ctx := c
  -- invoke 统一投影输入与返回。槽号只按资源列顺序保存，不重复记录目标名。
  let mut slots : Array Nat := #[]
  for (mode,id) in args do
    match mode with
    | .taken =>
      let some (st,[.free _]) := ctx.state.unwind [id]
        | throw (t.error "RESOURCE: 实参无法移交")
      ctx := {ctx with state := st, moved := (id,t) :: ctx.moved}
    | _ => pure ()
  let mut target := none
  let mut token := none
  if f.result.resource then
    let name := {t with text := s!"#ret{ctx.nextId}"}
    let (bound,id) ← ctx.bind name f.result
    let slot := ctx.freeSlot
    let ev := Event.alloc id slot 0 .value 0
    ctx ← bound.advance t ev
    slots := slots.push slot
    target := some id
    token := some name
  let mut dests := #[]
  for (x,ty) in fields.getD [] do
    let (next,id) ← ctx.bind x ty
    ctx := next
    if ty.resource then
      let slot := ctx.freeSlot
      let ev := Event.alloc id slot 0 .value 0
      ctx ← ctx.advance t ev
      slots := slots.push slot
    dests := dests.push (id,ty)
  let outputs := fields.map fun _ => dests.toList
  return (ctx,ops ++ [.invoke t args target outputs slots.toList],token)

private def projectField (fs : Module) (key : Token) (ty : Ty) (code : List Op) :
    Check (Ty × List Op) := do
  if let .overflow k := ty then
    match key.text with
    | "value" => return (.integer k,code ++ [.field 0])
    | "overflow" => return (.bool,code ++ [.field 1])
    | _ => throw (key.error "FIELD: 溢出结果只有 value 和 overflow")
  let mut ty := ty
  let mut ops := code.toArray
  for k in key.text.splitOn "." do
    let .named n := ty | throw (key.error "TYPE: 需要结构体")
    requireFields fs.privateFields key n
    let some d := fs.record? n | throw (key.error "TYPE: 未知结构体")
    let some i := d.fields.findIdx? (·.1.text == k) | throw (key.error "FIELD: 未知字段")
    ty := d.fields[i]!.2
    ops := ops.push (.field i)
  return (ty,ops.toList)

mutual
  partial def scalar (fs : Module) (c : Context) (e : Expr) (expected : Option Ty := none) :
      Check (Ty × List Op) := do
    match e with
    | .alloc t _ | .clone t =>
      throw (t.error "TYPE: 分配与克隆需要直接绑定、赋值或交给 replace")
    | .unit => return (.unit,[.push 0])
    | .var x => resolveValue fs c x
    | .field x key => do
      let b ← c.lookup x
      projectField fs key b.ty [.get b.id]
    | .str _ text => return (.str,[.text (.literal text)])
    | .real _ bits => return (.f64,[.push bits.toNat])
    | .num t n => do
      -- IEEE 754 一元负号要求 -0.0 - x，正负零互换。
      if e.unaryZero && expected == some .f64 then return (.f64,[.push (2^63)])
      let k := (expected.bind Ty.intKind?).getD fs.target.defaultInt
      unless (fs.target.range k).fits n do throw (t.error s!"OVERFLOW: 整数超出 {k} 范围")
      return (.integer k,[.push n])
    | .bool _ b => return (.bool,[.push (if b then 1 else 0)])
    | .read x => do
      let b ← expectOwned c x
      let ty := b.ty.payload?.getD .i32
      let l ← cellLayout fs x ty
      let unpack := if l.fields.isEmpty then [] else [Op.storage (.unpackValue l.fields)]
      return (ty,.mem (.read b.id) b.label :: unpack)
    | .binary t a b => do
      if let .var x := a then
        if t.text == "-" && !c.local? x && fs.funcs.any (·.name.text == x.text) then
          throw (t.error s!"TYPE: 传入负参数请写 {x.text}(-1)")
      let some op := Binary.parse t.text | throw (t.error "未知运算")
      return ← lowerBinary fs c t op a b expected
    | .call t args => do
      if t.text.startsWith "#field_" then
        let #[base] := args | throw (t.error "FIELD: 缺少接收者")
        let (ty,ops) ← scalar fs c base
        return ← projectField fs {t with text := (t.text.drop 7).toString} ty ops
      if !c.local? t then
        if let some d := fs.record? t.text then
          requireFields fs.privateFields t t.text
          unless d.copyable do throw (t.error "TYPE: Move 结构体请先绑定")
          if args.size != d.fields.size then throw (t.error "ARITY: 构造器需要完整字段")
          let mut ops := #[]
          for e in args, (_,ty) in d.fields do
            let (actual, part) ← scalar fs c e (some ty)
            requireTy t ty actual
            ops := ops ++ part.toArray
          return (.named t.text,ops.toList ++ [.pack args.size])
        -- 保留已有同名函数的普通调用和部分应用。
        if primitiveCall fs c t then
          if let some (src,dst,op) := floatPrimitive t.text then
            let #[arg] := args | throw (t.error s!"ARITY: {t.text} 需要一个实参")
            let (ty,ops) ← scalar fs c arg (some src)
            requireTy t src ty
            return (dst,ops ++ op.toList.map (Op.floating t))
          if let some (dst,op) := textPrimitive t.text then
            unless fs.libraries.contains "text.str" do
              throw (t.error "IMPORT: 访问 Str 需要 import std.text.str; 或 import std.text.string;")
            let a :: rest := args.toList | throw (t.error "ARITY: 缺少 Str 实参")
            let (ty,ops) ← scalar fs c a (some .str)
            requireTy t .str ty
            if let .length := op then
              unless rest.isEmpty do throw (t.error "ARITY: str.len 只接受一个 Str")
              return (dst,ops ++ [.text op])
            unless c.library == some "text.str" do throw (t.error "PRIVATE: 请用 std.text.str 的 str.get")
            let [i] := rest | throw (t.error "ARITY: 需要一个字节下标")
            let (kind,idx) ← scalar fs c i (some (.integer .usize))
            requireTy t (.integer .usize) kind
            return (dst,ops ++ idx ++ [.text op])
          if t.text == "array_repeat" then
            let #[.num _ n,init] := args | throw (t.error "ARRAY_LENGTH: 需要 array_repeat(正整数字面量, 初值)")
            let hint := expected.bind Ty.fixedArray?
            let (ty,ops) ← scalar fs c init (hint.map fun (k,_) => .integer k)
            let .integer k := ty | throw (t.error "TYPE: Array 需要整数初值")
            let some w := ty.byteWidth? fs.target | throw (t.error "LAYOUT: 未知元素宽度")
            unless n > 0 && (fs.target.range .usize).fits (n * w) do
              throw (t.error "ARRAY_LENGTH: 数组大小必须为正且不超出 usize")
            return (.fixedArray k n.toNat,ops ++ [.storage (.arrayRepeat n.toNat w)])
          if ["array_get","array_set","array_len"].contains t.text then
            let a :: rest := args.toList | throw (t.error "ARITY: 缺少数组")
            let (ty,load) ← scalar fs c a
            let .fixedArray k n := ty | throw (t.error "TYPE: 需要定长数组")
            if t.text == "array_len" then
              unless rest.isEmpty do throw (t.error "ARITY: array_len 只接受一个数组")
              return (.integer .usize,load ++ [.drop,.push n])
            let i :: rest := rest | throw (t.error "ARITY: 缺少下标")
            let (index,atOps) ← scalar fs c i (some (.integer .usize))
            requireTy t (.integer .usize) index
            if t.text == "array_get" then
              unless rest.isEmpty do throw (t.error "ARITY: array_get 只接受数组和下标")
              let signed := (fs.target.range k).lo < 0
              return (.integer k,load ++ atOps ++ [.storage (.arrayGet signed)])
            let [item] := rest | throw (t.error "ARITY: array_set 需要数组、下标和新元素")
            let (actual,write) ← scalar fs c item (some (.integer k))
            requireTy t (.integer k) actual
            return (ty,load ++ atOps ++ write ++ [.storage .arraySet])
          if ["value_size","value_align"].contains t.text then
            let [.var x] := args.toList | throw (t.error "TYPE: 需要已绑定的值")
            let b ← c.lookup x
            if let .fixedArray k n := b.ty then
              let some w := (Ty.integer k).byteWidth? fs.target | throw (x.error "LAYOUT: 未知元素宽度")
              return (.integer .usize,[.push (if t.text == "value_size" then n * w else w)])
            if let .named name := b.ty then
              if let some d := fs.record? name then
                if d.copyable && d.fields.any (·.2.fixedArray?.isSome) then
                  let l ← Foreign.valueLayout fs d
                  return (.integer .usize,[.push (if t.text == "value_size" then l.size else l.alignment)])
            let l ← cellLayout fs x b.ty
            return (.integer .usize,[.push (if t.text == "value_size" then l.size else l.alignment)])
          if t.text == "valid_layout" then
            let [size,alignment] := args.toList | throw (t.error "ARITY: 需要大小和对齐")
            return (.bool,(← layoutArgs fs c t size alignment) ++ [.storage .valid])
          if ["buffer_size","buffer_align","buffer_byte"].contains t.text then
            let .var x :: rest := args.toList | throw (t.error "TYPE: 需要 Buffer 绑定")
            let b ← c.lookup x
            requireTy x .storage b.ty
            let read := Op.mem (.read b.id) b.label
            if t.text == "buffer_byte" then
              let [index] := rest | throw (t.error "ARITY: 需要字节索引")
              let (ty,ops) ← scalar fs c index (some (.integer .usize))
              requireTy t (.integer .usize) ty
              return (.integer .u8,read :: ops ++ [.storage .byte])
            unless rest.isEmpty do throw (t.error "ARITY: 只需要一个存储块")
            return (.integer .usize,[read,.storage (if t.text == "buffer_size" then .size else .alignment)])
          if t.text == "copy" then
            if let [.var x] := args.toList then
              throw (t.error s!"UNBOUND: 没有内置 copy，Copy 值可直接绑定，显式复制请用 clone({x.text})")
          if t.text == "as_overflow" then
            let [.var target, value] := args.toList
              | throw (t.error "ARITY: 需要 as_overflow(目标整数类型, 值)")
            let some k := IntKind.parse target.text | throw (target.error "TYPE: 需要目标整数类型")
            let (src,ops) ← scalar fs c value
            unless src.intKind?.isSome do throw (t.error "TYPE: 只能转换整数")
            return (.overflow k,ops ++ [.convert (fs.target.range k)])
          if t.text == "bit_not" then
            let [a] := args.toList | throw (t.error "ARITY: bit_not 需要一个实参")
            let (.integer k,ops) ← scalar fs c a expected | throw (t.error "TYPE: bit_not 需要整数")
            let r := fs.target.range k
            -- 在操作数的位宽上取反。掩码按该类型表示，实参只求值一次。
            let mask := if r.lo < 0 then -1 else r.hi
            return (.integer k,ops ++ [.push mask,.binary t .bitXor r])
          if let some op := Binary.parse t.text then
            let [a,b] := args.toList | throw (t.error s!"ARITY: {t.text} 需要两个实参")
            return ← lowerBinary fs c t op a b expected
      if let some f := directFn? fs c t then
        let (ops,inputs) ← arguments c t f args (fun x ty => scalar fs c x (some ty))
        if f.result.resource || inputs.any (·.1 == .taken) then
          throw (t.error "CALL: 移交所有权的调用请先单独绑定结果")
        let (_,code,_) ← invoke c t f ops inputs
        return (f.result,code)
      -- 对返回的函数继续调用时，先求值一次目标，再独立检查这一对括号。
      let (start,head,args) ← if t.text == "#apply" then do
          let some fnValue := args[0]? | throw (t.error "ARITY: 缺少调用目标")
          let (ty,ops) ← scalar fs c fnValue
          pure (ty,ops,args.extract 1 args.size)
        else do
          let (ty,ops) ← resolveValue fs c t
          pure (ty,ops,args)
      -- 捕获环境与调用是两件事。fn () 没有显式实参，不能按扁平形参数提前执行。
      if let [.function n 0] := head then
        if let some f := fs.funcs.find? (·.name.text == n) then
          if f.captures > 0 && args.size == f.captures then
            let .arrow group ret := start | throw (t.error "TYPE: 缺少闭包环境")
            unless args.size == group.length do throw (t.error "ARITY: 闭包环境不完整")
            let mut bound := #[]
            for arg in args, want in group do
              let (actual, part) ← scalar fs c arg (some want)
              requireTy t want actual
              bound := bound ++ part.toArray
            return (ret,bound.toList ++ [.function n args.size])
      let mut ty := start
      let mut ops := head.toArray
      let mut i := 0
      repeat
        let .arrow group result := ty | throw (t.error "ARITY: 调用目标或参数数量不匹配")
        if group.length > args.size - i || (group.isEmpty && !args.isEmpty) then
          throw (t.error s!"ARITY: 此组须一次提供 {group.length} 个实参")
        for want in group do
          let (actual, part) ← scalar fs c args[i]! (some want)
          requireTy t want actual
          ops := ops ++ part.toArray
          i := i + 1
        ops := ops.push (.apply t group.length)
        ty := result
        if i == args.size then break
      return (ty,ops.toList)

  partial def lowerBinary (fs : Module) (c : Context) (t : Token) (op : Binary)
      (a b : Expr) (expected : Option Ty) : Check (Ty × List Op) := do
    let hint := match op, expected with
      | .addOverflow, some (.overflow k) => some (Ty.integer k)
      | .addOverflow, _ => none
      | _, _ => if op.comparison then none else expected
    -- 先从非字面量的一侧取类型。执行顺序始终是左、右、运算。
    let ((ta,left),(tb,right)) ←
      if hint.isNone && !(b matches .num ..) && literalArithmetic fs c a then do
        let r ← scalar fs c b none
        pure (← scalar fs c a (some r.1), r)
      else do
        let l ← scalar fs c a hint
        pure (l, ← scalar fs c b (some l.1))
    requireTy t ta tb
    if ta == .f64 then
      unless op.comparison || [.add,.sub,.mul,.div].contains op do
        throw (t.error "TYPE: f64 只支持四则运算与比较")
      return (if op.comparison then .bool else .f64,left ++ right ++ [.floating t (.binary op)])
    let (result,range) ← match ta with
      | .integer k =>
        let ty := if op.comparison then Ty.bool else if op == .addOverflow then .overflow k else ta
        pure (ty,fs.target.range k)
      | .bool =>
        unless op == .eq || op == .ne do throw (t.error "TYPE: 布尔值只支持相等比较")
        pure (.bool,IntRange.mk 0 1)
      | _ => throw (t.error "TYPE: 二元运算需要整数或布尔值")
    return (result, left ++ right ++ [.binary t op range])
  partial def layoutArgs (fs : Module) (c : Context) (t : Token)
      (size alignment : Expr) : Check (List Op) := do
    let (a,left) ← scalar fs c size (some (.integer .usize))
    let (b,right) ← scalar fs c alignment (some (.integer .usize))
    requireTy t (.integer .usize) a
    requireTy t (.integer .usize) b
    return left ++ right
end

-- 在原环境中确定右侧的计算和移交来源。只有构造堆对象需要新的槽。
private structure Prepared where
  ty : Ty
  ops : List Op
  source : Option (Nat × Token) := none

private def prepare (fs : Module) (c : Context) (expected : Option Ty) (e : Expr) :
    Check Prepared := do
  match e with
  | .alloc t init =>
    let (ty, ops) ← scalar fs c init (expected.bind Ty.payload? |>.orElse fun _ => some .i32)
    let l ← cellLayout fs t ty
    return {ty := .cell ty, ops := ops ++ packOps l}
  | .call t #[.var x, value] =>
    if t.text == "init_buffer" && primitiveCall fs c t then
      unless value matches .var .. | .num .. | .real .. | .bool .. do throw (t.error "TYPE: 初值请先单独绑定")
      let block ← c.lookup x
      requireTy x .storage block.ty
      let (ty,ops) ← scalar fs c value (expected.bind Ty.payload?)
      let l ← cellLayout fs t ty
      -- 先检查请求，在同一槽写入初值，随后普通 Move 移交给新绑定。
      return {
        ty := .cell ty, source := some (block.id,x)
        ops := [.mem (.read block.id) block.label] ++ ops ++ packOps l ++
          [.storage (.initialize block.id l.size l.alignment),.mem (.write block.id 0) block.label]}
  | .clone x =>
    let b ← c.lookup x
    if let .cell (.named n) := b.ty then
      unless (fs.record? n).any (·.copyable) do
        throw (x.error "CLONE: 含有内部所有权的载荷不能按槽复制")
    if b.ty == .storage then throw (x.error "COPY: Buffer 不能克隆")
    if let .handle .. := b.ty then throw (x.error "COPY: 外部句柄不允许 clone")
    -- 复合值已拆到单个叶子。
    let op := if b.ty.resource then Op.mem (.read b.id) b.label else .get b.id
    return {ty := b.ty, ops := [op]}
  | .var x =>
    if c.local? x then
      let b ← c.lookup x
      if b.ty.resource then return ⟨b.ty,[],some (b.id,x)⟩
      if let .named n := b.ty then
        if (fs.record? n).any (!·.copyable) then
          return ⟨b.ty,[.get b.id],some (b.id,x)⟩
  | _ => pure ()
  let (ty, ops) ← scalar fs c e expected
  return {ty,ops}

private def Prepared.consume (p : Prepared) (c : Context) : Context :=
  match p.source with
  | none => c
  | some src => {c with moved := src :: c.moved}

private def Prepared.heapOp (p : Prepared) (c : Context) (id : Nat) (label : String) : Event × Op :=
  match p.source with
  | some (src,_) =>
    let ev := Event.move src id
    (ev,.mem ev.instr s!"{c.label src} -> {label}")
  | none =>
    let slot := c.freeSlot
    (.alloc id slot 0 .value 0, .fresh id slot label)

-- 有所有权流出或流入的调用在语句边界更新环境。
-- 将结果放入一次性的内部名字，后续复用绑定、替换与返回的规则。
private def callResult (fs : Module) (c : Context) (e : Expr) :
    Check (Context × List Op × Expr) := do
  let .call t args := e | return (c,[],e)
  let some f := directFn? fs c t | return (c,[],e)
  if !f.result.resource && !((c.modes.lookup t.text).getD []).contains .taken then
    return (c,[],e)
  let (ops,inputs) ← arguments c t f args (fun a ty => scalar fs c a (some ty))
  let (out,code,ret) ← invoke c t f ops inputs
  if let some x := ret then return (out,code,.var x)
  let x := {t with text := s!"#val{out.nextId}"}
  let (ctx,id) ← out.bind x f.result
  return (ctx,code ++ [.set id],.var x)

private def returnValue (fs : Module) (c : Context) (t : Token) (e : Expr) (ty : Ty) :
    Check (Context × List Op) := do
  let (ctx,before,rhs) ← callResult fs c e
  if let some id := c.output then
    let p ← prepare fs ctx (some ty) rhs
    requireTy t ty p.ty
    let (ev,op) := p.heapOp ctx id "#ret"
    let out ← (p.consume ctx).advance t ev
    return (out,before ++ p.ops ++ [op,.push 0,.ret])
  let (got,ops) ← scalar fs ctx rhs (some ty)
  requireTy t ty got
  return (ctx,before ++ ops ++ [.ret])

private def handback (c : Context) (t : Token) : Check (List Nat) := do
  let mut keep := []
  for mode in c.params, i in [:c.params.length] do
    if mode.heap then
      let id := i + 1
      -- 按值移入而未移出的资源，由本帧像普通局部一样清理。
      if mode != .taken then
        if (c.state.env id).isNone && (c.restores.lookup id).isNone then
          throw (t.error s!"BALANCE: 出口没有归还形参 {c.label id}")
        keep := id :: keep
  if let some id := c.output then keep := id :: keep
  if c.externalHeap then keep := keep ++ [0]
  return keep

-- 显式返回与 Unit 函数的自然结束都要交还形参，再清理跨出的作用域。
private def lowerReturn (fs : Module) (c : Context) (t : Token) (e : Expr) (result : Ty)
    (frames : List Boundary) : Check (Context × Code) := do
  let (out,ops) ← returnValue fs c t e result
  let keep ← handback out t
  let tail ← exitCode out t frames .returned keep
  -- 返回表达式中的调用也会绑定临时值。后续分支不得复用其逻辑编号。
  return ({c with nextId := out.nextId, numbers := out.numbers}, .seq (.block ops) tail)

private def declareValue (fs : Module) (c : Context) (t : Token) (ann : Option Ty)
    (rhs : Expr) : Check (Context × List Op) := do
  let p ← prepare fs c ann rhs
  if let some want := ann then requireTy t want p.ty
  let (ctx,id) ← (p.consume c).bind t p.ty
  if p.ty.resource then
    let (ev,op) := p.heapOp c id (ctx.label id)
    let out ← ctx.advance t ev
    -- 枚举克隆只复制激活的叶子。其余位置只保留相同的投影形状。
    if let .clone x := rhs then
      let b ← expectOwner c x
      return (out,[.duplicate b.id id c.freeSlot b.label (ctx.label id)])
    return (out,p.ops ++ [op])
  return (ctx,p.ops ++ [.set id])

-- 普通赋值与标准库 replace 共用写回。keep 是接管旧值的新声明。
-- Copy 结构以单个值保存在帧内。字段赋值只重建从字段到根的路径。
private def updateField (fs : Module) (c : Context) (t : Token) (rhs : Expr)
    (ty : Ty) (load : List Op) (keys : List String) : Check (List Op) := do
  match keys with
  | [] =>
    let (got,ops) ← scalar fs c rhs (some ty)
    requireTy t ty got
    return ops
  | key :: rest =>
    let .named name := ty | throw (t.error "FIELD: 需要结构体")
    requireFields fs.privateFields t name
    let some d := fs.record? name | throw (t.error "FIELD: 未知结构体")
    unless d.copyable && d.fields.any (·.1.text == key) do throw (t.error "FIELD: 未知的 Copy 字段")
    let mut ops := #[]
    for (k,a) in d.fields, i in [:d.fields.size] do
      let path := load ++ [.field i]
      let part ← if k.text == key then updateField fs c t rhs a path rest else pure path
      ops := ops ++ part.toArray
    return (ops.push (.pack d.fields.size)).toList
termination_by keys.length

private def replaceValue (fs : Module) (c : Context) (target : Token) (rhs : Expr)
    (keep : Option (Token × Option Ty) := none) : Check (Context × List Op) := do
  let b ← c.lookup target
  let p ← prepare fs c (some b.ty) rhs
  requireTy target b.ty p.ty
  let consumed := p.source.any (·.1 == b.id)
  if consumed && keep.isSome then
    throw (target.error "MOVED: replace 不能同时交还和消费同一所有者")
  let mut ctx := if consumed then c else p.consume c
  let mut old := ctx.nextId
  let mut oldLabel := "#old"
  if let some (name,ann) := keep then
    if let some want := ann then requireTy name want b.ty
    let (bound,id) ← ctx.bind name b.ty
    ctx := bound
    old := id
    oldLabel := ctx.label id
  if !b.ty.resource then
    let save := if keep.isSome then [Op.get b.id, .set old] else []
    return (ctx,p.ops ++ save ++ [.set b.id])
  -- 先构造新对象。即使初值读取目标，也不会过早移走目标。
  let fresh := if keep.isSome || consumed then ctx.nextId else old + 1
  ctx := {ctx with nextId := fresh + 1}
  let (ev,op) := p.heapOp c fresh "#new"
  ctx ← ctx.advance target ev
  let mut ops := p.ops ++ [op]
  if !consumed then
    let save := Event.move b.id old
    ctx ← ctx.advance target save
    ops := ops ++ [.mem save.instr s!"{b.label} -> {oldLabel}"]
  let install := Event.move fresh b.id
  ctx ← ctx.advance target install
  ops := ops ++ [.mem install.instr s!"#new -> {b.label}"]
  if !consumed && keep.isNone then
    let some (st,[.free _]) := ctx.state.unwind [old]
      | throw (target.error "RESOURCE: 无法清理被替换的对象")
    ctx := {ctx with state := st}
    ops := ops ++ release ctx b.ty old oldLabel
  -- 临时名不进入词法环境，后续清理只保留外层名字和显式接管者。
  let owners := if keep.isSome then old :: c.owners else c.owners
  return ({ctx with owners},ops)

def condition (fs : Module) (c : Context) (t : Token) (e : Expr) : Check (List Op) := do
  let (ty, ops) ← scalar fs c e
  requireTy t .bool ty
  return ops

structure Block where
  code : Code
  falls : Bool
  warnings : Array String
  nextId : Nat
  exitState : CheckedState
  numbers : Std.HashSet Nat

instance : Inhabited Block := ⟨⟨.block [],true,#[],1,.start,{}⟩⟩

-- 先创建根，再由 seal 移交子字段。分配失败前，子字段仍由原帧负责。
private def sealCell (fs : Module) (base : Context) (dst : Token) (storage : Option Token)
    (ty : Ty) (fields : List (Token × Ty)) : Check (Context × List Op) := do
  let (size,alignment) ← Expand.ownedLayout fs dst ty
  if size == 0 then throw (dst.error "LAYOUT: 空载荷")
  let mut c := base
  let mut ids := #[]
  for (x,a) in fields do
    let b ← c.lookup x
    requireTy x a b.ty
    ids := ids.push (b.id,a)
    if a.resource then
      -- 先让已移交的名字可重新绑定，实际槽保留到 seal。
      c := {c with moved := (b.id,dst) :: c.moved}
  let (bound,id) ← c.bind dst (.cell ty)
  let (out,ops) ← match storage with
    | none => do
      let slot := bound.freeSlot
      let out ← bound.advance dst (.alloc id slot 0 .value 0)
      pure (out,[Op.push 0,.fresh id slot dst.text])
    | some x => do
      let b ← c.lookup x
      requireTy x .storage b.ty
      let out ← bound.advance dst (.move b.id id)
      pure ({out with moved := (b.id,dst) :: out.moved},
        [Op.mem (.read b.id) b.label,.push 0,.storage (.initialize b.id size alignment),
          .mem (.write b.id 0) b.label,.mem (.move b.id id) s!"{b.label} -> {dst.text}"])
  let mut state := out.state
  for (x,_) in fields, (field,a) in ids do
    if a.resource then
      let some (st,[.free _]) := state.unwind [field]
        | throw (x.error "RESOURCE: 字段不能移入 Owned")
      state := st
  return ({out with state},ops ++ [.seal id ids.toList])

-- 解构先交回全部字段，再清理已经搬空的外壳。
private def openCell (fs : Module) (base : Context) (src : Token) (ty : Ty)
    (fields : List (Token × Ty)) : Check (Context × List Op) := do
  let parent ← expectOwner base src
  requireTy src (.cell ty) parent.ty
  discard (Expand.ownedLayout fs src ty)
  let mut c := base
  let mut ids := #[]
  let mut slots : Array Nat := #[]
  for (k,a) in fields do
    let (bound,id) ← c.bind k a
    c := bound
    ids := ids.push (id,a)
    if a.resource then
      let slot := c.freeSlot
      c ← c.advance k (.alloc id slot 0 .value 0)
      slots := slots.push slot
  let some (st,[.free id]) := c.state.unwind [parent.id]
    | throw (src.error "RESOURCE: 无法解构 Owned")
  let out := {c with state := st, moved := (id,src) :: c.moved}
  return (out,[.openCell id ids.toList slots.toList,.mem (.free id) parent.label])

-- 编译期已经选定元素类型。插入/取出资源沿用 seal/open 的端口契约。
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
  if a.payload?.isSome then return ← cellLayout fs t (.integer .usize)
  let layout ← cellLayout fs t a
  let signed := a.intKind?.any fun kind => (fs.target.range kind).lo < 0
  return {layout with elements := .scalar signed}

private def elementWrite (fs : Module) (c : Context) (k x y : Token) :
    Check (Context × List Op) := do
  let b ← c.lookup x
  let a ← c.lookup y
  requireTy x .storage b.ty
  let read := Op.mem (.read b.id) b.label
  let write := Op.mem (.write b.id 0) b.label
  if k.text == "#element_relocate" then
    requireTy y .storage a.ty
    if b.id == a.id then throw (k.error "ALIAS: 不能迁入原缓冲区")
    return (c,[read,.mem (.read a.id) a.label,.elements (.relocate b.id a.id) {size := 1, alignment := 1},
      .mem (.write a.id 0) a.label,write])
  let w ← elementLayout fs k a.ty
  let ops := [read,Op.elements (.append b.id a.id a.ty) w,write]
  if !a.ty.resource then return (c,ops)
  let some (st,[.free id]) := c.state.unwind [a.id]
    | throw (y.error "RESOURCE: 无法移入缓冲区")
  return ({c with state := st, moved := (id,y) :: c.moved},ops)

private def elementRead (fs : Module) (c : Context) (t : Token) (ann : Option Ty)
    (args : Array Expr) : Check (Context × List Op) := do
  let some ty := ann | throw (t.error "TYPE: 需要元素类型")
  let .var x :: rest := args.toList | throw (t.error "TYPE: 需要缓冲区")
  let b ← c.lookup x
  requireTy x .storage b.ty
  let w ← elementLayout fs t ty
  let (bound,id) ← c.bind t ty
  let read := Op.mem (.read b.id) b.label
  if let [.var i] := rest then
    if ty.resource then throw (t.error "COPY: vec.get 不能复制 Owned，请用 vec.pop 移出")
    let index ← c.lookup i
    requireTy i (.integer .usize) index.ty
    return (bound,[read,.elements (.get b.id id index.id) w,.drop])
  let slot := if ty.resource then bound.freeSlot else 0
  let ops := [read,Op.elements (.take b.id id ty slot) w,.mem (.write b.id 0) b.label]
  if !ty.resource then return (bound,ops)
  return (← bound.advance t (.alloc id slot 0 .value 0),ops)

-- 只记录本地分配需求。接收资源本身不要求新增分配能力。
partial def usesHeap (stmts : Array Stmt) : Bool := stmts.any fun
  | .seal _ none .. | .attempt .. | .vacant .. => true
  | .bind _ _ (.alloc ..) | .assign _ (.alloc ..) | .ret _ (.alloc ..) => true
  | .bind _ _ (.call _ #[_,.alloc ..]) => true
  | .scope t body => t.text != "#type_of" && usesHeap body
  | .loop _ _ body => usesHeap body
  | .branch _ _ a b => usesHeap a || usesHeap b
  | _ => false

-- 没有资源形参的调用者也可能从工厂取得第一个堆对象。
private partial def receivesHeap (fs : Module) (xs : Array Stmt) : Bool := xs.any fun
  | .scatter .. => true
  | .bind _ _ (.call t _) | .discard _ (.call t _) | .assign _ (.call t _) =>
    fs.funcs.any fun f => f.name.text == t.text && f.result.resource
  | .branch _ _ a b | .attempt _ _ _ a b => receivesHeap fs a || receivesHeap fs b
  | .scope t body => t.text != "#type_of" && receivesHeap fs body
  | .loop _ _ body => receivesHeap fs body
  | _ => false

-- 退出点直接携带清理。没有正常出口的子块不再接入后段。
private partial def lowerBlock (fs : Module) (result : Ty) (base : Context) (pos : Token)
    (stmts : Array Stmt) (parents : List Boundary := []) (isLoop := false)
    (pending : Option (Token × Ty × Option Nat) := none) : Check Block := do
  let isRoot := parents.isEmpty
  let frames := ⟨base,isLoop⟩ :: parents
  let mut c := if isRoot then base else {base with scopeStart := base.nextId}
  let mut warnings := #[]
  let mut pieces : Array Code := #[]
  let mut falls := true
  if isRoot && (c.externalHeap || usesHeap stmts || receivesHeap fs stmts) then
    let root := Event.root 0 0 0 .allocator
    c ← c.advance pos root
    if c.externalHeap then
      let mut ports := #[Op.port root.instr]
      for mode in c.params, i in [:c.params.length] do
        if mode.heap then
          let ev := Event.alloc (i+1) c.freeSlot 0 .value 0
          c ← c.advance pos ev
          ports := ports.push (.port ev.instr)
      pieces := pieces.push (.block ports.toList)
    else
      pieces := pieces.push (.block [.push 0, .mem root.instr "heap"])
  if let some (t,ty,parent) := pending then
    let (ctx,id) ← c.bind t ty
    let slot := c.freeSlot
    let ev := Event.alloc id slot 0 .value 0
    c ← ctx.advance t ev
    let links := parent.toList.map fun a => Op.storage (.child id a)
    pieces := pieces.push (.block (.fresh id slot (c.label id) :: links))
  for stmt in stmts do
    if !falls then throw (pos.error "UNREACHABLE: 跳转后仍有语句")
    let op ← match stmt with
      | .seal dst storage ty fields => do
        let (out,ops) ← sealCell fs c dst storage ty fields
        c := out
        pure (.block ops)
      | .openCell src ty fields => do
        let (out,ops) ← openCell fs c src ty fields
        c := out
        pure (.block ops)
      | .scatter t args fields fill => do
        let f ← findFn fs t
        let (ops,inputs) ← arguments c t f args (fun arg ty => scalar fs c arg (some ty))
        for x in fill do discard (expectOwned c x)
        let (out,pre,_) ← invoke c t f ops inputs (some fields)
        c := out
        let mut code := pre
        -- 同条语句将补齐这些位置。仅给刚移出的目标保留位置，不创建对象。
        for x in fill do
          let some b := c.vars.find? (·.token.text == x.text) | throw (x.error "RESULT: 缺少目标")
          if (c.moved.lookup b.id).isSome then
            let slot := c.freeSlot
            c ← c.advance x (.alloc b.id slot 0 .value 0)
            c := {c with moved := c.moved.filter (·.1 != b.id)}
            code := code ++ [.vacant b.id slot]
        pure (Control.block code)
      | .gather t fields => do
        let mut keep ← handback c t
        let mut ids := #[]
        for (x,ty) in fields do
          let b ← c.lookup x
          requireTy x ty b.ty
          if ty.resource then keep := b.id :: keep
          ids := ids.push (b.id,ty)
        let tail ← exitCode c t frames .returned keep
        falls := false
        pure (.seq (.block [.gather ids.toList,.push 0,.ret]) tail)
      | .unpack t .. | .cases t .. | .bindMatch {site := t, ..} .. =>
        throw (t.error "内部错误：复合语句尚未展开")
      | .mark x take => do
        let b ← c.lookup x
        if take then c := {c with moved := (b.id,x) :: c.moved}
        pure (.block [])
      | .vacant x ty => do
        let (bound,id) ← c.bind x ty
        if ty.resource then
          let slot := c.freeSlot
          c ← bound.advance x (.alloc id slot 0 .value 0)
          pure (.block [.vacant id slot])
        else
          -- 未激活的普通值只随整包搬运，没有可访问的字段。
          c := bound
          pure (.block [.pack 0, .set id])
      | .inactive names => do
        let ids ← names.mapM fun x => do return (← c.lookup x).id
        pure (.block [.inactive ids])
      | .ports xs resume => do
        let mut ops := #[]
        for x in xs do
          if resume then
            let some b := c.vars.find? (·.token.text == x.text)
              | throw (x.error "MATCH: 缺少移交字段")
            unless (c.moved.lookup b.id).isSome do throw (x.error "MATCH: 重复接管")
            let ev := Event.alloc b.id c.freeSlot 0 .value 0
            c ← c.advance x ev
            c := {c with moved := c.moved.filter (·.1 != b.id)}
            ops := ops.push (Op.port ev.instr)
          else
            let b ← expectOwner c x
            let some (out,[.free id]) := c.state.unwind [b.id]
              | throw (x.error "MATCH: 无法移交载荷")
            c := {c with state := out, moved := (id,x) :: c.moved}
            ops := ops.push (.port (.free id))
        pure (.block ops.toList)
      | .discard t e => do
        if let .call k #[.var x,.var i,.num _ stride,.num _ align] := e then
          if k.text == "#element_swap_last" then
            let b ← c.lookup x
            let index ← c.lookup i
            requireTy x .storage b.ty
            requireTy i (.integer .usize) index.ty
            let w : CellLayout := {size := stride.toNat, alignment := align.toNat}
            pieces := pieces.push (.block [.mem (.read b.id) b.label,
              .elements (.swapLast b.id index.id) w,.mem (.write b.id 0) b.label])
            continue
        if let .call k #[.var x,.var i,.var y] := e then
          if k.text == "#element_set" then
            let b ← c.lookup x
            let index ← c.lookup i
            let item ← c.lookup y
            requireTy x .storage b.ty
            requireTy i (.integer .usize) index.ty
            if item.ty.resource then throw (k.error "COPY: vec.set 只能覆写 Copy 元素")
            let w ← elementLayout fs k item.ty
            pieces := pieces.push (.block [.mem (.read b.id) b.label,
              .elements (.set b.id index.id item.id) w,.mem (.write b.id 0) b.label])
            continue
        if let .call k #[.var x,.var y] := e then
          if k.text == "#element_append" || k.text == "#element_relocate" then
            let (out,ops) ← elementWrite fs c k x y
            c := out
            pieces := pieces.push (.block ops)
            continue
        let .call .. := e | throw (t.error "STMT: 这里只能丢弃调用结果")
        let (ctx,pre,rhs) ← callResult fs c e
        c := ctx
        if let .var x := rhs then
          let b ← c.lookup x
          if b.ty.resource then
            let some (out,ops) := c.state.unwind [b.id]
              | throw (t.error "SCOPE: 无法清理调用结果")
            let .block frees ← releaseCode c ops | throw (t.error "内部清理错误")
            c := {c with state := out}
            pure (Control.block (pre ++ frees))
          else
            if let .arrow .. := b.ty then throw (t.error "ARITY: 不完整的调用")
            pure (.block pre)
        else
          let (ty,ops) ← scalar fs c rhs
          if let .arrow .. := ty then throw (t.error "ARITY: 不完整的调用")
          pure (Control.block (ops ++ [.drop]))
      | .attempt t init x yes no => do
        let (ty,ops,parent) ←
          if let some (size,alignment) := init.storageRequest? then do
            let ops ← layoutArgs fs c t size alignment
            let ops := ops ++ [.storage .request]
            if let .call _ #[backing,_,_] := init then
              let .var name := backing | throw (t.error "ARENA: 需要独占存储")
              let b ← c.lookup name
              requireTy name .storage b.ty
              pure (Ty.storage,ops ++ [.mem (.read b.id) b.label,.storage .reserve,
                .mem (.write b.id 0) b.label],some b.id)
            else pure (Ty.storage,ops ++ [.available],none)
          else do
            let p ← prepare fs c none (.alloc t init)
            pure (p.ty,p.ops ++ [.available],none)
        let a ← lowerBlock fs result c t yes frames false (some (x,ty,parent))
        let b ← lowerBlock fs result {c with nextId := a.nextId, numbers := a.numbers} t no frames
        warnings := warnings ++ a.warnings ++ b.warnings
        c := {c with nextId := b.nextId, numbers := b.numbers}
        falls := a.falls || b.falls
        pure (.seq (.block ops) (.branch a.code (.seq (.block [.drop]) b.code)))
      | .bind t ann expr => do
        if pos.text == "#type_of" && t.text == "#query" then
          if let .var x := expr then
            if c.local? x then
              requireTy x (ann.getD .unit) (← c.lookup x).ty
              continue
        if let .call k args := expr then
          if k.text == "#element_take" || k.text == "#element_get" then
            let (out,ops) ← elementRead fs c t ann args
            c := out
            pieces := pieces.push (.block ops)
            continue
        let restore ← if c.captureNames.contains t.text then do
            let .var home := expr | throw (t.error "CAPTURE: 写回目标必须是绑定")
            let b ← c.lookup home
            if c.readOnly.contains b.id then throw (home.error "ACCESS: 不能独占捕获 ref 参数")
            pure (some (b.id,c.nextId))
          else pure none
        let (prepared,pre,rhs) ← callResult fs c expr
        c := prepared
        let (ctx,ops) ← match rhs.exchange? (primitiveCall fs c) with
          | some (target,arg) => replaceValue fs c target arg (some (t,ann))
          | none => declareValue fs c t ann rhs
        if let .var x := rhs then
          if x.text == t.text && (c.vars.find? (·.token.text == x.text)).any (·.id ≥ c.scopeStart) then
            warnings := warnings.push (t.error s!"warning SELF_MOVE: {t.text} 同名移交")
        c := {ctx with restores := restore.toList ++ ctx.restores}
        pure (.block (pre ++ ops))
      | .assign t e => do
        if !c.local? t then
          if let root :: key :: rest := t.text.splitOn "." then
            let dst ← c.lookup {t with text := root}
            let (ctx,pre,rhs) ← callResult fs c e
            let ops ← updateField fs ctx t rhs dst.ty [.get dst.id] (key :: rest)
            c := ctx
            pieces := pieces.push (.block (pre ++ ops ++ [.set dst.id]))
            continue
        let dst ← c.lookup t
        let (ctx,pre,rhs) ← callResult fs c e
        if (ctx.moved.lookup dst.id).isSome then
          -- 右侧刚移交了目标。只允许本条赋值用调用结果填回原绑定。
          let .var x := rhs | throw (t.error "MOVED: 缺少写回结果")
          let src ← expectOwner ctx x
          requireTy t dst.ty src.ty
          let ev := Event.move src.id dst.id
          c ← ctx.advance t ev
          c := {c with moved := c.moved.filter (·.1 != dst.id)}
          pure (.block (pre ++ [.mem ev.instr s!"{src.label} -> {dst.label}"]))
        else
          let (out,ops) ← replaceValue fs ctx t rhs
          if let .var x := e then
            if x.text == t.text then
              warnings := warnings.push (t.error s!"warning SELF_ASSIGN: {t.text} 自赋值")
          c := out
          pure (.block (pre ++ ops))
      | .write t e => do
        let b ← expectOwned c t
        let want := b.ty.payload?.getD .i32
        let (ty,ops) ← scalar fs c e (some want)
        requireTy t want ty
        let l ← cellLayout fs t want
        pure (.block (ops ++ packOps l ++ [.mem (.write b.id 0) b.label]))
      | .ret t e => do
        let (out,code) ← lowerReturn fs c t e result frames
        c := out
        falls := false
        pure code
      | .jump t => do
        let dest := if t.text == "break" then Exit.stop else Exit.again
        let tail ← exitCode c t frames dest
        falls := false
        pure tail
      | .scope t body => do
        if t.text == "#type_of" then
          -- 在当前可见绑定的快照上核对表达式，丢弃全部指令和移交。
          let probe ← if (c.state.env 0).isSome then pure c else c.advance t (.root 0 0 0 .allocator)
          let _ ← lowerBlock fs result probe t body frames
          continue
        let b ← lowerBlock fs result c t body frames
        warnings := warnings ++ b.warnings
        c := {c with state := b.exitState, nextId := b.nextId, numbers := b.numbers}
        falls := b.falls
        pure b.code
      | .branch t e yes no => do
        let test ← condition fs c t e
        let a ← lowerBlock fs result c t yes frames
        let b ← lowerBlock fs result {c with nextId := a.nextId, numbers := a.numbers} t no frames
        warnings := warnings ++ a.warnings ++ b.warnings
        c := {c with nextId := b.nextId, numbers := b.numbers}
        falls := a.falls || b.falls
        pure (.seq (.block test) (.branch a.code b.code))
      | .loop t e body => do
        let test ← condition fs c t e
        let b ← lowerBlock fs result c t body frames true
        warnings := warnings ++ b.warnings
        c := {c with nextId := b.nextId, numbers := b.numbers}
        pure (.loop test b.code)
    pieces := pieces.push op
  if pos.text == "#type_of" then
    unless pieces.all (·.allOps (respects base.params base.readOnly)) do
      throw (pos.error "ACCESS: type_of 中的表达式超出形参权限")
    return ⟨.block [],true,#[],base.nextId,base.state,base.numbers⟩
  -- 内层块会回到外层继续执行。只有函数体的可达末尾隐含 return ()。
  if isRoot && falls && result == .unit then
    let (out,code) ← lowerReturn fs c pos .unit result frames
    c := out
    pieces := pieces.push code
    falls := false
  let (exitState,tail) ← if falls then closeScopes c pos frames none
    else pure (c.state, pieces.back!)
  if !falls then pieces := pieces.pop
  let code := pieces.foldr (fun op rest => .seq op rest) tail
  return ⟨code,falls,warnings,c.nextId,exitState,c.numbers⟩

-- 从声明构建整槽交接。未绑定模拟实现也能检查，但执行必须在 host 处停止。
private def externalCode (fs : Module) (f : Func) (s : External) : Check Procedure := do
  let mut ops := #[Op.host s none]
  let arity := f.params.size
  let out := arity + 1
  let output := if f.result.resource then some out else none
  if f.resource then ops := ops.push (.port (.create 0 0 0))
  for mode in s.modes, k in [:arity] do
    if mode.heap then ops := ops.push (.port (.create (k+1) (k+1) 0))
  let label := s.symbol
  let action : List Op ← match s.model with
    | "spawn" => do
      let input := arity
      let run := if arity == 2 then [Op.get 1,.mem (.read input) label,.apply f.name 1]
                 else [Op.mem (.read input) label]
      let produce := if s.depends.isSome then [Op.acquire out out label]
                     else [Op.mem (.write input 0) label,.mem (.move input out) label]
      pure (run ++ produce ++ [.launch out s.depends,.push 0])
    | "result" => pure [.mem (.read 1) label,.mem (.free 1) label]
    | "available" => pure [.available]
    | "const" => pure [.push s.value]
    | "add" => pure [.get 1,.get 2,.binary f.name .add (fs.target.range .i32)]
    | "open" => pure [.push s.value,.acquire out out label,.push 0]
    | "read" => pure [.mem (.read 1) label]
    | "write" => pure [.get 2,.mem (.write 1 0) label,.push 0]
    | "identity" | "register" =>
      if output.isSome then pure [.mem (.move 1 out) label,.push 0] else pure [.get 1]
    | "release" | "unregister" | "consume" => pure [.mem (.free 1) label,.push 0]
    | "" => do
      let mut xs := #[]
      for mode in s.modes, k in [:arity] do
        match mode with
        | .shared => xs := xs.push (Op.port (.read (k+1)))
        | .owned => xs := xs.push (.port (.write (k+1) 0))
        | .taken => xs := xs.push (.port (.free (k+1)))
        | _ => pure ()
      if output.isSome then xs := xs.push (.port (.create out out 0))
      pure (xs.push (.push 0)).toList
    | _ => throw (f.name.error "FFI: 未识别的模拟契约")
  ops := (ops ++ action.toArray).push .ret
  if output.isSome then ops := ops.push (.port (.free out))
  for mode in s.modes, k in [:arity] do
    if mode.heap && mode != .taken then ops := ops.push (.port (.free (k+1)))
  if f.resource then ops := ops.push (.port (.free 0))
  let code : Code := .seq (.block ops.toList) (.exit .returned)
  unless code.allOps (respects s.modes []) do
    throw (f.name.error "FFI: 模拟操作违反形参契约")
  return ⟨s.symbol,arity,[],s.modes,output,code,#[],[],{}⟩

private def lowerProcedure (fs : Module) (modes : Modes) (f : Func) : Check Procedure := do
  let fs := {fs with privateFields := fs.hiddenFields f}
  if let some key := TypedTask.start? f.name.text then
    let g ← findFn fs {f.name with text := key}
    let p ← TypedTask.start f g ((modes.lookup f.name.text).getD []) ((modes.lookup key).getD [])
    unless p.code.allOps (respects p.modes []) do throw (f.name.error "TASK_MODE: 超出工作函数权限")
    return p
  if (TypedTask.result? f.name.text).isSome then
    return TypedTask.takeResult f
  if let some s := f.ffi then
    if !s.callback then return ← externalCode fs f s
  if f.outputs.isNone && !f.result.resource then checkPlain fs f.name f.result
  let params := (modes.lookup f.name.text).getD []
  let closers := fs.handles.toList.filterMap fun h => do
    let g ← fs.funcs.find? (·.name.text == h.release.text)
    return (h.release.text,← g.ffi)
  let readonly := f.params.toList.zipIdx.filterMap fun ((x,_),i) =>
    if f.intents.lookup x.text == some .readOnly then some (i+1) else none
  let mut base : Context := {modes,params,closers,library := f.library,releases := f.releases,externalHeap := f.resource,
                              captureNames := f.restores,readOnly := readonly}
  for (arg,t) in f.params do
    if !t.resource then checkPlain fs arg t
    base := (← base.bind arg t).1
  if f.result.resource then
    base := {base with output := some base.nextId, nextId := base.nextId + 1}
  let b ← lowerBlock fs f.result base f.name f.body
  if b.falls then throw (f.name.error "RETURN: 存在缺少返回值的路径")
  unless b.code.allOps (respects params readonly) do
    throw (f.name.error "ACCESS: 函数体超出声明的形参权限")
  let mut code := b.code
  if let some s := f.ffi then
    if params.contains .taken || (s.model == "concurrent" && params.any Passing.exclusive) then
      throw (f.name.error "CALLBACK: 重复回调不能消费环境，并发回调只允许共享访问")
    code := .seq (.block [.host s none]) code
  return Procedure.mk f.name.text f.params.size f.widths params base.output code b.warnings []
    ⟨b.numbers, (f.result.byteWidth? fs.target).isSome⟩

-- 与普通表达式共用名字解析、整数宽度和调用类型检查。旧值有独立的逻辑位置。
private partial def logicalExpr (post : Bool) : Expr → Check Expr
  | .call t args => do
    if t.text == "old" then
      let #[.var x] := args | throw (t.error "LIR: old 需要形参名")
      unless post do throw (t.error "LIR: old 只能在出口使用")
      return .var {x with text := "#old." ++ x.text}
    return .call t (← args.mapM (logicalExpr post))
  | .binary t a b => return .binary t (← logicalExpr post a) (← logicalExpr post b)
  | .num t n => pure (.num t n)
  | .bool t v => pure (.bool t v)
  | .var x => pure (.var x)
  | _ => throw "LIR: 契约只支持整数和 Bool"

private def lowerClause (fs : Module) (modes : Modes) (f : Func) (cl : Clause)
    (post : Bool) : Check (List Op) := do
  let fs := {fs with privateFields := fs.hiddenFields f}
  let mut c : Context := {modes}
  for (x,a) in f.params do c := (← c.bind x a).1
  let t := cl.keyword
  if post then
    c := (← c.bind {t with text := "out"} f.result).1
    for (x,a) in f.params do c := (← c.bind {x with text := "#old." ++ x.text} a).1
  condition fs c t (← logicalExpr post cl.expr)

-- 为最终过程生成证明。包括插入的清理、回调前缀和分配器依赖引起的重排。
-- 证明属于 Prop，执行时不保留另一套计划或检查表。
structure CheckedProcedures where
  items : Array Procedure
  projected : ∀ p ∈ items, p.code.project.check = true
  handoffs : ∀ p ∈ items, p.code.allOps Op.hintsFit = true

def checkProcedures (ps : Array Procedure) : Check CheckedProcedures := do
  if h : ps.all (fun p => p.code.project.check) then
    if ports : ps.all (fun p => p.code.allOps Op.hintsFit) then
      return ⟨ps,Array.all_eq_true_iff_forall_mem.mp h,Array.all_eq_true_iff_forall_mem.mp ports⟩
    let name := (ps.find? (fun p => !p.code.allOps Op.hintsFit)).map (·.name) |>.getD "?"
    throw s!"E: {name} 的交接槽号与资源列不匹配"
  let name := (ps.find? (fun p => !p.code.project.check)).map (·.name) |>.getD "?"
  throw s!"E: {name} 的最终资源投影未通过检查"

-- 保留每个 Token 的文件、行列，避免把原位置的诊断和运行时检查带到新源码中。
deriving instance BEq for WordSize, IntTarget, Token, Expr, MatchBinding, Stmt, Handle, External, Clause,
  ReleasePlan, Func, RecordDef, EnumDef, Interface, Implementation, Module

/-- 只保存上一轮展开后的函数体和未经分配、借用处理的过程。 -/
structure LowerCache where
  private mk ::
  private context : Module
  private modes : Modes
  private entries : Array (Array Stmt × Procedure)

def LowerCache.empty : LowerCache := ⟨{},[],#[]⟩

instance : Inhabited LowerCache := ⟨.empty⟩

private def compileCore (fs : Module) (entry : Bool) (cache : Option LowerCache) :
    Check (CheckedProcedures × LIR.Specs × LowerCache × Nat × Nat) := do
  -- 直接从 Parse.program 进入时也必须核验清理函数和交接契约。
  let fs ← Foreign.prepare fs
  let mut out := #[]
  validateRecords fs
  TypedTask.validate fs
  for f in fs.funcs do checkResolved f.name f.signature
  let (fs,parentTickets) ← Parent.run fs
  let fs ← Expand.run fs parentTickets
  let modes := Modes.infer fs
  -- lowerProcedure 只读取当前函数的函数体。其他声明按原顺序保留，包括
  -- 特化、布局、模块可见性和 FFI 契约。普通编译不构造缓存键或保存过程。
  let context := if cache.isSome then
      {fs with funcs := fs.funcs.map fun f => {f with body := #[]}}
    else fs
  let previous := match cache with
    | some c => if c.modes == modes && c.context == context then c.entries else #[]
    | none => #[]
  let mut reused := 0
  let hidden := fs.funcs.toList.filterMap fun f =>
    if f.libraryPrivate then f.library.map (f.name.text,·) else none
  for f in fs.funcs do
    if out.any (fun (p : Procedure) => p.name == f.name.text) then
      throw (f.name.error "DUPLICATE: 函数重名")
    if fs.libraries.contains "platform.bytes" then ByteView.validate f
    let hit := previous[out.size]?.filter (fun (body,_) => body == f.body)
    if hit.isSome then reused := reused + 1
    let lowered : Check Procedure := match hit with
      | some (_,p) => .ok p
      | none => lowerProcedure fs modes f
    match lowered with
    | .ok p =>
      -- 外部视图的端口必须原样交还。禁止临时移出再补位，以及借闭包、聚合或调用转移。
      for (_,ty) in f.params, id in [1:f.params.size+1] do
        if ty != ByteView.ty then continue
        unless p.code.allOps (fun op => match op with
          | .mem (.move a b) _ => a != id && b != id
          | .mem (.free a) _ | .mem (.write a _) _ | .duplicate a .. => a != id
          | .seal _ fields | .gather fields => !fields.any (·.1 == id)
          | .invoke _ args .. => !args.any (fun (mode,x) => x == id && mode == .taken)
          | .elements (.append _ x _) _ => x != id
          | _ => true) do throw (f.name.error "BYTE_VIEW: 临时借用不可移交、复制或替换")
      for (name,lib) in hidden do
        if f.library == some lib then continue
        unless p.code.allOps (fun op => match op with
          | .invoke t .. => t.text != name
          | .function n _ | .worker _ n => n != name
          | _ => true) do
          throw (f.name.error s!"PRIVATE: {name} 是 std.{lib} 的内部函数")
      out := out.push p
    | .error err =>
      let some t := f.instantiatedAt | throw err
      throw (err ++ s!"\n  {t.location}: 实例化 {f.name.text}")
  let next := if cache.isSome then
      LowerCache.mk context modes (Array.zipWith (fun f p => (f.body,p)) fs.funcs out)
    else LowerCache.empty
  out ← Allocation.check out
  out ← Loans.check fs out
  let checked ← checkProcedures out
  let specs ← LIR.collect fs out (lowerClause fs modes)
  LIR.check specs out
  if entry then
    let main ← findFn fs ⟨"main",1,1,"",false⟩
    unless main.widths.isEmpty && main.params.isEmpty && main.result == .i32 do
      throw (main.name.error "入口应为 fn main = () -> i32")
  return (checked,specs,next,reused,fs.funcs.size - reused)

def compileChecked (fs : Module) (entry := true) : Check (CheckedProcedures × LIR.Specs) := do
  let (checked,specs,_,_,_) ← compileCore fs entry none
  return (checked,specs)

/-- 复用相同上下文中的单个过程，仍完整检查组装结果。只在成功时返回新缓存、
    复用数和重新降级数。宿主授权由调用方按本次请求另行检查。 -/
def compileCached (fs : Module) (entry : Bool) (cache : LowerCache) :
    Check (CheckedProcedures × LIR.Specs × LowerCache × Nat × Nat) :=
  compileCore fs entry (some cache)

def compileWithLogic (fs : Module) (entry := true) : Check (Array Procedure × LIR.Specs) := do
  let (checked,specs) ← compileChecked fs entry
  return (checked.items,specs)

-- 只有逻辑义务全部通过才擦除摘要。执行器只接收普通过程。
def compile (fs : Module) (entry := true) : Check (Array Procedure) := do
  return (← compileWithLogic fs entry).1

end Accord
