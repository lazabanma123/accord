import Accord.IR.Lower.Expr
import Accord.IR.Lower.Cleanup
import Accord.IR.Lower.Storage
import Accord.IR.Lower.Loan

/-! 先在原环境求值，再绑定、替换或交回结果。语句产生的指令只在此处组合一次。 -/
namespace Accord.Lower
open SHITalgebra
open Owner.Creation (Event)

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
      unless value matches .var .. | .num .. | .byte .. | .real .. | .bool .. do throw (t.error "TYPE: 初值请先单独绑定")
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
    let ops ← if b.ty.resource then c.readOps x b else pure [.get b.id]
    return {ty := b.ty, ops}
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

-- 显式返回与 Unit 函数的自然结束都要交还形参，再清理跨出的作用域。
def lowerReturn (fs : Module) (c : Context) (t : Token) (e : Expr) (result : Ty)
    (frames : List ScopeFrame) : Check (Context × Code) := do
  let (out,ops) ← returnValue fs c t e result
  checkLoanOps c t ops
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
      if (← c.viewPath x).isEmpty then
        return (out,[.duplicate b.id id c.freeSlot b.label (ctx.label id)])
    return (out,p.ops ++ [op])
  return (ctx,p.ops ++ [.set id])

-- Copy 结构以单个值保存在帧内。先计算可能改动目标的右值，再读取兄弟字段。
-- 若指令不会写入根绑定，则保留原地拼装，不为普通赋值增加临时槽。
private def updateField (fs : Module) (c : Context) (t : Token) (rhs : Expr)
    (root : Nat) (ty : Ty) (load : List Op) (keys : List String) :
    Check (Context × List Op × List Op) := do
  match keys with
  | [] =>
    let (got,ops) ← scalar fs c rhs (some ty)
    requireTy t ty got
    if ops.all (respects [] [root]) then return (c,[],ops)
    let (out,id) ← c.bind {t with text := s!"#fieldRhs{c.nextId}"} ty
    return (out,ops ++ [.set id],[.get id])
  | key :: rest =>
    let .named name := ty | throw (t.error "FIELD: 需要结构体")
    requireFields fs.privateFields t name
    let some d := fs.record? name | throw (t.error "FIELD: 未知结构体")
    let some index := d.fields.findIdx? (·.1.text == key) | throw (t.error "FIELD: 未知的 Copy 字段")
    unless d.copyable do throw (t.error "FIELD: 需要 Copy 结构体")
    let (out,pre,value) ← updateField fs c t rhs root d.fields[index]!.2 (load ++ [.field index]) rest
    let mut ops := #[]
    for i in [:d.fields.size] do
      let part := if i == index then value else load ++ [.field i]
      ops := ops ++ part.toArray
    return (out,pre,(ops.push (.pack d.fields.size)).toList)
termination_by keys.length

-- 赋值和 replace 共用写回。提供 keep 时，旧值由新声明接管。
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

-- 内联字段由包含它的 Copy 值保护。借用数组字段的某一格时先登记
-- 整个字段的归还，退出时就会先还元素、再依次重建外层记录。
private def borrowField (fs : Module) (c : Context) (t root key : Token)
    (mode : Intent) (ann : Option Ty) : Check (Context × List Op) := do
  let b ← c.lookup root
  let (ty,ops) ← scalar fs c (.field root key)
  if let some want := ann then requireTy t want ty
  let exclusive := mode == .writeback
  let locked ← lockHost c root exclusive
  let (out,id) ← locked.bind t ty
  let mut out := protectSlot out id exclusive
  if exclusive then
    let (_,_,save) ← updateField fs out t (.var t) b.id b.ty [.get b.id] (key.text.splitOn ".")
    let action : SlotReturn := ⟨id,save ++ [.set b.id],[],false⟩
    out := {out with slotReturns := action :: out.slotReturns}
  return (out,ops ++ [.set id])

def lowerBind (fs : Module) (c : Context) (t : Token) (ann : Option Ty) (expr : Expr) :
    Check (Context × List Op × Option String) := do
  if let .call k args := expr then
    if k.text == "#view" then
      let some ty := ann | throw (k.error "LOAN: 缺少子路径类型")
      let #[.var src,.var i,.num _ j] := args | throw (k.error "LOAN: 无效的子路径")
      let (out,ops) ← bindView c t ty src i j
      return (out,ops,none)
    if let some mode := k.loan? then
      let some ty := ann | throw (t.error "LOAN: 借用需要显式类型")
      -- 仅编译器产生的字段路径使用定义点已核对的权限，其他操作仍属调用者。
      let fieldScope := if k.replaysPath then {fs with privateFields := []} else fs
      match args with
      | #[.var src] => return (← bindLoan c t ty mode src,[],none)
      | #[.field root key] =>
        let (out,ops) ← borrowField fieldScope c t root key mode (some ty)
        return (out,ops,none)
      | #[.field root key,.var i] =>
        let temp := {t with text := s!"#arrayField{c.nextId}"}
        let (ctx,pre) ← borrowField fieldScope c temp root key mode none
        let (out,ops) ← bindIndex fs ctx t ty mode temp i none
        return (out,pre ++ ops,none)
      | #[.var src,.var i] =>
        let (out,ops) ← bindIndex fs c t ty mode src i none
        return (out,ops,none)
      | #[.var src,.var i,.var len] =>
        let (out,ops) ← bindIndex fs c t ty mode src i (some len) (k.text == "#mutBox")
        return (out,ops,none)
      | _ => throw (t.error "LOAN: 需要局部变量或独立字段")
    if k.text == "#element_take" || k.text == "#element_get" then
      let (out,ops) ← elementRead fs c t ann (k.text == "#element_take") args
      return (out,ops,none)
  let restore ← if c.captureNames.contains t.text then do
      let .var home := expr | throw (t.error "CAPTURE: 写回目标必须是绑定")
      let b ← c.lookup home
      if c.loans.any (·.root == b.id) then throw (home.error "CAPTURE_REF: 局部借用不能由闭包持有")
      if c.readOnly.contains b.id then throw (home.error "ACCESS: 不能独占捕获 ref 参数")
      pure (some (b.id,c.nextId))
    else pure none
  let (prepared,pre,rhs) ← callResult fs c expr
  let (ctx,ops) ← match rhs.exchange? (primitiveCall fs prepared) with
    | some (target,arg) => replaceValue fs prepared target arg (some (t,ann))
    | none => declareValue fs prepared t ann rhs
  let warning : Option String := do
    let .var x := rhs | none
    guard (x.text == t.text)
    guard ((prepared.vars.find? (·.token.text == x.text)).any (·.id ≥ prepared.scopeStart))
    some (t.error s!"warning SELF_MOVE: {t.text} 同名移交")
  return ({ctx with restores := restore.toList ++ ctx.restores},pre ++ ops,warning)

-- 展开的字段槽有唯一前缀和可读标签（如 #3.item.Ok）。标签中的点属于绑定名。
private def fieldTarget (c : Context) (t : Token) : Option (Token × List String) := do
  if t.text.startsWith "#" then
    let b ← c.vars.find? (fun b => t.text.startsWith (b.token.text ++ "."))
    return ({t with text := b.token.text}, (t.text.drop (b.token.text.length + 1)).toString.splitOn ".")
  let root :: key :: rest := t.text.splitOn "." | none
  return ({t with text := root},key :: rest)

def lowerAssign (fs : Module) (c : Context) (t : Token) (e : Expr) :
    Check (Context × List Op × Option String) := do
  if !c.local? t then
    if let some (root,keys) := fieldTarget c t then
      let dst ← c.lookup root
      let (ctx,pre,rhs) ← callResult fs c e
      let (out,prepare,ops) ← updateField fs ctx t rhs dst.id dst.ty [.get dst.id] keys
      return (out,pre ++ prepare ++ ops ++ [.set dst.id],none)
  let dst ← c.lookup t
  let (ctx,pre,rhs) ← callResult fs c e
  if (ctx.moved.lookup dst.id).isSome then
    -- 右侧刚移交了目标。只允许本条赋值用调用结果填回原绑定。
    let .var x := rhs | throw (t.error "MOVED: 缺少写回结果")
    let src ← expectOwner ctx x
    requireTy t dst.ty src.ty
    let ev := Event.move src.id dst.id
    let next ← ctx.advance t ev
    return ({next with moved := next.moved.filter (·.1 != dst.id)},
      pre ++ [.mem ev.instr s!"{src.label} -> {dst.label}"],none)
  let (out,ops) ← replaceValue fs ctx t rhs
  let warning := match e with
    | .var x => if x.text == t.text then some (t.error s!"warning SELF_ASSIGN: {t.text} 自赋值") else none
    | _ => none
  return (out,pre ++ ops,warning)

def lowerWrite (fs : Module) (c : Context) (t : Token) (e : Expr) : Check (List Op) := do
  let (b,want) ← c.ownedPayload t
  let (ty,ops) ← scalar fs c e (some want)
  requireTy t want ty
  let l ← cellLayout fs t want
  return ops ++ packOps l ++ [.mem (.write b.id 0) b.label]

def discardCall (fs : Module) (c : Context) (t : Token) (e : Expr) :
    Check (Context × List Op) := do
  if let some result ← elementAction? fs c e then return result
  let .call .. := e | throw (t.error "STMT: 这里只能丢弃调用结果")
  let (ctx,pre,rhs) ← callResult fs c e
  if let .var x := rhs then
    let b ← ctx.lookup x
    if b.ty.resource then
      let some (out,ops) := ctx.state.unwind [b.id]
        | throw (t.error "SCOPE: 无法清理调用结果")
      let .block frees ← releaseCode ctx ops | throw (t.error "内部清理错误")
      return ({ctx with state := out},pre ++ frees)
    if let .arrow .. := b.ty then throw (t.error "ARITY: 不完整的调用")
    return (ctx,pre)
  let (ty,ops) ← scalar fs ctx rhs
  if let .arrow .. := ty then throw (t.error "ARITY: 不完整的调用")
  return (ctx,ops ++ [.drop])

-- 仅准备请求。成功臂才绑定新资源，失败臂在原环境继续执行。
def tryAllocation (fs : Module) (c : Context) (t : Token) (init : Expr) :
    Check (Ty × List Op × Option Nat) := do
  if let some (size,alignment) := init.storageRequest? then
    let ops := (← layoutArgs fs c t size alignment) ++ [.storage .request]
    if let .call _ #[backing,_,_] := init then
      let .var name := backing | throw (t.error "ARENA: 需要独占存储")
      let b ← c.lookup name
      requireTy name .storage b.ty
      return (.storage,ops ++ [.mem (.read b.id) b.label,.storage .reserve,
        .mem (.write b.id 0) b.label],some b.id)
    return (.storage,ops ++ [.available],none)
  let p ← prepare fs c none (.alloc t init)
  return (p.ty,p.ops ++ [.available],none)

end Accord.Lower
