import Accord.IR.CheckedState
import Accord.IR.Plan

/-! 降级中的绑定、资源表与形参权限。名字按最近声明解析，槽号只在当前帧内有效。 -/
namespace Accord
open SHITalgebra
open Owner.Creation (Event)

structure Binding where
  token : Token
  id : Nat
  ty : Ty
  label : String
  deriving Inhabited

-- alias 有独立的词法编号，访问时使用 root 的同一个实际槽。
-- source 是本次借用的直接来源，独占再借时只暂停这个可见名字。
structure LocalLoan where
  alias : Option Nat
  source : Nat
  root : Nat
  exclusive : Bool

-- 只保存退出时要执行的普通指令和需收回的临时所有者。
-- first 取本次借用分配的第一个编号，跨块退出时按帧边界逆序归还。
structure SlotReturn where
  first : Nat
  ops : List Op
  owners : List Nat := []
  boxed : Bool := false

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
  loans : List LocalLoan := []
  -- 同一个根可沿不同路径借读。路径属于可见的名字，不能只按根编号查询。
  views : List (Nat × SlotPath) := []
  slotReturns : List SlotReturn := []

def Context.visible (c : Context) (x : Token) : Check Binding := do
  let some b := c.vars.find? (·.token.text == x.text)
    | throw (x.error s!"UNBOUND: {x.text}")
  if c.loans.any (fun l => l.exclusive && l.source == b.id) then
    throw (x.error s!"LOAN_BUSY: {x.text} 正被独占借用，请在借用块之外使用")
  return b

def Context.viewPath (c : Context) (x : Token) : Check SlotPath := do
  return (c.views.lookup (← c.visible x).id).getD []

def Context.lookup (c : Context) (x : Token) : Check Binding := do
  -- 最近的声明即使已移交也遮蔽外层。位置随绑定标识保存。
  let visible ← c.visible x
  let b := match c.loans.find? (·.alias == some visible.id) with
    | some l => {visible with id := l.root}
    | none => visible
  if (c.restores.lookup b.id).isSome then
    throw (x.error s!"CAPTURE_BUSY: {x.text} 正由闭包独占，退出闭包作用域后才能访问")
  if let some atMove := c.moved.lookup b.id then
    throw (x.error s!"MOVED: {x.text} 已移交（声明 {b.token.location}，移交 {atMove.location}）")
  if b.ty.resource && (c.state.env b.id).isNone then
    throw (x.error s!"RESOURCE: {x.text} 缺少有效所有者")
  return b

def Context.readOps (c : Context) (x : Token) (b : Binding) : Check (List Op) := do
  let read := Op.mem (.read b.id) b.label
  let path ← c.viewPath x
  if path.isEmpty then return [read]
  return [read,.storage (.inspect b.id path .payload)]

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

def Context.local? (c : Context) (x : Token) := c.vars.any (·.token.text == x.text)

def requireTy (t : Token) (want got : Ty) : Check Unit := do
  if want != got then throw (t.error s!"TYPE: 需要 {want}，实际为 {got}")

def Context.ownedPayload (c : Context) (t : Token) : Check (Binding × Ty) := do
  let b ← c.lookup t
  let some ty := b.ty.payload? | throw (t.error s!"TYPE: 需要 Owned 值，实际为 {b.ty}")
  return (b,ty)

def expectOwned (c : Context) (t : Token) : Check Binding := do
  return (← c.ownedPayload t).1

def Lower.expectOwner (c : Context) (t : Token) : Check Binding := do
  let b ← c.lookup t
  unless b.ty.resource do throw (t.error "TYPE: 需要资源")
  return b

def findFn (m : Module) (t : Token) : Check Func := do
  let some f := m.funcs.find? (·.name.text == t.text)
    | throw (t.error s!"UNBOUND: 找不到函数 {t.text}")
  return f

-- 预留当前帧的资源槽。调用的接收列和拆箱共用同一条取槽规则。
def Context.receive (c : Context) (t : Token) (id : Nat) : Check (Context × Nat) := do
  let slot := c.freeSlot
  return (← c.advance t (.alloc id slot 0 .value 0),slot)
end Accord
