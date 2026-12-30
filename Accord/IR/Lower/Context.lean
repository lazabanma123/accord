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

namespace Lower

def respects (params : List Passing) (readonly : List Nat) (op : Op) : Bool :=
  let writable := fun id => id == 0 || (params[id-1]? != some .shared && !readonly.contains id)
  match op with
  | .mem (.write x _) _ | .mem (.free x) _ | .mem (.move x _) _ | .set x => writable x
  | .elements (.append _ x ty) _ => !ty.resource || writable x
  | .seal _ fields => fields.all fun (x,ty) => !ty.resource || writable x
  | .openCell id _ _ => writable id
  | .invoke _ args .. => args.all fun (mode,x) => !mode.exclusive || writable x
  | _ => true

end Lower

end Accord
