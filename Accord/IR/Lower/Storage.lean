import Accord.IR.Lower.Context
import Accord.IR.Lower.Layout
import Accord.IR.Lower.Loan

/-! 容器边界上的资源交接。先检查布局和所有权，再生成与 Op.effects 对应的装拆箱或元素指令。 -/
namespace Accord.Lower
open SHITalgebra

-- 先创建根，再由 seal 移交子字段。分配失败前，子字段仍由原帧负责。
def sealCell (fs : Module) (base : Context) (dst : Token) (storage : Option Token)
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
def openCell (fs : Module) (base : Context) (src : Token) (ty : Ty)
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
      let (next,slot) ← c.receive k id
      c := next
      slots := slots.push slot
  if let action :: rest := c.slotReturns then
    if action.first == parent.id && action.owners == [parent.id] && action.boxed then
      -- 留住已经分配的外壳。归还时先把现有字段装回原壳，再归还宿主。
      let owners := ResultPorts.owners ids.toList ++ action.owners
      let back := {action with owners, ops := .seal parent.id ids.toList :: action.ops}
      for (id,_) in ids do c := protectSlot c id true
      return ({c with slotReturns := back :: rest},[.openCell parent.id ids.toList slots.toList])
  let some (st,[.free id]) := c.state.unwind [parent.id]
    | throw (src.error "RESOURCE: 无法解构 Owned")
  let out := {c with state := st, moved := (id,src) :: c.moved}
  return (out,[.openCell id ids.toList slots.toList,.mem (.free id) parent.label])

-- 编译期已经选定元素类型。插入/取出资源沿用 seal/open 的端口契约。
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

def elementRead (fs : Module) (c : Context) (t : Token) (ann : Option Ty) (take : Bool)
    (args : Array Expr) : Check (Context × List Op) := do
  let some ty := ann | throw (t.error "TYPE: 需要元素类型")
  let .var x :: rest := args.toList | throw (t.error "TYPE: 需要缓冲区")
  let b ← c.lookup x
  requireTy x .storage b.ty
  let w ← elementLayout fs t ty
  let (bound,id) ← c.bind t ty
  let read := Op.mem (.read b.id) b.label
  if !take then
    let [.var i] := rest | throw (t.error "TYPE: 读取元素需要下标")
    if ty.resource then throw (t.error "COPY: vec.get 不能复制 Owned，请用 vec.pop 移出")
    let index ← c.lookup i
    requireTy i (.integer .usize) index.ty
    let path ← c.viewPath x
    if !path.isEmpty then
      return (bound,[read,.storage (.inspect b.id (path ++ [(index.id,none)]) (.item w)),.set id])
    return (bound,[read,.elements (.get b.id id index.id) w,.drop])
  let slot := if ty.resource then bound.freeSlot else 0
  let ops ← match rest with
    | [] => pure [read,Op.elements (.take b.id id ty slot) w,.mem (.write b.id 0) b.label]
    | [.var i] => do
      let index ← c.lookup i
      requireTy i (.integer .usize) index.ty
      pure (takeSlot b index.id id slot ty w)
    | _ => throw (t.error "TYPE: 无效的元素下标")
  if !ty.resource then return (bound,ops)
  return (← bound.advance t (.alloc id slot 0 .value 0),ops)

-- 这几类内建调用只能作为语句。其余调用仍按函数的结果类型处理。
def elementAction? (fs : Module) (c : Context) (e : Expr) :
    Check (Option (Context × List Op)) := do
  match e with
  | .call k #[.var x,.var i,.num _ stride,.num _ align] =>
    if k.text == "#element_swap_last" then
      let b ← c.lookup x
      let index ← c.lookup i
      requireTy x .storage b.ty
      requireTy i (.integer .usize) index.ty
      let w : CellLayout := {size := stride.toNat, alignment := align.toNat}
      return some (c,[.mem (.read b.id) b.label,
        .elements (.swapLast b.id index.id) w,.mem (.write b.id 0) b.label])
  | .call k #[.var x,.var i,.var y] =>
    if k.text == "#element_set" then
      let b ← c.lookup x
      let index ← c.lookup i
      let item ← c.lookup y
      requireTy x .storage b.ty
      requireTy i (.integer .usize) index.ty
      if item.ty.resource then throw (k.error "COPY: vec.set 只能覆写 Copy 元素")
      let w ← elementLayout fs k item.ty
      return some (c,[.mem (.read b.id) b.label,
        .elements (.set b.id index.id item.id) w,.mem (.write b.id 0) b.label])
  | .call k #[.var x,.var y] =>
    if k.text == "#element_append" || k.text == "#element_relocate" then
      return some (← elementWrite fs c k x y)
  | _ => pure ()
  return none

end Accord.Lower
