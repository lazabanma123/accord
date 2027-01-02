import Accord.IR.Lower.Context
import SHITalgebra.Derived.L1.L1Resume

/-! 作用域退出时先归还捕获，再清理本层，最后核对仍存活的绑定并传出移交。 -/
namespace Accord.Lower
open SHITalgebra
open Owner.Creation (Event)

-- 只有真正的释放执行清理。port 归还给调用者时仍由外层负责。
def release (c : Context) (ty : Ty) (id : Nat) (label : String) : List Op :=
  let free := Op.mem (.free id) label
  match ty with
  | .handle _ close => (c.closers.lookup close).toList.map (fun s => .host s (some id)) ++ [free]
  | _ => [free]

-- 按内部字段名识别整组清理。普通调用接管所有资源字段，调用方只注销端口。
def releaseCode (c : Context) (frees : List Owner.Instr) :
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
structure ScopeFrame where
  entry : Context
  isLoop : Bool := false

-- 合并连续的直线段，保持出口的清理序列可直接核对。
private def prependCleanup (a b : Code) : Code :=
  match a,b with
  | .block xs,.block ys => .block (xs ++ ys)
  | _,.block [] => a
  | _,_ => .seq a b

-- 只传出这层新移交的外层绑定。整值标记也有编号，但没有资源槽。
abbrev Moves := List (Nat × Token)

def closeScopes (c : Context) (t : Token) (frames : List ScopeFrame)
    (dest : Option Exit) (keep : List Nat := []) : Check (CheckedState × Moves × Code) := do
  let mut st := c.state
  let mut chunks : Array Code := #[]
  let mut moved := c.moved
  let mut pending := c.restores
  let mut slots := c.slotReturns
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
    while let action :: rest := slots do
      if action.first < base.nextId then break
      slots := rest
      for id in action.owners do
        let some (next,[.free _]) := st.unwind [id]
          | throw (t.error "LOAN_MOVE: 退出时必须归还完整的槽位")
        st := next
      returns := returns ++ action.ops.toArray
    let locals := (L1.Resume.locals base.state.toState c.owners).filter (!keep.contains ·)
    let some (out, ops) := st.unwind locals
      | throw (t.error "SCOPE: 无法清理局部对象")
    -- 归还之后、释放之前的表才是本层清理方法读取的环境。按层拼接，避免把外层归还提前。
    if !returns.isEmpty then chunks := chunks.push (.block returns.toList)
    if !ops.isEmpty then
      let ready := {c with
        state := st, moved, restores := pending, loans := base.loans, slotReturns := slots}
      chunks := chunks.push (← releaseCode ready ops)
    st := out
    if dest.isNone || (frame.isLoop && dest != some .returned) then
      let lost := moved.filter fun (id,_) => id < base.nextId && (base.moved.lookup id).isNone
      -- 循环可能一次也不执行，回边和 break 都必须能回到原入口。
      if frame.isLoop && !lost.isEmpty then
        throw (t.error "SCOPE: 循环不能移交外层值")
      unless (base.owners ++ c.owners).all (fun x =>
          (out.env x).isSome == ((base.state.env x).isSome && (lost.lookup x).isNone)) do
        throw (t.error "SCOPE: 外层绑定未恢复")
      return (out, lost, chunks.foldr prependCleanup (.block []))
  unless dest == some .returned do
    throw (t.error "LOOP: break 和 continue 只能用于循环内")
  let ports := keep.map fun id => Op.port (.free id)
  return (st, [], chunks.foldr prependCleanup (.block ports))

-- 显式离开时先执行沿途的归还与清理。正常落空还要把状态交给外层。
def exitCode (c : Context) (t : Token) (frames : List ScopeFrame)
    (dest : Exit) (keep : List Nat := []) : Check Code := do
  let (_,_,cleanup) ← closeScopes c t frames (some dest) keep
  return .seq cleanup (.exit dest)

def handback (c : Context) (t : Token) : Check (List Nat) := do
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

end Accord.Lower
