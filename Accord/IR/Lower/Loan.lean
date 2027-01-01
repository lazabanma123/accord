import Accord.IR.Access
import Accord.IR.Lower.Context
import Accord.IR.Lower.Layout

/-! 词法借用只在当前降级环境里增加名字。原绑定负责清理，别名没有端口。 -/
namespace Accord.Lower

def bindLoan (c : Context) (x : Token) (ty : Ty) (mode : Intent) (src : Token) :
    Check Context := do
  let b ← c.lookup src
  requireTy x ty b.ty
  let exclusive := mode == .writeback
  if exclusive && (c.readOnly.contains b.id || !canWrite c.params b.id) then
    throw (x.error "LOAN_READONLY: 不能从只读或共享借用的来源取得 mut")
  let source := (← c.visible src).id
  let (out,alias) ← c.bind x ty
  let readOnly := if exclusive then c.readOnly else b.id :: c.readOnly
  let path ← c.viewPath src
  let views := if path.isEmpty then c.views else (alias,path) :: c.views
  return {out with readOnly, views, loans := ⟨some alias,source,b.id,exclusive⟩ :: c.loans}

def requireMovable (c : Context) (site : Token) (id : Nat) : Check Unit := do
  if c.loans.any (·.root == id) then
    throw (site.error s!"LOAN_MOVE: 不能移交借用中的 {c.label id}")

-- 投影只有自己的值列，宿主仍是原来的所有者。借用独占时同时冻结
-- Buffer 与 len，连只接收 ref 的辅助函数也不能观察中间状态。
def lockHost (c : Context) (x : Token) (exclusive : Bool) : Check Context := do
  let b ← c.lookup x
  if exclusive && (c.readOnly.contains b.id || !canWrite c.params b.id) then
    throw (x.error "LOAN_READONLY: 不能从共享宿主取得 mut")
  let source := (← c.visible x).id
  let readOnly := if exclusive then c.readOnly else b.id :: c.readOnly
  return {c with readOnly, loans := ⟨none,source,b.id,exclusive⟩ :: c.loans}

def protectSlot (c : Context) (id : Nat) (exclusive : Bool) : Context :=
  let readOnly := if exclusive then c.readOnly else id :: c.readOnly
  {c with readOnly, loans := ⟨none,0,id,exclusive⟩ :: c.loans}

-- 0 表示元素本身，其余列使用从 1 开始的列号。只有展开器生成这些操作。
def bindView (c : Context) (x : Token) (a : Ty) (home index : Token)
    (field : Int) : Check (Context × List Op) := do
  let base ← c.lookup home
  let src := (← c.visible home).id
  let i ← c.lookup index
  requireTy index (.integer .usize) i.ty
  let col := if field == 0 then none else some (field.toNat - 1)
  let path := (← c.viewPath home) ++ [(i.id,col)]
  requireTy home .storage base.ty
  unless c.readOnly.contains base.id do throw (x.error "LOAN: 槽位读取需要共享宿主")
  let (out,id) ← c.bind x a
  if !a.resource then
    return (protectSlot out id false,
      [.mem (.read base.id) base.label,.storage (.inspect base.id path .field),.set id])
  let loan := LocalLoan.mk (some id) src base.id false
  return ({out with loans := loan :: c.loans, views := (id,path) :: c.views},[])

-- 取走指定槽位时用末项补位。资源槽沿用成对交接，每次只能取出真实对象。
-- 临时独占借用会另登记逆操作，容器删除则由调用者直接接管取出的值。
def takeSlot (base : Binding) (index id slot : Nat) (ty : Ty) (w : CellLayout) : List Op :=
  let read := Op.mem (.read base.id) base.label
  let write := Op.mem (.write base.id 0) base.label
  let layout := {w with loan := ty.resource}
  [read, .elements (.swapLast base.id index) layout, write,
   read, .elements (.take base.id id ty slot) layout, write]

def bindIndex (fs : Module) (c : Context) (x : Token) (ty : Ty) (mode : Intent)
    (home index : Token) (len : Option Token) (boxed := false) : Check (Context × List Op) := do
  let base ← c.lookup home
  let i ← c.lookup index
  requireTy index (.integer .usize) i.ty
  let exclusive := mode == .writeback
  let locked ← lockHost c home exclusive
  let locked ← if let some n := len then lockHost locked n exclusive else pure locked
  let (out,id) ← locked.bind x ty
  let out := protectSlot out id exclusive
  let save := fun (ops : List Op) =>
    if exclusive then {out with slotReturns := ⟨id,ops,[],false⟩ :: out.slotReturns} else out
  if len.isNone then
    let .fixedArray kind _ := base.ty | throw (x.error "LOAN: 下标需要 Vec 或 Array")
    requireTy x (.integer kind) ty
    let load := [Op.get base.id,.get i.id]
    let signed := (fs.target.range kind).lo < 0
    return (save (load ++ [.get id,.storage .arraySet,.set base.id]),
      load ++ [.storage (.arrayGet signed),.set id])
  requireTy home .storage base.ty
  let w ← elementLayout fs x ty
  let read := Op.mem (.read base.id) base.label
  let write := Op.mem (.write base.id 0) base.label
  if !ty.resource then
    let path ← c.viewPath home
    if !path.isEmpty then
      return (out,[read,.storage (.inspect base.id (path ++ [(i.id,none)]) (.item w)),.set id])
    return (save [read,.elements (.set base.id i.id id) w,write],
      [read,.elements (.get base.id id i.id) w,.drop])
  unless exclusive do throw (x.error "LOAN: 资源借读需要只读投影")
  -- E 看到一次交出、一次交还。原始缓冲区的容量不变，退栈不申请配额。
  let (out,slot) ← out.receive x id
  let w := {w with loan := true}
  let swap := [read,Op.elements (.swapLast base.id i.id) w,write]
  let back := [read,Op.elements (.append base.id id ty) w,write] ++ swap
  let out := {out with slotReturns := ⟨id,back,[id],boxed⟩ :: out.slotReturns}
  return (out,takeSlot base i.id id slot ty w)

-- 参数约束覆盖整个过程。局部约束只检查用户语句，作用域退栈时由原持有人清理。
-- 替换可以暂时搬出旧值，但同一语句内必须装入新值。
def checkLoanOps (c : Context) (site : Token) (ops : List Op) : Check Unit := do
  if c.loans.isEmpty then return
  unless ops.all (respects [] c.readOnly) do
    throw (site.error "LOAN_READONLY: 不能修改或移交共享借用中的值")
  for op in ops do
    match op with
    | .gather fields => for id in ResultPorts.owners fields do requireMovable c site id
    | .port .. => continue
    | _ => pure ()
    for action in op.effects do
      match action with
      | .free id => requireMovable c site id
      | .move id _ =>
        if c.loans.any (·.root == id) &&
            !ops.any (fun op => match op with | .mem (.move _ y) _ => y == id | _ => false) then
          requireMovable c site id
      | _ => pure ()

end Accord.Lower
