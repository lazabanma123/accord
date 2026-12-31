import Accord.IR.Lower.Context
import Accord.Frontend.Temporaries

/-! 直接调用的实参准备、权限冲突检查、所有权移交及结果接收。 -/
namespace Accord.Lower
open SHITalgebra

-- 资源闭包已展开为直接调用。
def directFn? (fs : Module) (c : Context) (t : Token) : Option Func := do
  guard (!c.local? t)
  let f ← fs.funcs.find? (·.name.text == t.text)
  guard (f.direct c.modes)
  return f

-- 形参编号取声明顺序，普通值在栈上。所有实参准备完毕才移交所有权。
def arguments (c : Context) (t : Token) (f : Func)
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
      -- 保存早先算出的值不改变 ref 借用的位置，也不构造可写或可移交的别名。
      let (origin,value) := match Temporaries.saved? arg with
        | some (origin,tmp) => (origin,Expr.var tmp)
        | none => (arg,arg)
      if f.intents.lookup formal.text == some .readOnly then
        let source := match origin with
          | .var x | .field x _ => some x
          | _ => none
        if let some x := source then
          let b ← c.lookup x
          if actuals.any (fun (p,id) => id == b.id && p.exclusive) then
            throw (x.error "ALIAS: ref 与独占实参重叠")
          readers := b.id :: readers
      let (got,part) ← lower value ty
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
      if !c.views.isEmpty || !f.viewParams.isEmpty then
        let path ← c.viewPath x
        let expected := (f.viewParams.lookup formal.text).getD []
        unless (path.isEmpty || mode == .shared) && path.map Prod.snd == expected.map Prod.snd do
          throw (x.error "LOAN: 不能将槽位视图当作完整的根传递")
      if (mode.exclusive && readers.contains b.id) ||
          actuals.any (fun (p,id) => id == b.id && (p.exclusive || mode.exclusive)) then
        throw (x.error s!"ALIAS: {x.text} 与独占实参重叠")
      actuals := actuals.push (mode,b.id)
  return (ops.toList,actuals.toList)

-- 只在投影中登记本帧可见的责任。转出/转入对应本表的删除/新增，
-- 运行期由 invoke 接管原槽，不能再次释放、分配或扣除堆配额。
def invoke (c : Context) (t : Token) (f : Func) (ops : List Op)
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
    let (next,slot) ← bound.receive t id
    ctx := next
    slots := slots.push slot
    target := some id
    token := some name
  let mut dests := #[]
  for (x,ty) in fields.getD [] do
    let (next,id) ← ctx.bind x ty
    ctx := next
    if ty.resource then
      let (received,slot) ← ctx.receive t id
      ctx := received
      slots := slots.push slot
    dests := dests.push (id,ty)
  let outputs := fields.map fun _ => dests.toList
  return (ctx,ops ++ [.invoke t args target outputs slots.toList],token)

end Accord.Lower
