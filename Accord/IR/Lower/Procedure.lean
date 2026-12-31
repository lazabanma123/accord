import Accord.IR.Lower.Block
import Accord.IR.TypedTask

/-! 把单个函数降级为过程，检查入口和出口权限。缓存里的过程也要核对外部借用和库可见性。 -/
namespace Accord.Lower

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

def lowerProcedure (fs : Module) (modes : Modes) (f : Func) : Check Procedure := do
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
  for (formal,steps) in f.viewParams do
    let arg ← base.visible {f.name with text := formal}
    unless params[arg.id-1]? == some .shared do
      throw (f.name.error "LOAN: 子路径需要共享形参")
    let path ← steps.mapM fun (idx,k) => do
      let i ← base.visible idx
      requireTy idx (.integer .usize) i.ty
      return (i.id,k)
    base := {base with views := (arg.id,path) :: base.views}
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

def checkAccess (f : Func) (p : Procedure) (hidden : List (String × String)) : Check Unit := do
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

end Accord.Lower
