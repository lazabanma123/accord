import Accord.Backend.C11Host
import Accord.IR.Plan

/-! 从已经校验的外部声明生成 C 调用。模拟指令只供解释器使用。 -/
namespace Accord.C11Host

structure Binding where
  name : String
  sig : Signature
  types : List String
  prototype : String
  helpers : List String

-- C 消费方只需类型和原型。值转换依赖内部 ac_value，留在库实现里。
def Binding.declarations (b : Binding) := b.types ++ b.helpers ++ [b.prototype]

private def argumentType (sig : Signature) (t : Ty) (mode : Passing) : Check String := do
  if t == .ownedI32 then
    return if mode == .shared then "const int32_t *" else "int32_t *"
  sig.ctype t

def binding (m : Module) (s : External) : Check Binding := do
  let some f := m.funcs.find? (·.name.text == s.symbol)
    | throw s!"找不到外部声明 {s.symbol}"
  let some decl := f.ffi | throw s!"缺少 {s.symbol} 的外部契约"
  let sig := signature m f
  if (sig.result :: sig.args).any ByteView.contains then
    throw "BYTE_VIEW: 只能在导出库的临时字节借用边界使用"
  unless decl.symbol == s.symbol && decl.modes == s.modes && decl.caps == s.caps &&
      decl.sync == s.sync && decl.depends == s.depends && decl.model == s.model &&
      sig.args.length == s.modes.length do throw s!"{s.symbol} 的声明和调用不一致"
  if s.sync || s.depends.isSome || (sig.result :: sig.args).any (Foreign.syncHandle m) then
    throw "宿主适配器不能接管同步任务句柄"
  if s.model == "concurrent" then throw "暂不支持并发回调"
  if s.symbol.isEmpty || !s.symbol.toList.all Parse.ident then
    throw s!"外部符号不能用于 C 标识符 {s.symbol}"
  let name := "accord_host_" ++ s.symbol
  let params ← if s.callback then
      pure ["int32_t (*)(void *, int32_t)", "void *", "int32_t"]
    else (sig.args.zip s.modes).mapM fun (t,k) => argumentType sig t k
  let args := if params.isEmpty then "void" else String.intercalate ", " params
  let proto := s!"extern {← sig.ctype sig.result} {name}({args});"
  let types := (← typeDecls sig).map Prod.snd
  let helpers := (← writers sig sig.args).map Prod.snd
  return ⟨name,sig,types,proto,helpers⟩

-- 句柄清理由实际出口的 host 操作触发。未激活的枚举分量对应空槽。
def cleanup (b : Binding) (s : External) (id : Nat) : Check String := do
  unless s.modes == [.taken] && b.sig.result == .unit &&
      (b.sig.args matches [.handle ..]) do throw s!"{s.symbol} 不是句柄清理函数"
  return s!"if (r{id}) {b.name}(r{id}->handle);"

/-- 借用 i32 使用调用期副本。重复的共享实参必须给 C 同一地址。
    移出则转为单独的 C 分配，把释放责任交给适配器。 -/
def callBody (b : Binding) (s : External) (p : Procedure) : Check (List String) := do
  let sig := b.sig
  unless p.modes == s.modes && p.arity == sig.args.length &&
      p.output.isSome == sig.result.resource do throw s!"{s.symbol} 的原生端口不匹配"
  let mut before := #[]
  let mut args := #[]
  let mut after := #[]
  let mut shared := []
  let mut taken := []
  for ty in sig.args, mode in p.modes, i in [1:p.arity+1] do
    if mode == .taken then taken := i :: taken
    let cell := if mode == .owned then s!"(*out{i})" else s!"r{i}"
    match ty with
    | .handle .. =>
      args := args.push s!"{cell}->handle"
    | .ownedI32 =>
      let init ← toC sig .i32 s!"{cell}->value"
      match mode with
      | .taken =>
        before := before.push s!"int32_t *arg{i} = malloc(sizeof *arg{i});"
        before := before.push s!"if (!arg{i}) ac_fail(\"OOM\");"
        before := before.push s!"*arg{i} = {init};"
        args := args.push s!"arg{i}"
      | .shared =>
        before := before.push s!"int32_t n{i} = {init};"
        let mut ptr := s!"&n{i}"
        for j in shared do ptr := s!"r{i} == r{j} ? arg{j} : ({ptr})"
        before := before.push s!"const int32_t *arg{i} = {ptr};"
        shared := i :: shared
        args := args.push s!"arg{i}"
      | .owned =>
        before := before.push s!"int32_t n{i} = {init};"
        args := args.push s!"&n{i}"
        let value ← fromC sig .i32 s!"n{i}"
        after := after.push s!"ac_write({cell}, {value});"
      | _ => throw s!"{s.symbol} 缺少资源交接方式"
    | _ =>
      unless mode == .value do throw s!"{s.symbol} 按值参数的端口错误"
      args := args.push (← toC sig ty s!"v{i}")
      after := after.push s!"ac_drop(v{i});"
  let call := b.name ++ "(" ++ String.intercalate ", " args.toList ++ ");"
  if sig.result == .unit then before := before.push call
  else before := before.push s!"{← sig.ctype sig.result} result = {call}"
  -- 单入单出的资源移交复用原槽。移出的实际载荷归 C，槽本身仍由生成代码管理。
  let reuse := sig.result.resource && taken.length == 1
  if !reuse then
    for i in taken do after := after.push s!"ac_free(r{i});"
  match sig.result with
  | .handle .. =>
    after := after.push "if (!result) ac_fail(\"FFI_NULL\");"
    let slot := if reuse then s!"r{taken.head!}" else "ac_new(ac_num(0, 0))"
    after := after.push s!"ac_cell *out = {slot};"
    after := after.push "out->handle = result;"
    after := after.push "return out;"
  | .unit => after := after.push "return ac_num(0, 0);"
  | ty => after := after.push s!"return {← fromC sig ty "result"};"
  return (before ++ after).toList

end Accord.C11Host
