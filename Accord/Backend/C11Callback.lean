import Accord.IR.Plan
import Accord.Backend.C11Host

/-! 同步 C 回调只借用本次调用的环境。解释器用两次调用检查环境复用，
    原生路径把单步交给宿主，调用次数和最终结果由宿主决定。 -/
namespace Accord.C11Host

private inductive CallbackTarget where
  | dynamic
  | direct (idx : Nat)
  deriving BEq

-- 只跳过投影端口。遇到清理、分支或新的计算步骤时不能静默丢弃。
private def callbackOps : Code → Option (List Op)
  | .seq (.block xs) rest => do
    let body ← callbackOps rest
    return xs.filter (fun op => !(op matches .port ..)) ++ body
  | .exit .returned => some []
  | _ => none

-- 捕获值按形参顺序上栈，资源和写回参数由 invoke 直接引用。
private def callbackStep (ps : Array Procedure) (p : Procedure) (input : Nat)
    (xs : List Op) : Option (CallbackTarget × List Op) := do
  let mut rest := xs
  for mode in p.modes.dropLast, i in [1:p.arity] do
    if mode == .value then
      let .get j :: tail := rest | none
      guard (j == i)
      rest := tail
  let .get j :: op :: tail := rest | none
  guard (j == input)
  match op with
  | .apply _ 1 =>
    guard (p.modes == [.value,.value])
    return (.dynamic,tail)
  | .invoke t args none none _ =>
    let expected := p.modes.zipIdx.map fun (mode,i) =>
      (mode, if mode == .value then 0 else i + 1)
    guard (args == expected)
    let idx ← ps.findIdx? (·.name == t.text)
    let target := ps[idx]!
    guard (target.arity == p.arity && target.modes == p.modes && target.output.isNone &&
      target.code.allOps (fun op => !(op matches .gather ..)))
    return (.direct idx,tail)
  | _ => none

private def callbackTarget (ps : Array Procedure) (p : Procedure) : Option CallbackTarget := do
  let .seq (.block [.host spec none]) body := p.code | none
  guard (spec.model == "serial" && spec.modes == [.value,.value] &&
    p.arity >= 2 && p.modes.length == p.arity && p.modes.getLast? == some .value &&
    !p.modes.contains .taken && p.output.isNone)
  let (first,.set tmp :: rest) ← callbackStep ps p p.arity (← callbackOps body) | none
  guard (tmp > p.arity)
  let (second,[.ret]) ← callbackStep ps p tmp rest | none
  guard (first == second)
  return first

def callbackBody (ps : Array Procedure) (p : Procedure) (idx : Nat) (sig : Signature)
    (name : String) : Check (List Nat × String × List String) := do
  unless sig.args == [.arrow [.i32] .i32,.i32] && sig.result == .i32 do
    throw "同步回调需要 (i32 -> i32) 和 i32，结果为 i32"
  let some target := callbackTarget ps p | throw "无法识别同步回调的环境交接"
  let env := s!"ac_env{idx}"
  let step := s!"ac_step{idx}"
  let mut fields := #[]
  let mut bindings := #[]
  let mut actual := #[]
  -- 外层调用始终持有值，每次回调各取一份。可变捕获则共享原来的写回位置。
  for mode in p.modes.dropLast, i in [1:p.arity] do
    let (ty,key) ← match mode with
      | .value => pure ("ac_value ",s!"v{i}")
      | .shared => pure ("const ac_cell *",s!"r{i}")
      | .owned => pure ("ac_cell **",s!"out{i}")
      | .update => pure ("ac_value *",s!"out{i}")
      | .taken => throw "同步回调不能消费捕获环境"
    fields := fields.push s!"    {ty}{key};"
    bindings := bindings.push key
    actual := actual.push (if mode == .value then s!"ac_copy(ctx->{key})" else s!"ctx->{key}")
  let (refs,call) := match target with
    | .dynamic => ([], "ac_apply(ac_copy(ctx->v1), 1, &input)")
    | .direct j => ([j], s!"ac_fn{j}(" ++ String.intercalate ", " (actual.push "input").toList ++ ")")
  let helper := String.intercalate "\n" [
    "typedef struct {", String.intercalate "\n" fields.toList, "} " ++ env ++ ";",
    s!"static int32_t {step}(void *opaque, int32_t x) " ++ "{",
    s!"    {env} *ctx = opaque;",
    s!"    ac_value input = {← fromC sig .i32 "x"};",
    s!"    ac_value result = {call};",
    s!"    int32_t answer = {← toC sig .i32 "result"};",
    "    ac_drop(result);", "    return answer;", "}"]
  let initial ← toC sig .i32 s!"v{p.arity}"
  let mut lines := #[env ++ " ctx = {" ++ String.intercalate ", " bindings.toList ++ "};",
    s!"int32_t result = {name}({step}, &ctx, {initial});"]
  for mode in p.modes, i in [1:p.arity+1] do
    if mode == .value then lines := lines.push s!"ac_drop(v{i});"
  lines := lines.push s!"return {← fromC sig .i32 "result"};"
  return (refs,helper,lines.toList)

end Accord.C11Host
