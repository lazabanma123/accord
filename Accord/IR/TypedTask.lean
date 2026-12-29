import Accord.IR.Boundary
import Accord.Frontend.Modes

/-! 工作函数在特化后有固定签名。为每个实际使用的入口生成普通的交接端口，
    名字不可由源码构造。任务的类型携带入口身份，不能将一种结果布局当作另一种。 -/
namespace Accord.TypedTask

def isSpawn (n : String) := n == "task.spawn" || n == "task.spawn_owned"

def handle (worker : String) : Ty := .handle ("#job:" ++ worker) "wait_task"

def worker? : Ty → Option String
  | .handle n "wait_task" => (n.dropPrefix? "#job:").map (·.toString)
  | _ => none

def start? (n : String) : Option String :=
  ((n.dropPrefix? "#task.start:").orElse fun _ => n.dropPrefix? "#task.owned:").map (·.toString)

def result? (n : String) : Option String := (n.dropPrefix? "#task.result:").map (·.toString)

-- 仅允许工作侧自行构造路径、只读打开并关闭。不能按能力名或符号名
-- 放行用户声明。validate 另行检查任务的输入与输出，句柄不能跨线程。
def forbiddenHost? (ps : Array Procedure) (name : String) (processLib : Option Module) : Option String :=
  (Boundary.summarize ps name).trusted.find? fun symbol =>
    !(["process_path", "process_path_byte", "process_path_drop", "process_open_path",
       "process_status", "process_read", "process_close", "process_file_finish"].contains symbol &&
      processLib.any fun m => m.libraries.contains "platform.process" && m.funcs.any fun f =>
        f.name.text == symbol && f.library == some "platform.process" &&
        f.ffi.any fun s => s.symbol == symbol && s.caps == ["IO"])

def wrapper (site : Token) (worker : Func) : Func :=
  let key := worker.name.text
  let h := handle key
  if site.text == "task.result" then
    let arg := {site with text := "#job"}
    {name := {site with text := "#task.result:" ++ key}, exported := false,
     groups := [[(arg,h)]], intents := [(arg.text,.byValue)], result := worker.result, body := #[]}
  else
    let tag := if site.text == "task.spawn" then "#task.start:" else "#task.owned:"
    {name := {site with text := tag ++ key}, exported := false, groups := worker.groups,
     intents := worker.intents, result := h, body := #[]}

-- 检查展开前的声明，避免自定义 Release、任务或引用计数票据藏在嵌套字段中。
private partial def safe (m : Module) (seen : List String) (ty : Ty) : Bool := Id.run do
  match ty with
  | .cell t => return safe m seen t
  | .named n =>
    if seen.contains n then return true
    if m.funcs.any (fun f => f.isRelease && f.params[0]?.any (·.2 == ty)) then return false
    if let some d := m.records.find? (·.name.text == n) then
      return d.fields.all fun (_,a) => safe m (n::seen) a
    if let some d := m.enums.find? (·.name.text == n) then
      return d.variants.all fun (_,a) => safe m (n::seen) a
    return false
  | .integer .. | .str | .f64 | .fixedArray .. | .bool | .unit | .storage | .overflow .. => return true
  | _ => return false

def validate (m : Module) : Check Unit := do
  for f in m.funcs do
    let some key := start? f.name.text | continue
    let some g := m.funcs.find? (·.name.text == key) | throw "TASK: 缺少工作函数"
    unless g.params.all (fun (_,t) => safe m [] t) && safe m [] g.result do
      throw (f.name.error "TASK_MODE: 工作函数需要可独立移交的输入与输出")

private def host (f : Func) (modes : List Passing) (sync : Bool) : Op :=
  .host {symbol := f.name.text, caps := ["Thread"], modes, sync, value := 0,
         model := if sync then "#typedResult" else "#typedStart"} none

private def fields (f : Func) (base : Nat) :=
  ((f.outputs.getD [f.result]).zipIdx.map fun (ty,i) => (base+i,ty))

-- 解释器按确定的串行交错运行工作函数。任务保存返回值，原生后端把同一次
-- invoke 放在线程入口。收取和放弃都只消费同一个句柄。
def start (f g : Func) (ms workerModes : List Passing) : Check Procedure := do
  unless ms == workerModes && ms.all (fun a => a == .shared || a == .taken || a == .value) &&
      (ms.contains .taken == f.name.text.startsWith "#task.owned:") do
    throw (f.name.error "TASK_MODE: 禁止 mut，移交资源请使用 task.spawn_owned，只读请使用 task.spawn")
  let out := ms.length + 1
  let ids := fields g (out+1)
  let mut ops := #[host f ms false,Op.port (.create 0 0 0)]
  let mut args := #[]
  let mut first := none
  for a in ms, i in [1:out] do
    if a.heap then ops := ops.push (.port (.create i i 0))
    else ops := ops.push (.get i)
    if a == .shared && first.isNone then first := some i
    args := args.push (a,if a.heap then i else 0)
  let dst := if g.result.resource then some (out+1) else none
  ops := ops.push (.invoke g.name args.toList dst (g.outputs.map fun _ => ids))
  if dst.isNone && g.outputs.isNone then ops := ops.push (.set (out+1))
  for (id,ty) in ids do
    if ty.resource then ops := ops ++ #[.port (.create id id 0),.port (.free id)]
  ops := ops ++ #[.push 0,.acquire out out f.name.text,.seal out ids,.launch out first,
                   .push 0,.ret,.port (.free out)]
  for a in ms, i in [1:out] do
    if a == .shared then ops := ops.push (.port (.free i))
  ops := ops.push (.port (.free 0))
  return ⟨f.name.text,ms.length,f.widths,ms,some out,.seq (.block ops.toList) (.exit .returned),#[],[],{}⟩

def takeResult (f : Func) : Procedure := Id.run do
  let ids := fields f 2
  let mut ops := #[host f [.taken] true,Op.port (.create 0 0 0),.port (.create 1 1 0)]
  for (id,ty) in ids do
    if ty.resource then ops := ops.push (.port (.create id id 0))
  ops := ops ++ #[.openCell 1 ids,.mem (.free 1) f.name.text]
  if f.outputs.isSome then ops := ops.push (.gather ids)
  let dst := if f.result.resource then some 2 else none
  ops := ops.push (if dst.isSome || f.outputs.isSome then .push 0 else .get 2)
  ops := ops.push .ret
  for (id,ty) in ids do
    if ty.resource then ops := ops.push (.port (.free id))
  ops := ops.push (.port (.free 0))
  return ⟨f.name.text,1,[],[.taken],dst,.seq (.block ops.toList) (.exit .returned),#[],[],{}⟩

end Accord.TypedTask
