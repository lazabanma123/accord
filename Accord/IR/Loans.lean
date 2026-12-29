import Accord.IR.Boundary
import Accord.Frontend.Foreign
import Accord.IR.TypedTask

/-! 在整槽所有权检查之后，沿同一棵控制流树检查仍在途的共享访问。
    关联使用绑定编号，调用摘要使用展开后的参数号（从 1 开始）和结果列（从 0 开始）。 -/
namespace Accord.Loans
open SHITalgebra.TaskLoans

structure Frame where
  links : Links := []
  outputs : List Nat := []
  deriving Inhabited

structure Scan where
  procs : Array Procedure
  self : Procedure
  strict : Bool

def writable (s : Frame) (id : Nat) (where_ : String) : Check Unit := do
  if busy s.links id then
    throw s!"TASK_BUSY: {where_}，资源仍有任务借读，须先等待全部相关任务"

private def invoke (ps : Array Procedure) (s : Frame) (t : Token) (args : List (Passing × Nat))
    (dst : Option Nat) (fields : Option (List (Nat × Ty))) : Check Frame := do
  let some p := ps.find? (·.name == t.text) | throw (t.error "TASK: 缺少调用摘要")
  let mut links := s.links
  for (mode,id) in args do
    if mode.exclusive then writable s id (t.error "独占调用")
    if mode == .taken then links := retire links id
  let outputs := dst.toList ++ (fields.getD []).map Prod.fst
  for (col,src) in p.loans do
    let some h := outputs[col]? | throw (t.error "TASK: 返回布局缺少任务")
    match src with
    | .localSlot i =>
      let some (.shared,x) := args[i-1]? | throw (t.error "TASK: 缺少共享参数")
      links := (h,.localSlot x) :: links
    | .inherited i =>
      let some (.taken,x) := args[i-1]? | throw (t.error "TASK: 缺少移入的任务")
      for (k,origin) in s.links do
        if k == x then links := (h,origin) :: links
  return {s with links := links.eraseDups}

def step (ctx : Scan) (s : Frame) (op : Op) : Check Frame := do
  match op with
  | .invoke t args dst fields => invoke ctx.procs s t args dst fields
  | .elements (.append _ x ty) _ =>
    if ty.resource then writable s x "移入缓冲区"
    return s
  | .seal _ fields =>
    for (x,ty) in fields do
      if ty.resource then writable s x "移入 Owned"
    return s
  | .openCell x _ => writable s x "解构 Owned"; return s
  | .gather fields => return {s with outputs := fields.map Prod.fst}
  | .inactive ids => return {s with links := s.links.filter (!ids.contains ·.1)}
  | .mem (.move x y) label =>
    writable s x label
    return {s with links := transfer s.links x y}
  | .mem (.write x _) label => writable s x label; return s
  | .retire x label | .mem (.free x) label =>
    writable s x s!"释放 {label}"
    return {s with links := retire s.links x}
  | .worker site name =>
    -- 本轮工作侧不继承任何外部能力，允许普通计算与局部堆。
    let caps := (Boundary.summarize ctx.procs name).capabilities
    unless caps.isEmpty do
      throw (site.error s!"TASK_CAPABILITY: 工作侧缺少授权 {String.intercalate ", " caps}")
    return s
  -- port 只记录帧交接。调用已在 invoke 处理，match 的临时转交不能解除借用。
  | _ => return s

private def exportLinks (p : Procedure) (s : Frame) : Check Links := do
  let mut out := []
  for (h,src) in s.links do
    let some col := s.outputs.idxOf? h | do
      if let .inherited i := src then
        if h == i && p.modes[i-1]? == some .shared then continue
      throw s!"TASK_ESCAPE: {p.name} 的任务依赖未随结果交回"
    match src with
    | .localSlot i =>
      unless p.modes[i-1]? == some .shared do
        throw s!"TASK_ESCAPE: {p.name} 返回的任务只能借读已归还的共享形参"
    | .inherited i =>
      unless p.modes[i-1]? == some .taken do
        throw s!"TASK_ESCAPE: {p.name} 未移交原任务"
    out := (col,src) :: out
  return out.eraseDups

private structure Flow where
  fall : Option Frame
  exports : Links := []

private def loopEdge (ctx : Scan) (head : Option Frame) (s : Frame) : Check Unit := do
  let some target := head | throw "TASK: 缺少循环入口"
  if ctx.strict && !s.links.all target.links.contains then
    throw s!"TASK_BALANCE: {ctx.self.name} 的循环出口出现新的跨轮任务依赖"

private def scan (ctx : Scan) (s : Frame) (head : Option Frame) : Code → Check Flow
  | .block ops => do return {fall := some (← ops.foldlM (step ctx) s)}
  | .exit .returned => do return ⟨none,← exportLinks ctx.self s⟩
  | .exit _ => do loopEdge ctx head s; return ⟨none,[]⟩
  | .seq a b => do
    let first ← scan ctx s head a
    let some mid := first.fall | return first
    let next ← scan ctx mid head b
    return {next with exports := (first.exports ++ next.exports).eraseDups}
  | .branch a b => do
    let l ← scan ctx s head a
    let r ← scan ctx s head b
    let fall := match l.fall, r.fall with
      | some x, some y => some {x with links := (x.links ++ y.links).eraseDups}
      | x, y => x <|> y
    return ⟨fall,(l.exports ++ r.exports).eraseDups⟩
  | .loop test body => do
    let start ← test.foldlM (step ctx) s
    let inner ← scan ctx start (some start) body
    if let some back := inner.fall then loopEdge ctx (some start) back
    return ⟨some start,inner.exports⟩

private def infer (m : Module) (ps : Array Procedure) (p : Procedure) (f : Func)
    (strict : Bool) : Check Links := do
  if let some worker := TypedTask.start? p.name then
    if strict then
      if let some symbol := TypedTask.forbiddenHost? ps worker (some m) then
        throw (f.name.error s!"TASK_CAPABILITY: 工作函数禁止调用 {symbol}，仅允许标准库只读文件操作")
    return p.modes.zipIdx.filterMap fun (mode,i) =>
      if mode == .shared then some (0,Source.localSlot (i+1)) else none
  if (TypedTask.result? p.name).isSome then return []
  if let some spec := f.ffi then
    return spec.depends.toList.map fun i => (0, Source.localSlot i)
  let mut links := []
  for (_,ty) in f.params, mode in p.modes, idx in [:p.arity] do
    if Foreign.syncHandle m ty then
      if mode == .owned then
        throw (f.name.error "TASK_BALANCE: 任务形参请移交后显式返回，不支持隐式替换")
      links := (idx+1, Source.inherited (idx+1)) :: links
  let start : Frame := ⟨links,p.output.toList⟩
  return (← scan ⟨ps,p,strict⟩ start none p.code).exports

-- 摘要只增加有限个 (返回列,来源形参) 对。对递归组求并集，收敛后复核回边。
def check (m : Module) (ps : Array Procedure) : Check (Array Procedure) := do
  if !m.funcs.any (fun f => f.ffi.any fun s => s.sync || s.depends.isSome) then return ps
  let mut current := ps
  let bound := m.funcs.foldl (fun n f => n + f.params.size * (f.outputs.map List.length).getD 1) 1
  for _ in [:bound] do
    let mut next := #[]
    let mut changed := false
    for p in current, f in m.funcs do
      let extra ← infer m current p f false
      let loans := (p.loans ++ extra).eraseDups
      if loans.length != p.loans.length then changed := true
      next := next.push {p with loans}
    if !changed then
      for p in current, f in m.funcs do discard (infer m current p f true)
      return current
    current := next
  throw "TASK: 依赖摘要未收敛"

end Accord.Loans
