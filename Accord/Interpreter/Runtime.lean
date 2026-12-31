import Accord.IR.Boundary
import Accord.Interpreter.Drive
import Accord.IR.Buffer
import SHITalgebra.Core.Storage.Arena

/-! 新 L1 的参考执行。标量由值栈计算，整槽指令通过 Owner 和 Heap 实际执行。 -/
namespace Accord
open SHITalgebra

structure Output where
  value : Int
  events : Array String
  deriving Repr, BEq

namespace Run

-- 保留既有 i32 补码编码，额外的自然数编码更宽的整数和存储描述。
def encode (n : Int) : Nat :=
  if n < -2147483648 then 4294967296 + 2 * (-2147483649 - n).toNat + 1
  else if n < 2147483648 then (n % 4294967296).toNat
  else 4294967296 + 2 * (n - 2147483648).toNat

def decode (n : Nat) : Int :=
  if n < 2147483648 then n
  else if n < 4294967296 then (n : Int) - 4294967296
  else if n % 2 = 0 then 2147483648 + ((n - 4294967296) / 2 : Nat)
  else -2147483649 - ((n - 4294967296) / 2 : Nat)

theorem decode_encode (n : Int) : decode (encode n) = n := by
  unfold encode decode
  repeat' first | omega | split

inductive Value where
  | bytes (data : ByteArray)
  | scalar (n : Int)
  -- 大长度来自源码。只保留改动位置，重复初值不按长度申请宿主内存。
  | fixedArray (length : Nat) (initial : Int) (edits : Std.TreeMap Nat Int)
  | closure (name : String) (args : List Value)
  | record (fields : Array Value)
  deriving Inhabited

def overflowValue (out : Overflow) : Value :=
  .record #[.scalar out.value, .scalar (if out.overflow then 1 else 0)]

-- 只有算术结果将 NaN 统一为安静 NaN。普通复制和位转换保留原始位串。
private def floatResult (x : Float) : Value :=
  .scalar (if x.isNaN then 0x7ff8000000000000 else x.toBits.toNat)

private def floatBinary (t : Token) (op : Binary) (x y : Float) : Check Value := do
  let flag := fun (b : Bool) => Value.scalar (if b then 1 else 0)
  match op with
  | .add => return floatResult (x+y)
  | .sub => return floatResult (x-y)
  | .mul => return floatResult (x*y)
  | .div => return floatResult (x/y)
  | .eq => return flag (x == y)
  | .ne => return flag (x != y)
  | .lt => return flag (x < y)
  | .gt => return flag (x > y)
  | .le => return flag (x ≤ y)
  | .ge => return flag (x ≥ y)
  | _ => throw (t.error "TYPE: 不支持的浮点运算")

def binary (t : Token) (op : Binary) (r : IntRange) (a b : Int) : Check Value := do
  let fail := t.error "OVERFLOW: 整数运算溢出"
  if op == .div || op == .mod then
    if b == 0 then throw (t.error "DIV_ZERO: 除数为零")
    if a == r.lo && b == -1 then throw (t.error "OVERFLOW: 商溢出")
  let n ← match op with
    | .add =>
      let some n := r.checked_add a b | throw fail
      return .scalar n
    | .addOverflow => return overflowValue (r.add_overflow a b)
    | .wrappingAdd => return .scalar (r.wrapping_add a b)
    | .saturatingAdd => return .scalar (r.saturating_add a b)
    | .bitAnd | .bitOr | .bitXor =>
      let modulus := r.hi - r.lo + 1
      let x := (a % modulus).toNat
      let y := (b % modulus).toNat
      let bits := if op == .bitAnd then x &&& y else if op == .bitOr then x ||| y else x ^^^ y
      return .scalar (r.as_overflow bits).value
    | .shl | .shr =>
      let width := (r.hi - r.lo + 1).toNat.log2
      unless 0 ≤ b && b < width do throw (t.error "SHIFT: 移位量必须非负并小于整数位宽")
      let factor : Int := 2 ^ b.toNat
      -- 右移对负数向下取整，左移只保留低 width 位。
      return .scalar (if op == .shr then a / factor else (r.as_overflow (a * factor)).value)
    | .sub => pure (a - b)
    | .mul => pure (a * b)
    | .div => pure (a.tdiv b)
    | .mod => pure (a.tmod b)
    | .lt => return .scalar (if a < b then 1 else 0)
    | .gt => return .scalar (if a > b then 1 else 0)
    | .le => return .scalar (if a ≤ b then 1 else 0)
    | .ge => return .scalar (if a ≥ b then 1 else 0)
    | .eq => return .scalar (if a == b then 1 else 0)
    | .ne => return .scalar (if a != b then 1 else 0)
  unless r.fits n do throw fail
  return .scalar n

-- 只有独立的 L2 声明生成器安装此值调用表。回调拿不到堆、资源名或外部授权。
structure SyntaxState where
  pieces : Array (Array Token) := #[]
  remaining : Nat
  expansion : Nat
  views : Std.HashMap Nat (String × Array Value) := {}

structure SyntaxHost where
  state : SyntaxState
  calls : List (String × (Array Value → StateT SyntaxState (Except String) Value))

structure Execution where
  remaining : Option Nat := none
  fuel : Nat
  events : Option (Array String)
  grants : Option (List String) := none
  syntaxHost : Option SyntaxHost := none

-- 作用域的堆表只暴露根。进入字段时收走该槽及其子树，不返还分配额度；
-- 重新解构时只安装新的可见位置。所有槽都由默认堆提供，不能折叠外部句柄。
inductive Stored where
  | value (v : Value)
  | vacant
  | owned (data : Nat) (children : List Stored)
  deriving Inhabited

structure Frame where
  trees : Std.HashMap Nat (Array Stored) := {}
  -- 本帧及其共享堆子调用中腾空过的槽。同槽再分配不能撤销记录。
  released : Std.HashSet Nat := {}
  -- 句柄槽与可选的输入槽。等待前两端均禁止腾空，移动句柄只改名字。
  pending : List (Nat × Option Nat) := []
  exec : Execution
  stack : List Value := []
  vars : Std.HashMap Nat Value := {}
  result : Option Value := none
  exit : Option Exit := none
  -- 非当前变体的资源位置没有堆实例，只能随整个枚举移动或退出。
  vacant : List Nat := []
  bundle : Option (List (Nat × Ty)) := none
  env : Owner.Env := Owner.empty
  heap : Heap := {}
  width : Nat := 0
  changes : Nat := 0

def pop (f : Frame) : Check (Value × Frame) := do
  let x :: xs := f.stack | throw "内部错误：缺少操作数"
  return (x, {f with stack := xs})

def popInt (f : Frame) : Check (Int × Frame) := do
  let (.scalar x,rest) ← pop f | throw "内部错误：需要标量"
  return (x,rest)

-- 后备存储已按所需对齐建立，以它为相对原点。这里仅用 E 的游标计算，
-- 存活状态由整槽检查器管理，运行时不枚举字节。
def slice? (capacity cursor size alignment : Nat) : Option (Nat × Nat) :=
  let cfg : Arena.Config := ⟨0,capacity⟩
  let start := Arena.offset cfg {Arena.start cfg with cursor} alignment
  if 0 < alignment ∧ 0 < size ∧ start + size ≤ capacity then some (start,start+size) else none

theorem slice_bounds {capacity cursor size alignment first last : Nat}
    (ok : slice? capacity cursor size alignment = some (first,last)) :
    cursor ≤ first ∧ first % alignment = 0 ∧ first < last ∧ last = first + size ∧ last ≤ capacity := by
  unfold slice? at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    let cfg : Arena.Config := ⟨0,capacity⟩
    have bounds := Arena.aligned cfg {Arena.start cfg with cursor} h.1
    exact ⟨bounds.1, by simpa [cfg] using bounds.2, Nat.lt_add_of_pos_right h.2.1, rfl, h.2.2⟩
  · contradiction

-- Buffer 尚未交给类型构造时只可读。用大小和对齐描述全零区间，
-- 不按不可信的 usize 申请宿主内存。底部 6 位记录以 2 为底的对齐指数。
-- 64 位长度和 6 位对齐之上保存当前游标，随原槽移动和交接。
private def layoutBase : Nat := 2 ^ 70

-- 整个查询都在同一帧、同一棵树上完成。只读取已初始化前缀，
-- 不取出原元素，不创建别名所有者，也不把路径存入可返回的值。
def Stored.project? (item : Stored) : Option Nat → Option Stored
  | none => some item
  | some i => match item with
    | .owned _ fields => fields[i]?
    | _ => none

def inspectPath (f : Frame) (xs : Array Stored) : SlotPath → Option Stored
  | [] => none
  | (i,k) :: rest =>
    match f.vars[i]? with
    | some (.scalar n) =>
      if 0 ≤ n then
        match xs[n.toNat]? with
        | some item =>
          if rest.isEmpty then item.project? k
          else match item.project? k with
            | some (.owned _ children) => inspectPath f children.toArray rest
            | _ => none
        | none => none
      else none
    | _ => none

def storageOp (f : Frame) (op : StorageOp) : Check Frame := do
  let push := fun (r : Frame) (n : Int) => {r with stack := .scalar n :: r.stack}
  if let .child x parent := op then
    let some childSlot := f.env x | throw "ARENA: 子块未绑定"
    let some parentSlot := f.env parent | throw "ARENA: 分配器未绑定"
    let line := s!"Depend slot={childSlot} parent={parentSlot}"
    return {f with exec.events := f.exec.events.map (·.push line)}
  let (value,r) ← pop f
  match op, value with
  | .arrayRepeat n _, .scalar v =>
    return {r with stack := .fixedArray n v {} :: r.stack}
  | .arrayGet _, .scalar i =>
    let (.fixedArray n initial edits,r) ← pop r | throw "内部错误：需要定长数组"
    unless 0 ≤ i && i.toNat < n do throw "BOUNDS: 数组索引越界"
    return push r (edits[i.toNat]?.getD initial)
  | .arraySet, .scalar v =>
    let (i,r) ← popInt r
    let (.fixedArray n initial edits,r) ← pop r | throw "内部错误：需要定长数组"
    unless 0 ≤ i && i.toNat < n do throw "BOUNDS: 数组索引越界"
    let next := if v == initial then edits.erase i.toNat else edits.insert i.toNat v
    return {r with stack := .fixedArray n initial next :: r.stack}
  | .reserve, .scalar backing =>
    let (request,r) ← popInt r
    let cursor := backing.toNat / layoutBase
    let layout := backing.toNat % layoutBase
    let alignment := 2 ^ (request.toNat % 64)
    let range := if alignment ≤ 2 ^ (layout % 64) && r.exec.remaining != some 0 then
        slice? (layout / 64) cursor (request.toNat / 64) alignment
      else none
    let (next,event) := match range with
      | some (first,last) => (layout + last * layoutBase,s!"Arena [{first},{last})")
      | none => (backing.toNat,s!"Arena full cursor={cursor}")
    -- write 取走新描述符，branch 取走成功位，剩余请求只在成功臂建槽。
    let r := {r with exec.events := r.exec.events.map (·.push event)}
    return push (push (push r request) (if range.isSome then 1 else 0)) next
  | .packValue fields, .record items =>
    unless items.size == fields.length do throw "内部错误：字段数不匹配"
    let mut bits : Int := 0
    for item in items, (width,_) in fields do
      let .scalar n := item | throw "内部错误：需要标量字段"
      let base : Int := 2 ^ width
      bits := bits * base + n % base
    return push r bits
  | .unpackValue fields, .scalar v =>
    let mut bits := v
    let mut items := []
    for (width,signed) in fields.reverse do
      let base : Int := 2 ^ width
      let n := bits % base
      bits := bits / base
      items := Value.scalar (if signed && n ≥ base / 2 then n - base else n) :: items
    return {r with stack := .record items.toArray :: r.stack}
  | .valid, .scalar v | .request, .scalar v =>
    let (size,r) ← popInt r
    let k := v.toNat.log2
    let valid := size > 0 && v > 0 && k < 64 && v.toNat == 2^k
    if op matches .valid then return push r (if valid then 1 else 0)
    unless valid do throw "LAYOUT: 长度必须为正，对齐须为 2 的幂"
    let events := r.exec.events.map (·.push s!"Request Buffer size={size} align={v}")
    return push {r with exec.events := events} (size * 64 + k)
  | .size, .scalar v => return push r (v.toNat % layoutBase / 64)
  | .alignment, .scalar v => return push r (2 ^ (v.toNat % 64))
  | .byte, .scalar v =>
    let (layout,r) ← popInt r
    if layout.toNat ≥ layoutBase then throw "ARENA: 已划分的后备存储不能当作新块"
    unless 0 ≤ v && v < layout / 64 do throw "BOUNDS: 字节索引越界"
    return push r 0
  | .initialize _ size alignment, .scalar v =>
    let (layout,r) ← popInt r
    if layout.toNat ≥ layoutBase then throw "ARENA: 已划分的后备存储不能当作新块"
    unless layout / 64 ≥ size && 2 ^ (layout.toNat % 64) ≥ alignment do
      throw "LAYOUT: 存储大小或对齐不足"
    return push r v
  | .inspect block path result, .scalar _ =>
    let some slot := f.env block | throw "RESOURCE: 槽位宿主失效"
    let some xs := f.trees[slot]? | throw "BOUNDS: 缺少初始化元素"
    match result, inspectPath f xs path with
    | .payload, some (.owned data _) => return push r (decode data)
    | .absent, some .vacant => return push r 0
    | .field, some (.value v) | .item _, some (.value v) => return {r with stack := v :: r.stack}
    | _,_ => throw "BOUNDS: 槽位路径或载荷无效"
  | _, _ => throw "内部错误：存储操作的载荷类型不匹配"

def popArgs (f : Frame) (count : Nat) : Check (List Value × Frame) := do
  let mut rest := f
  let mut args := []
  for _ in [:count] do
    let (v,r) ← pop rest
    args := v :: args
    rest := r
  return (args,rest)

def tick (f : Frame) : Check Frame := do
  if f.exec.fuel == 0 then throw "LIMIT: 超出解释步数"
  return {f with exec.fuel := f.exec.fuel - 1}

-- 模型通过函数更新有限表。在长循环中定期取有限快照，避免保留整条更新链。
def compact (f : Frame) : Frame := Id.run do
  let ids := Array.range f.width
  let env := ids.map f.env
  let cells := ids.map f.heap.data
  let epochs := ids.map f.heap.epoch
  return {f with
    env := fun x => env[x]?.join
    heap.data := fun s => cells[s]?.join
    heap.epoch := fun s => epochs[s]?.getD 0
    changes := 0}

def liveSlot (f : Frame) (id : Nat) : Check Nat := do
  let some slot := f.env id | throw "TASK: 任务或输入未绑定"
  unless (f.heap.data slot).isSome do throw "TASK: 资源已失效"
  return slot

-- 世代只供 --trace 对照同槽复用，关闭日志时不读取。
private def taskEvents (f : Frame) (action : String) (slot : Nat) :=
  f.exec.events.map fun log => log.push s!"{action} task {slot}@{f.heap.epoch slot}"

def launch (f : Frame) (h : Nat) (src : Option Nat) : Check Frame := do
  let key ← liveSlot f h
  let dep ← src.mapM (liveSlot f)
  if (f.pending.lookup key).isSome then throw "TASK: 重复启动"
  return {f with pending := (key,dep) :: f.pending, exec.events := taskEvents f "Start" key}

def waitTask (f : Frame) (h : Nat) : Check Frame := do
  let key ← liveSlot f h
  let some input := f.pending.lookup key | throw "TASK: 缺少等待义务"
  if let some slot := input then
    unless (f.heap.data slot).isSome do
      throw "TASK: 等待期间输入已经失效"
  return {f with pending := f.pending.filter (·.1 != key), exec.events := taskEvents f "Join" key}

def memory (frame : Frame) (i : Owner.Instr) (label : String) : Check Frame := do
  match i with
  | .move x y =>
    if frame.vacant.contains y then throw "RESOURCE: 覆盖非活跃位置"
    if frame.vacant.contains x then
      if (frame.env y).isSome then throw "RESOURCE: 目标仍有所有者"
      return {frame with vacant := y :: frame.vacant.erase x}
  | .free x =>
    if frame.vacant.contains x then return {frame with vacant := frame.vacant.erase x}
  | .create x .. =>
    if frame.vacant.contains x then throw "RESOURCE: 重复创建"
  | _ => pure ()
  match i with
  | .free x | .write x _ | .move x _ =>
    if !frame.pending.isEmpty then
      let key ← liveSlot frame x
      if frame.pending.any (·.2 == some key) then throw s!"TASK_BUSY: {label}"
      if !(i matches .move ..) && (frame.pending.lookup key).isSome then
        throw "TASK: 任务尚未等待"
  | _ => pure ()
  let (op, f) ← match i with
    | .create x s _ => do
      let (n,f) ← popInt frame
      pure (Owner.Instr.create x s (encode n), {f with width := max f.width (max x s + 1)})
    | .write x _ => do
      let (n,f) ← popInt frame
      pure (Owner.Instr.write x (encode n), f)
    | .move _ y => pure (i,{frame with width := max frame.width (y + 1)})
    | _ => pure (i,frame)
  -- 测试预算只计算活跃对象，排除每帧默认堆的根槽。
  let mut remaining := f.exec.remaining
  match op with
  | .create x .. =>
    if x != 0 then
      if remaining == some 0 then throw s!"OOM: {label} 分配失败"
      remaining := remaining.map (· - 1)
  | .free x =>
    if x != 0 then remaining := remaining.map (· + 1)
  | _ => pure ()
  let some (env,heap) := Owner.evalWith Heap.step f.env f.heap [op]
    | throw s!"RESOURCE: 无法执行 {repr op} ({label})"
  let events := f.exec.events.map fun log => log.push (match op with
    | .create 0 _ _ => "C heap"
    | .create _ _ n => s!"C {label} = {decode n}"
    | .move .. => s!"Move {label}"
    | .read _ => s!"R {label} = {decode heap.acc}"
    | .write _ n => s!"W {label} = {decode n}"
    | .free _ => s!"F {label}")
  let stack := match op with
    | .read _ => .scalar (decode heap.acc) :: f.stack
    | _ => f.stack
  let released := match op with
    | .free x => (f.env x).elim f.released (fun s => f.released.insert s)
    | _ => f.released
  let next := {f with env, heap, stack, released, exec.events := events, exec.remaining := remaining, changes := f.changes + 1}
  return if next.changes ≥ 128 then compact next else next

-- 只有 fresh 请求可改选槽。固定的 create 仍由 Heap.step 拒绝冲突。
def freeSlot (f : Frame) : Nat := Id.run do
  for i in [:f.width] do
    if (f.heap.data i).isNone then return i
  return f.width

-- 非活跃分量只复制占位。活跃分量读取源后创建独立的槽。
def duplicate (f : Frame) (src x : Nat) (fromLabel label : String) : Check Frame := do
  if f.vacant.contains src then return {f with vacant := x :: f.vacant}
  let read ← memory f (.read src) fromLabel
  memory read (.create x (freeSlot read) 0) label

-- 单个活跃字段的移入和槽撤销。检查期间父对象仍在原槽。
def sealField (f : Frame) (parent root id : Nat) : Check (Stored × Frame) := do
  let slot ← liveSlot f id
  if slot == parent || slot == 0 then throw "RESOURCE: 所有权环"
  if f.pending.any (fun (h,b) => h == slot || b == some slot) then
    throw "TASK_BUSY: 不能移入仍被任务使用的对象"
  let some data := f.heap.data slot | throw "RESOURCE: 字段已失效"
  let part := Stored.owned data (f.trees[slot]?.getD #[]).toList
  return (part,{f with
    env := put f.env id none
    heap.data := put f.heap.data slot none
    heap.epoch := put f.heap.epoch slot (f.heap.epoch slot + 1)
    released := f.released.insert slot
    trees := f.trees.erase slot
    changes := f.changes + 1
    exec.events := f.exec.events.map (·.push s!"Move #{id} -> Owned #{root}")})

def sealCell (initial : Frame) (root : Nat) (fields : List (Nat × Ty)) : Check Frame := do
  let parent ← liveSlot initial root
  if initial.trees.contains parent then throw "RESOURCE: 重复初始化 Owned"
  let mut f := initial
  let mut parts := #[]
  for (id,ty) in fields do
    if !ty.resource then
      let some v := f.vars[id]? | throw "RESOURCE: 缺少字段值"
      parts := parts.push (Stored.value v)
    else if f.vacant.contains id then
      f := {f with vacant := f.vacant.erase id}
      parts := parts.push .vacant
    else
      let (part,next) ← sealField f parent root id
      parts := parts.push part
      f := next
  return {f with trees := f.trees.insert parent parts}

def openCell (initial : Frame) (root : Nat) (fields : List (Nat × Ty)) : Check Frame := do
  let parent ← liveSlot initial root
  let some parts := initial.trees[parent]? | throw "RESOURCE: 缺少 Owned 载荷"
  unless fields.length == parts.size do throw "RESOURCE: 解构布局不一致"
  let mut f := {initial with trees := initial.trees.erase parent}
  for (id,ty) in fields, part in parts do
    unless ty.resource == !(part matches .value ..) do throw "RESOURCE: 解构字段类型不匹配"
    if (f.env id).isSome || f.vacant.contains id then throw "RESOURCE: 解构覆盖已有资源"
    match part with
    | .value v => f := {f with vars := f.vars.insert id v}
    | .vacant => f := {f with vacant := id :: f.vacant}
    | .owned data children =>
      let slot := freeSlot f
      let some heap := f.heap.step (.create slot data) | throw "RESOURCE: 字段无法接回"
      f := {f with
        env := put f.env id (some slot)
        heap
        trees := if children.isEmpty then f.trees else f.trees.insert slot children.toArray
        width := max f.width (max id slot + 1)
        changes := f.changes + 1
        exec.events := f.exec.events.map (·.push s!"Move Owned #{root} -> #{id}")}
  return f

-- 枚举内部的占位不能作为独立的资源元素暴露。
def loanPart (l : CellLayout) (part : Option Stored) : Bool :=
  !l.loan || (part matches some (.owned ..))

-- 原始块仍在 E 的堆中。解释器只保存已初始化前缀，用下标访问；
-- 移交整串时不改变元素配额，pop 后旧块不再承担该元素的清理义务。
def elements (f : Frame) (op : ElementOp) (l : CellLayout) : Check Frame := do
  let stride := l.size
  let (block,offset) := match op with
    | .relocate src _ => (src,1)
    | .append x .. | .take x .. | .get x .. | .set x .. | .swapLast x .. => (x,0)
  let some (.scalar raw) := f.stack[offset]? | throw "BUFFER: 缺少布局"
  let slot ← liveSlot f block
  let xs := f.trees[slot]?.getD #[]
  let size := raw.toNat / 64
  unless raw.toNat < layoutBase && l.alignment ≤ 2^(raw.toNat % 64) &&
      Buffer.fits size stride xs.size do throw "BUFFER: 非法布局"
  let note := fun (r : Frame) (msg : String) => {r with exec.events := r.exec.events.map (·.push msg)}
  match op with
  | .relocate _ dst =>
    let target ← liveSlot f dst
    let .scalar layout :: _ := f.stack | throw "BUFFER: 缺少目标布局"
    unless target != slot && !f.trees.contains target && layout.toNat < layoutBase &&
        layout.toNat / 64 > size && layout.toNat % 64 ≥ raw.toNat % 64 do throw "BUFFER: 扩容布局不匹配"
    let trees := (f.trees.erase slot).insert target xs
    return note {f with trees} s!"Buffer grow {size} -> {layout.toNat / 64} count={xs.size}"
  | .append _ item ty =>
    unless Buffer.fits size stride (xs.size + 1) do throw "BOUNDS: 缓冲区已满"
    let r ← sealCell {f with trees := f.trees.erase slot} block [(item,ty)]
    let some #[part] := r.trees[slot]? | throw "BUFFER: 缺少移入的元素"
    return note {r with trees := r.trees.insert slot (xs.push part)} s!"Buffer push index={xs.size}"
  | .take _ item ty _ =>
    let some part := xs.back? | throw "BOUNDS: 空缓冲区"
    unless loanPart l (some part) do throw "BUFFER: 借用的元素必须是完整对象"
    let rest := xs.pop
    let r ← openCell {f with trees := f.trees.insert slot #[part]} block [(item,ty)]
    let trees := if rest.isEmpty then r.trees else r.trees.insert slot rest
    return note {r with trees} s!"Buffer pop index={rest.size}"
  | .swapLast _ index =>
    let some (.scalar i) := f.vars[index]? | throw "BUFFER: 缺少下标"
    unless 0 ≤ i && i.toNat < xs.size do throw "BOUNDS: 元素未初始化"
    unless loanPart l xs[i.toNat]? do throw "BUFFER: 借用的元素必须是完整对象"
    let updated := xs.swapIfInBounds i.toNat (xs.size - 1)
    return note {f with trees := f.trees.insert slot updated} s!"Buffer swap-last index={i}"
  | .set _ index item =>
    let some (.scalar i) := f.vars[index]? | throw "BUFFER: 缺少下标"
    if h : 0 ≤ i ∧ i.toNat < xs.size then
      let .value _ := xs[i.toNat]'h.2 | throw "COPY: 无法覆写资源"
      let some value := f.vars[item]? | throw "BUFFER: 缺少写入的值"
      let updated := xs.set i.toNat (.value value) h.2
      return note {f with trees := f.trees.insert slot updated} s!"Buffer set index={i}"
    throw "BOUNDS: 元素未初始化"
  | .get _ item index =>
    let some (.scalar i) := f.vars[index]? | throw "BUFFER: 缺少下标"
    unless 0 ≤ i && i.toNat < xs.size do throw "BOUNDS: 元素未初始化"
    let some (.value value) := xs[i.toNat]? | throw "COPY: 无法复制资源"
    return {f with vars := f.vars.insert item value}

-- 显式工作表。深度 0 的根交给原有的 F，返回正深度才归还一个子对象的额度。
abbrev Stored.Work := List (List Stored × Nat)

def Stored.step : Stored.Work → Nat × Stored.Work
  | [] => (0,[])
  | ([],depth) :: tail => (depth,tail)
  | (.owned _ sub :: rest,depth) :: tail => (0,(sub,depth+1) :: (rest,depth) :: tail)
  | (_ :: rest,depth) :: tail => (0,(rest,depth) :: tail)

-- 每一步都减少待访问的列表结构。权重只供终止证明，执行时不遍历树来计算它。
private noncomputable def Stored.weight : Stored.Work → Nat
  | [] => 0
  | (xs,_) :: ws => sizeOf xs + 1 + weight ws

private theorem Stored.smaller (w : Work) (h : ¬w.isEmpty) :
    weight (step w).2 < weight w := by
  rcases w with _ | ⟨⟨xs,d⟩,ws⟩
  · contradiction
  cases xs with
  | nil => simp [weight,step]
  | cons x xs => cases x <;> simp [weight,step] <;> omega

-- 保留显式工作表。只有离开一个非根对象时才扣一步、归还一个配额。
def Stored.drain (label : String) (todo : Work) (out : Frame) : Check Frame := do
  if todo.isEmpty then return out
  let depth := (step todo).1
  if depth == 0 then return ← drain label (step todo).2 out
  let f ← tick out
  drain label (step todo).2 {f with
    exec.remaining := f.exec.remaining.map (· + 1)
    exec.events := f.exec.events.map (·.push s!"F {label} child depth={depth}")}
termination_by weight todo
decreasing_by all_goals apply smaller; assumption

def releaseChildren (f : Frame) (id : Nat) (label : String) : Check Frame := do
  let some slot := f.env id | return f
  let some parts := f.trees[slot]? | return f
  Stored.drain label [(parts.toList,0)] {f with trees := f.trees.erase slot}

def finish (f : Frame) : Check Value := do
  unless f.exit == some .returned do throw "内部错误：函数未到达返回出口"
  let some n := f.result | throw "内部错误：函数没有返回值"
  unless f.trees.isEmpty do throw "LEAK: 遗留嵌套所有权"
  unless f.pending.isEmpty do throw "TASK: 遗留未等待的任务"
  unless f.vacant.isEmpty do throw "MATCH: 遗留非活跃位置"
  unless f.stack.isEmpty do throw "内部错误：值栈非空"
  for i in [:f.width] do
    if (f.env i).isSome || (f.heap.data i).isSome then throw s!"LEAK: 槽位或名字 {i} 未清理"
  return n

-- 普通值已按从左到右的顺序求值。进入被调帧时才绑定资源，
-- 调用者暂停执行，子帧只能通过形参名访问传入的槽。
def enter (caller : Frame) (args : List (Passing × Nat)) (cross : Bool) :
    Check (Frame × Frame) := do
  let (values,rest) ← popArgs caller (args.countP (·.1 == .value))
  let mut vals := values
  let mut child : Frame := {exec := caller.exec}
  if cross then
    unless caller.env 0 == some 0 do throw "RESOURCE: 缺少默认堆服务"
    child := {child with trees := caller.trees, pending := caller.pending, heap := caller.heap, width := max caller.width (args.length + 1), changes := caller.changes, env := SHITalgebra.put Owner.empty 0 (some 0)}
  let mut slots : List (Nat × Passing) := []
  for (mode,x) in args, i in [:args.length] do
    let id := i + 1
    if mode.heap then
      if caller.vacant.contains x then
        child := {child with vacant := id :: child.vacant}
        continue
      let some slot := caller.env x | throw "RESOURCE: 实参已移交"
      if slots.any (fun (s,p) => s == slot && (p.exclusive || mode.exclusive)) then
        throw "ALIAS: 独占实参槽重叠"
      slots := (slot,mode) :: slots
      child := {child with env := SHITalgebra.put child.env id (some slot)}
    else
      let v ← if mode == .update then do
          let some val := caller.vars[x]? | throw "RESOURCE: 缺少写回实参"
          pure val
        else do
          let val :: tail := vals | throw "内部错误：缺少普通实参"
          vals := tail
          pure val
      child := {child with vars := child.vars.insert id v}
  return (rest,child)

-- 检查恢复后的名字，并记录新对象和曾移交的槽。共享读不消耗归还名额。
def returnName (caller child out : Frame) (ports handed : List Nat)
    (id : Nat) (seen : List Nat) : Check (List Nat) :=
  if (child.env id).isSome && !ports.contains id then .error "LEAK: 被调者遗留所有者"
  else if (caller.heap.data id).isSome && !handed.contains id &&
      !(caller.heap.data id == child.heap.data id && !child.released.contains id) then
    .error "RESOURCE: 调用改动了未移交的对象"
  else match out.env id with
    | none => .ok seen
    | some slot =>
      if (child.heap.data slot).isNone then .error "RESOURCE: 归还了失效对象"
      else if handed.contains slot || (caller.heap.data slot).isNone then
        if seen.contains slot then .error "ALIAS: 重复归还同一对象"
        else .ok (slot :: seen)
      else .ok seen

def unclaimed (caller child : Frame) (handed seen : List Nat) (s : Nat) : Bool :=
  (child.heap.data s).isSome && ((caller.heap.data s).isNone || handed.contains s) &&
    !seen.contains s

def resume (caller child out : Frame) (ports handed : List Nat) : Check Frame := do
  let width := max out.width child.width
  let mut returned := []
  for id in [:width] do
    returned ← returnName caller child out ports handed id returned
  for slot in [:width] do
    if unclaimed caller child handed returned slot then throw "LEAK: 调用结果未接管"
  let next := {out with
    width, trees := child.trees, pending := child.pending,
    heap := child.heap, released := caller.released ∪ child.released, changes := child.changes + 1}
  return if next.changes ≥ 128 then compact next else next

def leave (caller child : Frame) (args : List (Passing × Nat))
    (output target : Option Nat) (outputs : Option (List (Nat × Ty))) : Check Frame := do
  unless ResultPorts.compatible child.bundle outputs do
    throw "RESOURCE: 复合返回布局不一致"
  let mut out := {caller with exec := child.exec}
  let cross := outputs.isSome || output.isSome || args.any (·.1.heap)
  let mut ports := [0]
  let mut handed := []
  let mut inactive := child.vacant
  for (mode,x) in args, i in [:args.length] do
    let id := i + 1
    if mode == .update then
      let some v := child.vars[id]? | throw "RESOURCE: 缺少写回值"
      out := {out with vars := out.vars.insert x v}
    if mode.heap then
      let old := caller.env x
      if old.isNone && !caller.vacant.contains x then throw "RESOURCE: 缺少原实参"
      if mode.exclusive then handed := old.toList ++ handed
      out := {out with vacant := out.vacant.erase x}
      if mode == .taken then
        out := {out with env := SHITalgebra.put out.env x none}
      else if inactive.contains id then
        if mode == .shared && old.isSome then throw "RESOURCE: 共享实参失效"
        inactive := inactive.erase id
        out := {out with env := SHITalgebra.put out.env x none, vacant := x :: out.vacant}
      else
        let some slot := child.env id | throw "BALANCE: 形参未归还"
        if mode == .shared && some slot != old then throw "RESOURCE: 共享实参被替换"
        ports := id :: ports
        -- 原先未激活的列可以在扫描范围外。写回实际槽时，resume 必须看见这个名字。
        out := {out with env := SHITalgebra.put out.env x (some slot), width := max out.width (x+1)}
  for (src,ty) in child.bundle.getD [], (dst,_) in outputs.getD [] do
    if ty.resource then
      if inactive.contains src then
        inactive := inactive.erase src
        out := {out with vacant := dst :: out.vacant}
      else
        let some slot := child.env src | throw "RESOURCE: 返回字段缺少所有者"
        ports := src :: ports
        out := {out with env := SHITalgebra.put out.env dst (some slot), width := max out.width (dst+1)}
    else
      let some v := child.vars[src]? | throw "RESOURCE: 返回字段缺少值"
      out := {out with vars := out.vars.insert dst v}
  unless inactive.isEmpty do throw "MATCH: 被调者遗留非活跃位置"
  if !cross then
    return {out with stack := (← finish child) :: out.stack}
  unless child.exit == some .returned && child.stack.isEmpty && child.env 0 == some 0 do
    throw "RESOURCE: 调用出口未清理"
  let some val := child.result | throw "内部错误：缺少函数结果"
  if let some src := output then
    let some dst := target | throw "RESOURCE: 缺少结果位置"
    let some slot := child.env src | throw "RESOURCE: 缺少结果对象"
    ports := src :: ports
    out := {out with env := SHITalgebra.put out.env dst (some slot), width := max out.width (dst+1)}
  else if outputs.isNone then out := {out with stack := val :: out.stack}
  resume caller child out ports handed

def syntaxCall? (p : Procedure) (child : Frame) : Check (Option Frame) := do
  let some host := child.exec.syntaxHost | return none
  let some call := host.calls.lookup p.name | return none
  unless p.modes.all (· == .value) && p.output.isNone do throw "L2: 编译器调用只接受普通值"
  let mut args := #[]
  for i in [:p.arity] do
    let some v := child.vars[i+1]? | throw "L2: 缺少编译器调用参数"
    args := args.push v
  let (v,state) ← (call args).run host.state
  return some {child with result := some v, exit := some .returned, exec.syntaxHost := some {host with state}}

def executeOp (ps : Array Procedure) (depth : Nat) (call : Code → Frame → Check Frame)
    (initial : Frame) (op : Op) : Check Frame := do
  let mut f := initial
  match op with
  | .text (.literal s) => f := {f with stack := .bytes s.toUTF8 :: f.stack}
  | .text .length =>
    let (.bytes data,rest) ← pop f | throw "内部错误：需要 Str"
    f := {rest with stack := .scalar data.size :: rest.stack}
  | .text .byteAt =>
    let (i,r) ← popInt f
    let (.bytes data,rest) ← pop r | throw "内部错误：需要 Str"
    unless 0 ≤ i && i.toNat < data.size do throw "BOUNDS: Str 字节下标越界"
    f := {rest with stack := .scalar data[i.toNat]!.toNat :: rest.stack}
  | .push x => f := {f with stack := .scalar x :: f.stack}
  | .get id =>
    let some x := f.vars[id]? | throw "内部错误：未初始化的标量"
    f := {f with stack := x :: f.stack}
  | .set id =>
    let (x,rest) ← pop f
    f := {rest with vars := rest.vars.insert id x}
  | .convert r =>
    let (x,rest) ← popInt f
    f := {rest with stack := overflowValue (r.as_overflow x) :: rest.stack}
  | .floating t op =>
    let (arg,rest) ← popInt f
    let x := Float.ofBits arg.toNat.toUInt64
    match op with
    | .binary k =>
      let (a,tail) ← popInt rest
      f := {tail with stack := (← floatBinary t k (Float.ofBits a.toNat.toUInt64) x) :: tail.stack}
    | .ofInt =>
      f := {rest with stack := floatResult arg.toInt64.toFloat :: rest.stack}
    | .toInt =>
      unless x ≥ -9223372036854775808.0 && x < 9223372036854775808.0 do
        throw (t.error "OVERFLOW: f64 超出 i64 转换范围")
      f := {rest with stack := .scalar x.toInt64.toInt :: rest.stack}
    | .finite =>
      f := {rest with stack := .scalar (if x.isFinite then 1 else 0) :: rest.stack}
  | .binary t op r =>
    let (b,rest) ← popInt f
    let (a,rest) ← popInt rest
    f := {rest with stack := (← binary t op r a b) :: rest.stack}
  | .ret =>
    let (x,rest) ← pop f
    f := {rest with result := some x}
  | .host s active =>
    let some grants := f.exec.grants | throw s!"L2: 禁止外部调用 {s.symbol}"
    if active.any (f.vacant.contains ·) then return f
    if let some id := active then
      if (f.env id).isNone then throw s!"RESOURCE: 清理 {s.symbol} 时句柄无效"
    unless s.caps.all (grants.contains ·) do throw s!"CAPABILITY: 未授权 {s.symbol}"
    if s.model.isEmpty then throw s!"UNBOUND_FFI: {s.symbol} 没有模拟实现"
    if s.sync then f ← waitTask f (active.getD 1)
    let event := s!"FFI {s.symbol}"
    f := {f with exec.events := f.exec.events.map (·.push event)}
  | .launch h input =>
    -- 静态摘要覆盖全部借读端口。未选中的枚举分支只有占位，没有运行时槽。
    f ← launch f h (input.filter fun id => !f.vacant.contains id)
  | .acquire x _ label => f ← memory f (.create x (freeSlot f) 0) label
  | .seal root fields => f ← sealCell f root fields
  | .openCell root fields _ => f ← openCell f root fields
  | .mem i label =>
    if let .free x := i then f ← releaseChildren f x label
    f ← memory f i label
  | .port _ => pure ()
  | .gather fields => f := {f with bundle := some fields}
  | .invoke t args target outputs _ =>
    let some p := ps.find? (·.name == t.text) | throw (t.error "函数不存在")
    unless args.map Prod.fst == p.modes && target.isSome == p.output.isSome do
      throw (t.error "RESOURCE: 调用点与函数契约不一致")
    if depth ≥ 128 then throw (t.error "LIMIT: 调用过深")
    let (caller,child) ← enter f args (outputs.isSome || p.output.isSome || args.any (·.1.heap))
    let child := {child with exec.events := child.exec.events.map (·.push s!"Call {p.name}")}
    let done ← match ← syntaxCall? p child with
      | some frame => pure frame
      | none => call p.code child
    f ← leave caller done args p.output target outputs
    f := {f with exec.events := f.exec.events.map (·.push s!"Return {p.name}")}
  | .vacant x _ =>
    if f.vacant.contains x || (f.env x).isSome then throw "MATCH: 位置重复"
    f := {f with vacant := x :: f.vacant}
  | .duplicate src x _ fromLabel label => f ← duplicate f src x fromLabel label
  | .fresh x _ label => f ← memory f (.create x (freeSlot f) 0) label
  | .elements op layout => f ← elements f op layout
  | .storage op => f ← storageOp f op
  | .available =>
    let ok := if f.exec.remaining == some 0 then 0 else 1
    f := {f with stack := .scalar ok :: f.stack}
  | .drop => f := (← pop f).2
  | .pack count =>
    let (args,rest) ← popArgs f count
    f := {rest with stack := .record args.toArray :: rest.stack}
  | .field i =>
    let (.record fields,rest) ← pop f | throw "内部错误：需要结构体"
    let some field := fields[i]? | throw "内部错误：字段不存在"
    f := {rest with stack := field :: rest.stack}
  | .inactive ids =>
    unless ids.all f.vacant.contains do throw "MATCH: 非活动分支含有效资源"
  | .worker _ n => f := {f with stack := .closure n [] :: f.stack}
  | .function n count =>
    let (bound,caller) ← popArgs f count
    f := {caller with stack := .closure n bound :: caller.stack}
  | .apply t count =>
    let (args,rest) ← popArgs f count
    let (.closure name bound,caller) ← pop rest | throw (t.error "调用目标不是函数")
    let some p := ps.find? (·.name == name) | throw (t.error "函数不存在")
    let allArgs := bound ++ args
    if allArgs.length < p.arity then
      f := {caller with stack := .closure name allArgs :: caller.stack}
    else
      if allArgs.length != p.arity then throw (t.error "ARITY: 参数过多")
      if depth ≥ 128 then throw (t.error "LIMIT: 调用过深")
      let mut child : Frame := {exec := caller.exec}
      for arg in allArgs, i in [:p.arity] do
        child := {child with vars := child.vars.insert (i + 1) arg}
      child ← match ← syntaxCall? p child with
        | some frame => pure frame
        | none => call p.code child
      let val ← finish child
      f := {caller with exec := child.exec, stack := val :: caller.stack}
  return f

def popCond (f : Frame) : Check (Bool × Frame) := do
  let (cond,rest) ← popInt f
  return (cond != 0,rest)

def executeFrame (step : Frame → Op → Check Frame) (code : Code) (initial : Frame) :
    Check Frame := do
  let (f,exit) ← Drive.run tick popCond step initial.exec.fuel code initial
  return {f with exit}

-- 调用深度与控制流的步数预算分开计量。第 128 层仍能执行，但不能继续调用。
def executeBudget (ps : Array Procedure) (depth : Nat) : Nat → Code → Frame → Check Frame
  | 0, _, _ => throw "LIMIT: 调用过深"
  | n+1, code, initial =>
    executeFrame (executeOp ps depth (executeBudget ps (depth+1) n)) code initial

def executeCode (ps : Array Procedure) (depth : Nat) : Code → Frame → Check Frame :=
  executeBudget ps depth (129 - depth)

end Run

def interpret (ps : Array Procedure) (traceEvents := false) (fuel := 1000000)
    (heapLimit : Option Nat := none) (grants : List String := []) : Check Output := do
  Boundary.authorize ps grants
  let some p := ps.find? (·.name == "main") | throw "缺少 main"
  let exec := Run.Execution.mk heapLimit fuel (if traceEvents then some #[] else none) (some grants) none
  let f ← Run.executeCode ps 1 p.code {exec}
  let .scalar value ← Run.finish f | throw "入口未返回整数"
  if f.exec.remaining != heapLimit then throw "LEAK: 分配预算未恢复"
  return ⟨value,f.exec.events.getD #[]⟩

end Accord
