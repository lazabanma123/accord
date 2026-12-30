import Accord.Frontend.Modes

/-! ByteView 只在 C 调入时获得。沿用不透明资源端口，使用源码不可声明的
    清理标识来区分普通句柄。借用端口在返回时注销，永不获取底层存储的所有权。 -/
namespace Accord.ByteView

def handle : Handle :=
  ⟨⟨"ByteView",1,1,"std.platform.bytes",false⟩,⟨"#borrowed",1,1,"std.platform.bytes",false⟩,false⟩

def ty := Ty.handle handle.name.text handle.release.text

partial def contains : Ty → Bool
  | .arrow args r => contains r || args.any contains
  | .cell a => contains a
  | .applied _ args => args.any contains
  | a => a == ty

inductive Action where
  | len | address | read | write | visit (write : Bool)
  deriving Inhabited, BEq

-- 生成器只接通完整的端口契约。普通用户的同名外部声明不能取得库原语身份。
def action? (f : Func) : Option Action := do
  let s ← f.ffi
  guard (s.symbol == f.name.text && !s.sync && s.depends.isNone && s.model.isEmpty)
  let u := Ty.integer .usize
  let args := f.params.toList.map Prod.snd
  let check := fun (tail : List Ty) result mode =>
    args == ty :: tail && f.result == result && s.modes == mode :: tail.map (fun _ => Passing.value)
  if f.library == some "platform.bytes" && s.caps.isEmpty then
    match s.symbol with
    | "bytes_len" => guard (check [] u .shared); return .len
    | "bytes_address" => guard (check [] u .shared); return .address
    | "bytes_get" => guard (check [u] u .shared); return .read
    | "bytes_set" => guard (check [u,u] .unit .owned); return .write
    | _ => none
  else
    guard (s.caps == ["ByteVisit"])
    if check [u,u] .unit .owned then return .visit true
    guard (check [u,u] .unit .shared)
    return .visit false

def validate (f : Func) : Except String Unit := do
  let fail := fun (t : Token) msg => t.error s!"BYTE_VIEW: {msg}"
  if contains f.result || f.outputs.any (·.any contains) then
    throw (fail f.name "不能返回 C 调用期间的临时借用")
  if f.ffi.isSome then
    if f.params.any (contains ·.2) && (action? f).isNone then
      throw (fail f.name "宿主访问仅允许 (shared 或 writeback ByteView, usize, usize) -> () with ByteVisit")
    return
  for (x,t) in f.params do
    if !contains t then continue
    unless t == ty && (f.intents.lookup x.text).any (· != .byValue) do
      throw (fail x "只允许 ref ByteView 或 mut ByteView 形参")

end Accord.ByteView
