import Accord.IR.Plan

/-! 从已检查的代码收集宿主依赖。遍历实际调用、函数值与自动生成的清理。 -/
namespace Accord.Boundary

structure Summary where
  capabilities : List String := []
  trusted : List String := []
  alloc : Bool := false
  deriving Inhabited, Repr, BEq

private structure Work where
  todo : List String
  hosts : List External := []
  alloc : Bool := false

private def inspect (w : Work) : Op → Work
  | .host spec _ => {w with hosts := spec :: w.hosts}
  | .function n _ | .worker _ n => {w with todo := n :: w.todo}
  | .invoke t .. => {w with todo := t.text :: w.todo}
  | .fresh .. | .duplicate .. | .available => {w with alloc := true}
  | _ => w

private def scan (w : Work) : Code → Work
  | .block ops => ops.foldl inspect w
  | .seq a b | .branch a b => scan (scan w a) b
  | .loop test b => scan (test.foldl inspect w) b
  | .exit _ => w

-- 编辑器只需每个过程的直接依赖。沿用授权时的扫描，包含函数值、工作函数与清理。
def direct (p : Procedure) : List String × List External × Bool :=
  let w := scan {todo := []} p.code
  (w.todo.reverse.eraseDups, w.hosts.reverse, w.alloc)

def summarize (ps : Array Procedure) (entry := "main") (m : Module := {}) : Summary := Id.run do
  let mut w : Work := {todo := [entry]}
  let mut seen := []
  while !w.todo.isEmpty do
    let n :: rest := w.todo | break
    w := {w with todo := rest}
    if seen.contains n then continue
    seen := n :: seen
    -- 公开的高阶形参可能分配，维持未特化摘要的保守上界。
    if let some f := m.funcs.find? (·.name.text == n) then
      if f.params.any (fun (_,a) => a matches .arrow ..) then w := {w with alloc := true}
    if let some p := ps.find? (·.name == n) then w := scan w p.code
  return ⟨(w.hosts.flatMap External.caps).eraseDups.mergeSort,
          (w.hosts.map External.symbol).eraseDups.mergeSort,w.alloc⟩

def Summary.needs (s : Summary) :=
  ((if s.alloc then "Alloc" :: s.capabilities else s.capabilities).eraseDups).mergeSort

-- 授权检查与导出摘要分开。显式 FFI 能力即使名为 Alloc 也需要用户授权。
def authorize (ps : Array Procedure) (grants : List String) : Check Unit := do
  let missing := (summarize ps).capabilities.filter (!grants.contains ·)
  if !missing.isEmpty then throw s!"CAPABILITY: 未授权 {String.intercalate ", " missing}"

end Accord.Boundary
