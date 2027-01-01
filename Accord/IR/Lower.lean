import Accord.IR.Lower.Procedure
import Accord.IR.Lower.Views
import Accord.IR.Allocation
import Accord.IR.Loans
import Accord.IR.Logic
import Accord.Frontend.Parent
import Accord.Frontend.Projections

/-! 降级入口。展开模块、生成或复用过程，再统一检查分配器依赖、借用、资源投影和逻辑契约。 -/
namespace Accord
open Lower

-- 与普通表达式共用名字解析、整数宽度和调用类型检查。旧值有独立的逻辑位置。
private partial def logicalExpr (post : Bool) : Expr → Check Expr
  | .call t args => do
    if t.text == "old" then
      let #[.var x] := args | throw (t.error "LIR: old 需要形参名")
      unless post do throw (t.error "LIR: old 只能在出口使用")
      return .var {x with text := "#old." ++ x.text}
    return .call t (← args.mapM (logicalExpr post))
  | .binary t a b => do
    if t.shortCircuit then throw (t.error "LIR: 值契约不支持短路分支")
    return .binary t (← logicalExpr post a) (← logicalExpr post b)
  | .byte t b => pure (.byte t b)
  | .num t n => pure (.num t n)
  | .bool t v => pure (.bool t v)
  | .var x => pure (.var x)
  | _ => throw "LIR: 契约只支持整数和 Bool"

private def lowerClause (fs : Module) (modes : Modes) (f : Func) (cl : Clause)
    (post : Bool) : Check (List Op) := do
  let fs := {fs with privateFields := fs.hiddenFields f}
  let mut c : Context := {modes}
  for (x,a) in f.params do c := (← c.bind x a).1
  let t := cl.keyword
  if post then
    c := (← c.bind {t with text := "out"} f.result).1
    for (x,a) in f.params do c := (← c.bind {x with text := "#old." ++ x.text} a).1
  condition fs c t (← logicalExpr post cl.expr)

-- 保留每个 Token 的文件、行列，避免把原位置的诊断和运行时检查带到新源码中。
deriving instance BEq for WordSize, IntTarget, Token, Expr, MatchBinding, Stmt, Handle, External, Clause,
  ReleasePlan, Func, RecordDef, EnumDef, Interface, Implementation, CLayoutDecl, Module

/-- 只保存上一轮展开后的函数体和未经分配、借用处理的过程。 -/
structure LowerCache where
  private mk ::
  private context : Module
  private modes : Modes
  private entries : Array (Array Stmt × Procedure)

def LowerCache.empty : LowerCache := ⟨{},[],#[]⟩

instance : Inhabited LowerCache := ⟨.empty⟩

private def compileCore (fs : Module) (entry : Bool) (cache : Option LowerCache) :
    Check (CheckedProcedures × LIR.Specs × LowerCache × Nat × Nat) := do
  -- 直接从 Parse.program 进入时也必须核验清理函数和交接契约。
  let fs ← Foreign.prepare fs
  let mut out := #[]
  validateRecords fs
  TypedTask.validate fs
  for f in fs.funcs do checkResolved f.name f.signature
  let fs ← Projections.run fs
  let (fs,parentTickets) ← Parent.run fs
  let (fs,modes) ← Expand.runWithModes fs parentTickets
  let (fs,modes) ← Views.run fs modes
  -- lowerProcedure 只读取当前函数的函数体。其他声明按原顺序保留，包括
  -- 特化、布局、模块可见性和 FFI 契约。普通编译不构造缓存键或保存过程。
  let context := if cache.isSome then
      {fs with funcs := fs.funcs.map fun f => {f with body := #[]}}
    else fs
  let previous := match cache with
    | some c => if c.modes == modes && c.context == context then c.entries else #[]
    | none => #[]
  let mut reused := 0
  let hidden := fs.funcs.toList.filterMap fun f =>
    if f.libraryPrivate then f.library.map (f.name.text,·) else none
  for f in fs.funcs do
    if out.any (fun (p : Procedure) => p.name == f.name.text) then
      throw (f.name.error "DUPLICATE: 函数重名")
    if fs.libraries.contains "platform.bytes" then ByteView.validate f
    let hit := previous[out.size]?.filter (fun (body,_) => body == f.body)
    if hit.isSome then reused := reused + 1
    let p ← match hit with
      | some (_,p) => pure p
      | none =>
        match lowerProcedure fs modes f with
        | .ok p => pure p
        | .error err =>
          let some t := f.instantiatedAt | throw err
          throw (err ++ s!"\n  {t.location}: 实例化 {f.name.text}")
    checkAccess f p hidden
    out := out.push p
  -- 只缓存未经模块级重排的过程。无论是否复用，都要重新核对整组过程。
  let next := if cache.isSome then
      LowerCache.mk context modes (Array.zipWith (fun f p => (f.body,p)) fs.funcs out)
    else LowerCache.empty
  out ← Allocation.check out
  out ← Loans.check fs out
  let checked ← checkProcedures out
  let specs ← LIR.collect fs out (lowerClause fs modes)
  LIR.check specs out
  if entry then
    let main ← findFn fs ⟨"main",1,1,"",false⟩
    unless main.widths.isEmpty && main.params.isEmpty && main.result == .i32 do
      throw (main.name.error "入口应为 fn main = () -> i32")
  return (checked,specs,next,reused,fs.funcs.size - reused)

def compileChecked (fs : Module) (entry := true) : Check (CheckedProcedures × LIR.Specs) := do
  let (checked,specs,_,_,_) ← compileCore fs entry none
  return (checked,specs)

/-- 复用相同上下文中的单个过程，仍完整检查组装结果。只在成功时返回新缓存、
    复用数和重新降级数。宿主授权由调用方按本次请求另行检查。 -/
def compileCached (fs : Module) (entry : Bool) (cache : LowerCache) :
    Check (CheckedProcedures × LIR.Specs × LowerCache × Nat × Nat) :=
  compileCore fs entry (some cache)

def compileWithLogic (fs : Module) (entry := true) : Check (Array Procedure × LIR.Specs) := do
  let (checked,specs) ← compileChecked fs entry
  return (checked.items,specs)

-- 只有逻辑义务全部通过才擦除摘要。执行器只接收普通过程。
def compile (fs : Module) (entry := true) : Check (Array Procedure) := do
  return (← compileWithLogic fs entry).1

end Accord
