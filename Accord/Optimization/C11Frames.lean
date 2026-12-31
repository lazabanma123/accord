import Accord.IR.Plan

/-! C11 后端的普通局部值槽。资源、参数、逻辑投影和源程序都沿用原编号。 -/
namespace Accord.C11.Frames

-- 收集和重写使用同一个遍历，避免漏记调用的写回参数或复合结果。
private def visitOp {m : Type → Type} [Monad m] (v : Nat → m Nat) (op : Op) : m Op := do
  let field := fun (id : Nat) (ty : Ty) => if ty.resource then pure id else v id
  let fields := fun (xs : List (Nat × Ty)) => xs.mapM fun (id, ty) => do
    return (← field id ty, ty)
  match op with
  | .get id => return .get (← v id)
  | .set id => return .set (← v id)
  | .invoke t args dst outs slots =>
    let args ← args.mapM fun (mode,id) => do
      if mode == .update then return (mode, ← v id)
      return (mode,id)
    return .invoke t args dst (← outs.mapM fields) slots
  | .gather xs => return .gather (← fields xs)
  | .seal r xs => return .seal r (← fields xs)
  | .openCell r xs slots => return .openCell r (← fields xs) slots
  | .storage (.inspect root path result) =>
    let path ← path.mapM fun (i,col) => do return (← v i,col)
    return .storage (.inspect root path result)
  | .elements e l =>
    let e ← match e with
      | .append x y ty => pure (ElementOp.append x (← field y ty) ty)
      | .take x y ty slot => pure (ElementOp.take x (← field y ty) ty slot)
      | .get x y i => pure (ElementOp.get x (← v y) (← v i))
      | .set x i y => pure (ElementOp.set x (← v i) (← v y))
      | .swapLast x i => pure (ElementOp.swapLast x (← v i))
      | .relocate .. => pure e
    return .elements e l
  | .host .. | .acquire .. | .push .. | .binary .. | .text .. | .floating .. | .convert .. | .function ..
  | .worker .. | .launch .. | .inactive .. | .apply .. | .port .. | .pack .. | .field ..
  | .drop | .available | .storage .. | .ret | .mem .. | .vacant .. | .fresh ..
  | .duplicate .. => return op

-- 同一条指令的输入、输出同时占位。将循环整体视作一个点，覆盖全部回边。
private def visit {m : Type → Type} [Monad m] (v : Nat → m Nat) (advance : m Unit) :
    Code → m Code
  | .block xs => do
    return .block (← xs.mapM fun op => do
      advance
      visitOp v op)
  | .seq a b => do return .seq (← visit v advance a) (← visit v advance b)
  | .branch a b => do return .branch (← visit v advance a) (← visit v advance b)
  | .loop test body => do
    advance
    return .loop (← test.mapM (visitOp v)) (← visit v (pure ()) body)
  | .exit e => pure (.exit e)

private structure Uses where
  points : Array (List Nat) := #[]
  last : Std.HashMap Nat Nat := {}

private def touch (arity id : Nat) : StateM Uses Nat := do
  if id > arity then
    modify fun s =>
      let i := s.points.size - 1
      { points := s.points.modify i (id :: ·), last := s.last.insert id i }
  return id

-- 依次分配闭区间 [第一次读写, 最后一次读写]。提前返回时仍由 ac_done
-- 清理每个物理槽；复用时先走 store 的 ac_drop，旧值不会重复释放。
def compact (p : Procedure) : Procedure := Id.run do
  let advance : StateM Uses Unit := modify fun s => {s with points := s.points.push []}
  let (_,uses) := (visit (touch p.arity) advance p.code).run {}
  let mut slots : Std.HashMap Nat Nat := {}
  let mut expires := uses.last
  let mut free := []
  let mut next := p.arity + 1
  for point in uses.points, i in [:uses.points.size] do
    for id in point do
      unless slots.contains id do
        match free with
        | slot :: rest =>
          slots := slots.insert id slot
          free := rest
        | [] =>
          slots := slots.insert id next
          next := next + 1
    for id in point do
      if expires[id]? == some i then
        free := slots[id]! :: free
        expires := expires.erase id
  let rename := fun (id : Nat) => slots.getD id id
  -- 一个物理槽在任一生存区间容纳过通用值，所有读写就必须保留引用管理。
  let mut ids := p.numbers.ids.filter (· ≤ p.arity)
  for (id,slot) in slots do
    if p.numbers.ids.contains id then ids := ids.insert slot
  for (id,slot) in slots do
    unless p.numbers.ids.contains id do ids := ids.erase slot
  return {p with code := visit (m := Id) rename () p.code, numbers := {p.numbers with ids}}

end Accord.C11.Frames
