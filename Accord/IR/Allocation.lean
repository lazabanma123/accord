import Accord.IR.Plan
import Accord.IR.TypedTask
import SHITalgebra.Core.E.DepPartial

/-! 在整槽投影上恢复分配器依赖。帧内用当前绑定编号表示端点。
    跨调用只导出形参和结果列的关系，不展开调用树，不读取运行期槽号。 -/
namespace Accord.Allocation
open SHITalgebra
open Owner.Bundle (Links)

private structure Facts where
  edges : Links := []       -- 子块 → 当前后备存储
  sources : Links := []     -- 当前资源可能携带哪个形参的外部依赖
  deriving Inhabited

private def Facts.join (a b : Facts) : Facts :=
  ⟨(a.edges ++ b.edges).eraseDups, (a.sources ++ b.sources).eraseDups⟩

private def Facts.sub (a b : Facts) :=
  a.edges.all b.edges.contains && a.sources.all b.sources.contains

private def Facts.remove (s : Facts) (x : Nat) : Facts :=
  ⟨s.edges.filter (·.1 != x), s.sources.filter (·.1 != x)⟩

private def Facts.move (s : Facts) (x y : Nat) : Facts :=
  let rename := fun z => if z == x then y else z
  ⟨s.edges.map fun (c,p) => (rename c,rename p), s.sources.map fun (c,i) => (rename c,i)⟩

-- 只把外部依赖复制到新所有者。解构时保守分给每个间接字段。
private def Facts.inheritFrom (s base : Facts) (x y : Nat) : Facts :=
  let lift := fun (xs : Links) => xs.filterMap fun (c,p) => if c == x then some (y,p) else none
  s.join ⟨lift base.edges,lift base.sources⟩

private structure Summary extends Facts where
  replaced : List Nat := []
  deriving Inhabited

private abbrev Summaries := List (String × Summary)

private structure Context where
  summaries : Summaries
  proc : Procedure
  strict : Bool

private structure State extends Facts where
  outputs : List Nat := []
  deriving Inhabited

-- 每条边的两个端点此刻均存活。模拟仅移走 x 后的存活位。
private def removable (ctx : Context) (s : Facts) (x : Nat) (label : String) : Check Unit := do
  if ctx.strict && !Owner.Bundle.valid s.edges {live := (· != x)} then
    throw s!"ARENA_ESCAPE: {ctx.proc.name} 不能释放或替换 {label}，仍有存活的子资源"

-- 摘要的 1..arity 表示写回形参，其后是返回列。只有调用内新建的边
-- 才用两端的位置。原有依赖必须从调用前的实参读取。
private def invoke (ctx : Context) (s : Facts) (t : Token) (args : List (Passing × Nat))
    (dst : Option Nat) (fields : Option (List (Nat × Ty))) : Check Facts := do
  let some info := ctx.summaries.lookup t.text | throw (t.error "ARENA: 缺少调用摘要")
  let ids := args.map Prod.snd
  let ports := ids ++ dst.toList ++ (fields.getD []).map Prod.fst
  let dest := fun i => match ports[i-1]? with
    | some x => Except.ok x
    | none => Except.error (t.error "ARENA: 分配器依赖与返回列不匹配")
  let mut out := s
  for (mode,x) in args, i in [:args.length] do
    if mode == .taken || info.replaced.contains (i+1) then
      removable ctx s x (t.error "移交分配器")
    if mode == .taken || mode == .owned then out := out.remove x
  for (col,i) in info.sources do
    out := out.inheritFrom s (← dest i) (← dest col)
  let edges ← info.edges.mapM fun (c,p) => do return (← dest c,← dest p)
  return out.join ⟨edges, []⟩

private def step (ctx : Context) (s : State) (op : Op) : Check State := do
  let mut f := s.toFacts
  match op with
  | .storage (.child x parent) => f := {f with edges := (x,parent) :: f.edges}
  | .storage (.initialize x ..) => removable ctx f x "后备存储"
  | .mem (.move x y) _ => f := f.move x y
  | .retire x label | .mem (.free x) label =>
    removable ctx f x label
    -- 求摘要时尚未重排清理。父子都在本段退出时，先忘掉父端，
    -- 最终复核会在每次释放前检查，禁止任何子对象越界。
    f := f.remove x
    if !ctx.strict then f := {f with edges := f.edges.filter (·.2 != x)}
  | .inactive ids => for x in ids do f := f.remove x
  | .invoke t args dst fields => f ← invoke ctx f t args dst fields
  | .gather fields => return {s with outputs := fields.map Prod.fst}
  | .elements (.append root x ty) _ =>
    if ty.resource then
      removable ctx f x "移入缓冲区"
      f := (f.inheritFrom f x root).remove x
  | .elements (.take root x ty) _ =>
    if ty.resource then f := f.inheritFrom f root x
  | .elements (.relocate src dst) _ => f := f.inheritFrom f src dst
  | .seal root fields =>
    for (x,ty) in fields do
      if ty.resource then
        removable ctx f x "打包字段"
        f := (f.inheritFrom f x root).remove x
  | .openCell root fields =>
    for (x,ty) in fields do
      if ty.resource then f := f.inheritFrom f root x
  | _ => pure ()
  return {s with toFacts := f}

private def exportFacts (ctx : Context) (s : State) : Check Facts := do
  let pos := fun x => do
    if let some i := s.outputs.idxOf? x then return ctx.proc.arity + 1 + i
    guard (ctx.proc.modes[x-1]? == some .owned)
    return x
  let mut edges := []
  for (c,p) in s.edges do
    let some a := pos c | throw s!"ARENA_ESCAPE: {ctx.proc.name} 的子资源没有交接位置"
    let some b := pos p | throw s!"ARENA_ESCAPE: {ctx.proc.name} 需要同时交接后备存储"
    edges := (a,b) :: edges
  return ⟨edges,s.sources.filterMap fun (c,i) => (pos c).map (·,i)⟩

-- 仅重排相邻的普通释放。不能跨越回调、写操作或其他可观察操作。
private def block (ctx : Context) (start : State) (ops : List Op) : Check (State × List Op) := do
  let mut rest := ops
  let mut s := start
  let mut out := #[]
  while !rest.isEmpty do
    let o :: tail := rest | break
    if ctx.strict && !s.edges.isEmpty && (o matches .mem (.free _) _) then
      let run := rest.takeWhile fun op => op matches .mem (.free _) _
      let names := run.filterMap fun op => match op with
        | .mem (.free x) _ => some (x,op)
        | _ => none
      let some order := E.Dep.Flow.Partial.schedule s.edges (names.map Prod.fst)
        | throw "ARENA_ORDER: 找不到共同清理顺序"
      for id in order do
        let some op := names.lookup id | throw "ARENA_ORDER: 缺少清理指令"
        s ← step ctx s op
        out := out.push op
      rest := rest.drop run.length
    else
      s ← step ctx s o
      out := out.push o
      rest := tail
  return (s,out.toList)

private structure Flow where
  code : Code
  fall : Option State
  exports : Facts := {}

private def loopEdge (ctx : Context) (head : Option State) (s : State) : Check Unit := do
  if ctx.strict && !head.any (fun h => s.sub h.toFacts) then
    throw s!"ARENA_BALANCE: {ctx.proc.name} 的循环改变了外层的分配器依赖"

private def scan (ctx : Context) (s : State) (head : Option State) : Code → Check Flow
  | .block ops => do
    let (out,code) ← block ctx s ops
    return ⟨.block code,some out,{}⟩
  | .exit .returned => do return ⟨.exit .returned,none,← exportFacts ctx s⟩
  | .exit dest => do loopEdge ctx head s; return ⟨.exit dest,none,{}⟩
  | .seq a b => do
    let l ← scan ctx s head a
    let some mid := l.fall | return l
    let r ← scan ctx mid head b
    return ⟨.seq l.code r.code,r.fall,l.exports.join r.exports⟩
  | .branch a b => do
    let l ← scan ctx s head a
    let r ← scan ctx s head b
    let fall := match l.fall, r.fall with
      | some x, some y => some {x with toFacts := x.join y.toFacts}
      | x, y => x <|> y
    return ⟨.branch l.code r.code,fall,l.exports.join r.exports⟩
  | .loop test body => do
    let start ← test.foldlM (step ctx) s
    loopEdge ctx (some s) start
    let inner ← scan ctx start (some s) body
    if let some back := inner.fall then loopEdge ctx (some s) back
    return ⟨.loop test inner.code,some s,inner.exports⟩

-- 写回参数可以推进游标。若函数可能换掉整个对象，调用者须先收回旧子块。
private def preserves (ctx : Context) (id : Nat) : Bool :=
  ctx.proc.code.allOps fun op => match op with
    | .retire x _ | .mem (.move x _) _ | .mem (.free x) _ | .openCell x _ => x != id
    | .seal _ fields => !fields.any (·.1 == id)
    | .invoke t args .. =>
      let replaced := ((ctx.summaries.lookup t.text).getD {}).replaced
      !args.zipIdx.any fun ((mode,x),i) => x == id && (mode == .taken || replaced.contains (i+1))
    | .host _ none => false
    | _ => true

private def analyze (ctx : Context) : Check (Code × Summary) := do
  let p := ctx.proc
  let mut inputs := []
  let mut replaced := []
  for mode in p.modes, i in [:p.arity] do
    if mode == .taken || mode == .owned then inputs := (i+1,i+1) :: inputs
    if mode == .owned && !preserves ctx (i+1) then replaced := (i+1) :: replaced
  let start : State := {sources := inputs,outputs := p.output.toList}
  let result ← scan ctx start none p.code
  -- 工作函数的同步摘要只描述完成时的结果。即使它最终消耗所有输入，
  -- 从启动到等待之间，任务仍依赖各移入子块的后备存储。
  let mut exports := result.exports
  if (TypedTask.start? p.name).isSome then
    for mode in p.modes, i in [:p.arity] do
      if mode == .taken then
        exports := exports.join {sources := [(p.arity+1,i+1)]}
  return (result.code,⟨exports,replaced⟩)

-- 只为实际划分子块的模块建立摘要。递归调用求有限关系的并集，
-- 收敛后才选择共同清理顺序。调用者在任务分析后统一检查最终整槽投影。
def check (ps : Array Procedure) : Check (Array Procedure) := do
  if ps.all (fun p => p.code.allOps (fun op => !(op matches .storage .reserve))) then return ps
  let mut summaries : Summaries := ps.toList.map fun p => (p.name,{})
  repeat
    let mut changed := false
    let mut next := []
    for p in ps, (_,old) in summaries do
      let (_,f) ← analyze ⟨summaries,p,false⟩
      if !f.sub old.toFacts || !f.replaced.all old.replaced.contains then changed := true
      next := (p.name,Summary.mk (old.join f.toFacts) (old.replaced ++ f.replaced).eraseDups) :: next
    if !changed then break
    summaries := next.reverse
  ps.mapM fun p => do
    let (code,_) ← analyze ⟨summaries,p,true⟩
    return {p with code}

end Accord.Allocation
