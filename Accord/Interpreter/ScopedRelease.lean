import Accord.Frontend.Stage

/-! 实验入口只为选定函数中的直接发行调用补齐归还。配置来自宿主，
    在特化后核对具体类型和权限。生成物只含普通绑定、调用和控制流。 -/
namespace Accord.ScopedRelease

structure Rule where
  caller : String
  issue : String
  settle : String

private def find (m : Module) (name : String) : Check Func := do
  let some f := m.funcs.find? (·.name.text == name)
    | throw s!"RELEASE_ROUTE: 未找到函数 {name}"
  if f.isRelease || f.ffi.isSome then throw (f.name.error "RELEASE_ROUTE: 需要普通函数")
  return f

-- 拒收策略由库提供。返回 Option 的函数不能直接充当消费整个凭证的适配器。
private def validate (m : Module) (rule : Rule) : Check Token := do
  let issue ← find m rule.issue
  let settle ← find m rule.settle
  let fail := settle.name.error "RELEASE_ROUTE: 归还需要 (mut 管理者, 凭证) -> ()"
  let some (p,parent@(Ty.named pool)) := issue.params[0]? | throw fail
  let Ty.named result := issue.result | throw fail
  let some d := m.enums.find? (·.name.text == result) | throw fail
  let some (_,handleTy@(Ty.named key)) := d.variants.find? (·.1.text == "Ok") | throw fail
  let #[(receiver,owner),(self,ty)] := settle.params | throw fail
  unless d.variants.size == 2 && d.variants.any (·.1.text == "Err") &&
      issue.intents.lookup p.text == some .writeback && owner == parent && ty == handleTy &&
      settle.intents.lookup receiver.text == some .writeback &&
      settle.intents.lookup self.text == some .byValue && settle.result == .unit &&
      [pool,key].all (fun n => m.records.any (fun r => r.name.text == n && !r.copyable)) do
    throw fail
  return settle.name

private structure Pending where
  receiver : Token
  ticket : Token
  settle : Token

private def Pending.conflicts (p : Pending) (x : Token) : Bool :=
  [p.receiver.text,p.ticket.text,p.settle.text].contains x.text

private def Pending.call (p : Pending) (pos : Token) : Stmt :=
  .discard pos (.call {pos with text := p.settle.text} #[.var p.receiver,.var p.ticket])

-- 归还前允许读值，不能把另一份消费、延迟捕获或改写接收者藏在表达式里。
private partial def passive (m : Module) : Expr → Bool
  | .unit | .num .. | .byte .. | .real .. | .str .. | .bool .. | .var .. | .field .. | .read .. => true
  | .binary _ a b => passive m a && passive m b
  | .call t args =>
    m.funcs.any fun f => f.name.text == t.text && f.params.size == args.size &&
      f.params.all (fun (x,_) => f.intents.lookup x.text == some .readOnly) &&
      args.all (passive m)
  | _ => false

-- 一个成功臂拥有一份义务。跟踪直线 Move，条件分流时复制编译期信息，
-- 各出口独立交接。继续执行的内部分支不能移走外层的两端。
private partial def lowerArm (m : Module) (result : Ty) (start : Pending) (pos : Token)
    (body : Array Stmt) (owner := true) : Check (Array Stmt) := do
  let mut p := start
  let mut code := #[]
  for s in body, i in [:body.size] do
    match s with
    | .bind x _ rhs =>
      if p.conflicts x then throw (x.error "RELEASE_ROUTE: 归还绑定被遮蔽")
      if let .var src := rhs then
        if src.text == p.ticket.text then p := {p with ticket := x}
        else if src.text == p.receiver.text then p := {p with receiver := x}
      unless passive m rhs do throw (x.error "RELEASE_ROUTE: 凭证存活期间需要显式交接")
      code := code.push s
    | .ret t e =>
      unless i+1 == body.size && passive m e do
        throw (t.error "RELEASE_ROUTE: 返回前请先绑定计算结果")
      let answer := {t with text := "#release.answer"}
      return code ++ #[.bind answer (some result) e,p.call t,.ret t (.var answer)]
    | .branch t cond yes no =>
      unless passive m cond do throw (t.error "RELEASE_ROUTE: 条件需要只读")
      let tail := owner && i+1 == body.size
      code := code.push (.branch t cond (← lowerArm m result p t yes tail)
        (← lowerArm m result p t no tail))
      if tail then return code
    | .cases t src arms =>
      if p.conflicts src then throw (src.error "RELEASE_ROUTE: 请显式交接")
      let tail := owner && i+1 == body.size
      let mut next := #[]
      for (tag,x,arm) in arms do
        if x.any p.conflicts then throw (tag.error "RELEASE_ROUTE: 模式遮蔽归还位置")
        next := next.push (tag,x,← lowerArm m result p t arm tail)
      code := code.push (.cases t src next)
      if tail then return code
    | .scope t xs => code := code.push (.scope t (← lowerArm m result p t xs false))
    | _ => throw (pos.error "RELEASE_ROUTE: 该凭证用法需要显式交接")
  if owner then return code.push (p.call pos)
  if p.receiver.text != start.receiver.text || p.ticket.text != start.ticket.text then
    throw (pos.error "RELEASE_ROUTE: 内层移交不能跨过汇合点")
  return code

-- 先锁定发行端的实际接收者。中途换名只跟踪整个绑定的 Move。
-- 再次使用旧拼写创建的另一个池不继承归还目标。
private def prepare (m : Module) (rule : Rule) : Check Module := do
  let f ← find m rule.caller
  let handler ← validate m rule
  unless f.result == .i32 && ![rule.issue,rule.settle].contains rule.caller do
    throw (f.name.error "RELEASE_ROUTE: 实验入口需要独立的 i32 函数")
  let sites := f.body.toList.zipIdx.filterMap fun (s,i) => match s with
    | .bind dst _ (.call make args) =>
      if make.text == rule.issue then some (i,dst,args) else none
    | _ => none
  let [(i,dst,args)] := sites
    | throw (f.name.error "RELEASE_ROUTE: 需要唯一的顶层直接创建点")
  let some (Expr.var pool) := args[0]? | throw (dst.error "RELEASE_ROUTE: 缺少直接接收者")
  let reserved := [handler.text,rule.issue]
  if f.params.any (fun (x,_) => reserved.contains x.text) || dst.text == pool.text ||
      reserved.contains dst.text then throw (dst.error "RELEASE_ROUTE: 归还绑定被遮蔽")
  for s in f.body.extract 0 i do
    let .bind x _ _ := s | throw (f.name.error "RELEASE_ROUTE: 创建前只支持直线绑定")
    if reserved.contains x.text then throw (x.error "RELEASE_ROUTE: 函数名被遮蔽")
  let mut rt := pool
  for j in [i+1:f.body.size] do
    match f.body[j]! with
    | .bind name _ (.var src) =>
      if [rt.text,dst.text,handler.text].contains name.text || src.text == dst.text then
        throw (name.error "RELEASE_ROUTE: 归还位置或创建结果被遮蔽")
      if src.text == rt.text then rt := name
    | .cases t src arms =>
      unless src.text == dst.text do throw (t.error "RELEASE_ROUTE: 需要匹配创建结果")
      let mut branches := #[]
      for (tag,binder,arm) in arms do
        if tag.text == "Ok" then
          let some h := binder | throw (tag.error "RELEASE_ROUTE: 需要绑定成功凭证")
          if [rt.text,handler.text,"_"].contains h.text then
            throw (h.error "RELEASE_ROUTE: 无效的凭证绑定")
          branches := branches.push (tag,binder,← lowerArm m f.result ⟨rt,h,handler⟩ t arm)
        else branches := branches.push (tag,binder,arm)
      let updated := {f with body := f.body.set! j (.cases t src branches)}
      return {m with funcs := m.funcs.map fun g => if g.name.text == f.name.text then updated else g}
    | _ => throw (dst.error "RELEASE_ROUTE: 创建与 match 之间只支持直接 Move")
  throw (dst.error "RELEASE_ROUTE: 未匹配创建结果")

-- 与普通入口共用特化、E 投影、分配依赖与宿主授权。未配置的函数保持原语义。
def checkSource (src : SourceText) (rule : Rule) (grants : List String := []) :
    Check (Array Procedure) := do
  let m ← Stage.prepare src
  let _ ← compile m
  let ps ← compile (← prepare m rule)
  Boundary.authorize ps grants
  return ps

end Accord.ScopedRelease
