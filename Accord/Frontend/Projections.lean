import Accord.Frontend.LoanPaths

/-! 消去受限借用出口。被调方返回选择信息，借用在调用者的原有词法帧中建立。
    此阶段在 Parent、Expand、Lower 和资源检查之前运行，不生成能被用户保存的引用。 -/
namespace Accord.Projections
open LoanPaths

private structure Local where
  origin : Origin := .other
  borrowed : Bool := false
  selector : Option Plan := none
  deriving Inhabited

private abbrev Env := List (String × Local)

private structure Context where
  funcs : List (String × Plan)
  -- 尚未展开的声明同样不能被当作普通值消费，检查与声明顺序无关。
  declared : List String
  output : Option Signature
  lambdas : List (String × Nat)

private structure State where
  serial : Nat := 0
  routes : Array (Array Step) := #[]
  width : Nat := 0
  -- 只限制多个候选路径复制的分支。单一路径和无关的用户语句不消耗额度。
  branchBudget : Nat := 65536

private abbrev Gen := StateT State (Except String)

private def fresh (p : Token) (label : String) : Gen Token := do
  let n := (← get).serial
  modify fun st => {st with serial := n + 1}
  return renamed p s!"#loan{n}_{label}"

private def place? : Expr → Option (Token × String)
  | .var x => some (x,"")
  | .field x k => some (x,k.text)
  | _ => none

private def source (env : Env) (e : Expr) : Origin := Id.run do
  let some (x,k) := place? e | return .other
  let some l := env.lookup x.text | return .other
  if k.isEmpty then return l.origin
  let .first mode path := l.origin | return .other
  return .first mode (path.field k)

private def target? (ctx : Context) (env : Env) (p : Token) : Option Plan :=
  match env.lookup p.text with
  | some l => l.selector
  | none => ctx.funcs.lookup p.text

private def checkCaptures (ctx : Context) (env : Env) (p : Token) (args : Array Expr) : Gen Unit := do
  let some n := ctx.lambdas.lookup p.text | return
  for a in args.take n do
    if let some (x,_) := place? a then
      if (env.lookup x.text).any (·.borrowed) then
        throw (x.error "CAPTURE_REF: 不能捕获投影取得的局部借用")

-- 普通表达式没有借用类型。即便载荷可以 Copy，也不能把选择结果当作载荷使用。
private partial def value (ctx : Context) (env : Env) (e : Expr) : Gen Unit := do
  let reject := fun (p : Token) => do
    let projection := match env.lookup p.text with
      | some l => l.selector.isSome
      | none => ctx.declared.contains p.text
    if projection then
      throw (p.error "PROJECTION_ESCAPE: 投影只能直接借用、匹配或在同源出口转交")
  match e with
  | .var x | .clone x | .read x | .field x _ => reject x
  | .binary _ a b => value ctx env a; value ctx env b
  | .alloc _ a => value ctx env a
  | .call k args =>
    reject k
    checkCaptures ctx env k args
    for a in args do value ctx env a
  | _ => pure ()

private structure Request where
  plan : Plan
  call : Expr
  host : Expr
  site : Token
  deriving Inhabited

private def request? (ctx : Context) (env : Env) (e : Expr) : Gen (Option Request) := do
  let .call p args := e | return none
  -- 捕获环境是内部参数组。立即调用时仍以显式参数组的第一项为宿主。
  let immediate := p.text == "#apply"
  let (p,call,args) ← if immediate then do
      let some (Expr.call k captures) := args[0]? | return none
      unless ctx.lambdas.lookup k.text == some captures.size do return none
      checkCaptures ctx env k captures
      for a in captures do value ctx env a
      let actual := args.extract 1 args.size
      pure (k,Expr.call k (captures ++ actual),actual)
    else pure (p,e,args)
  let some plan := target? ctx env p | return none
  if plan.sig.captures > 0 && (env.lookup p.text).isNone && !immediate then return none
  unless args.size == plan.sig.arity do
    throw (p.error "PROJECTION: 投影调用需要完整的显式实参")
  let some host := args[0]? | throw (p.error "PROJECTION_SOURCE: 缺少宿主")
  if (place? host).isNone then throw (p.error "PROJECTION_SOURCE: 宿主必须是具名变量或字段")
  for a in args do value ctx env a
  return some ⟨plan,call,host,p⟩

private def alias (x : Token) (ty : Ty) (mode : Intent) (src : Expr) : Stmt :=
  .bind x (some ty) (.call (mode.loanOp x) #[src])

private def publish (env : Env) (out : Signature) (p : Token) (e : Expr) : Gen (Array Stmt) := do
  let some path := (source env e).accept out.result.mode
    | throw (p.error "PROJECTION_SOURCE: 只能借出首个显式形参或其同权限子位置")
  let st ← get
  let (tag,routes) := register st.routes path.steps
  set {st with routes, width := max st.width path.indices.size}
  let args := path.columns p tag
  -- 在定义模块、原返回点实际检查类型、字段可见性、活动状态及借用权限。
  let check := alias (← fresh p "verify") out.payload out.result.mode e
  return #[check,.ret p (.call (renamed p "#publish") args)]

private def loanLocal (env : Env) (ty : Ty) (mode : Intent) (args : Array Expr) : Local := Id.run do
  let origin := match args with
    | #[e] => (source env e).extend mode {}
    | #[e,.var i] => (source env e).extend mode (({} : Path).slot ty i)
    | _ => .other
  return {origin,borrowed := true}

private def atField (x : Token) (ks : String) : Expr :=
  if ks.isEmpty then .var x else .field x (renamed x ks)

-- 外层实参仍按调用方权限检查。只允许编译器重放已经在定义点验证过的内部步骤。
private def replay (env : Env) (r : Request) (x packet : Token) (steps : Array Step) :
    Gen (Env × Array Stmt) := do
  let sig := r.plan.sig
  let mode := sig.result.mode
  let op := renamed x (if mode == .readOnly then "#pathRef" else "#pathMut")
  let host ← fresh x "host"
  let mut code := #[alias host sig.hostTy mode r.host]
  let mut current := host
  let mut fields := ""
  let mut path : Path := {}
  for step in steps do
    match step with
    | .field k =>
      fields := if fields.isEmpty then k else fields ++ "." ++ k
      path := path.field k
    | .slot a =>
      let i ← fresh x "index"
      let slot ← fresh x "slot"
      code := code.push (.bind i (some (.integer .usize)) (atField packet s!"index{path.indices.size}"))
      code := code.push (.bind slot (some a) (.call op #[atField current fields,.var i]))
      path := path.slot a i
      current := slot
      fields := ""
  code := code.push (.bind x (some sig.payload) (.call op #[atField current fields]))
  let origin := (source env r.host).extend mode path
  return ((x.text,{origin,borrowed := true}) :: env,code)

private abbrev Continue := Env → Array Stmt → Gen (Array Stmt)

private def success (go : Continue) (env : Env) (r : Request) (x packet : Token)
    (tail : Array Stmt) : Gen (Array Stmt) := do
  let mut out := #[]
  let routes := r.plan.routes
  if routes.size > 1 then
    let cost := (routes.size - 1) * (1 + tail.size)
    let st ← get
    if cost > st.branchBudget then throw (r.site.error "PROJECTION_LIMIT: 投影分支展开过多")
    set {st with branchBudget := st.branchBudget - cost}
  for i in [:routes.size] do
    let j := routes.size - 1 - i
    let (inner,start) ← replay env r x packet routes[j]!
    let branch := start ++ (← go inner tail)
    if i == 0 then out := branch
    else
      let test := Expr.binary (renamed x "==") (atField packet "branch") (.num x j)
      out := #[.branch x test branch out]
  return out

private def consume (go : Continue) (env : Env) (r : Request) (x : Token)
    (ann : Option Ty) (op : Option Token) (pat : Option MatchBinding) (tail : Array Stmt) :
    Gen (Array Stmt) := do
  let s := r.plan.sig
  if let some k := op then
    unless k.loan? == some s.result.mode do
      throw (x.error "PROJECTION_MODE: 局部借用必须与投影出口同权限")
  if ann.any (· != s.payload) then throw (x.error s!"TYPE: 投影载荷为 {s.payload}")
  let packet ← fresh x "selector"
  let ty := some (Ty.named s.pathName.text)
  let stmt ← if let some pat := pat then do
      unless s.wrapper.isSome && pat.keep.text == s.good && pat.stop.text == s.bad &&
          pat.target.text == s.bad do
        throw (x.error "PROJECTION: 只能接收成功载荷并原样传递失败")
      pure (Stmt.bindMatch {pat with loan := none} packet ty r.call)
    else do
      if s.wrapper.isSome then throw (x.error "PROJECTION: 请立即匹配借用结果或处理失败出口")
      pure (.bind packet ty r.call)
  return #[stmt] ++ (← success go env r x packet tail)

private def dispatch (go : Continue) (env : Env) (r : Request) (p : Token) (arms : MatchArms) :
    Gen (Array Stmt) := do
  let s := r.plan.sig
  if s.wrapper.isNone then throw (p.error "PROJECTION: 裸借用不需要 match")
  let packet ← fresh p "selector"
  let mut out := #[]
  for (k,binder,b) in arms do
    if k.text == s.good then
      let some x := binder | throw (k.error "PATTERN: 成功臂需要绑定载荷或用 _ 忽略")
      let x ← if x.text == "_" then fresh x "unused" else pure x
      out := out.push (k,some packet,← success go env r x packet b)
    else
      let inner := match binder with
        | some x => (x.text,{}) :: env
        | none => env
      out := out.push (k,binder,← go inner b)
  return Stmt.matchOnce p r.call out

private def returned (ctx : Context) (go : Continue) (env : Env) (s : Signature)
    (p : Token) (e : Expr) : Gen (Array Stmt) := do
  -- 同载体转交也走匹配，两臂照常检查。转交成功载荷时拼接路径，失败不建立借用。
  if let some r ← request? ctx env e then
    let inner := r.plan.sig
    unless inner.result == s.result && inner.payload == s.payload do
      throw (p.error "PROJECTION_MODE: 转交的载体、权限或载荷不符")
    let x ← fresh p "forward"
    if s.wrapper.isNone then
      return ← consume go env r x none none none #[.ret p (.var x)]
    let err ← fresh p "error"
    let noneCase := s.result.carrier == .optional
    let good := Expr.call (renamed p (s.original true)) #[.var x]
    let stop := renamed p (s.original false)
    let bad := if noneCase then Expr.var stop else Expr.call stop #[.var err]
    return ← dispatch go env r p #[
      (renamed p s.good,some x,#[.ret p good]),
      (renamed p s.bad,if noneCase then none else some err,#[.ret p bad])]
  if s.wrapper.isNone then return ← publish env s p e
  match e with
  | .call k #[a] =>
    if k.text == s.original true then
      if let some r ← request? ctx env a then
        let x ← fresh p "item"
        return ← consume go env r x (some s.payload) (some (s.result.mode.loanOp p)) none
          #[.ret p (.call k #[.var x])]
      return ← publish env s p a
    if k.text == s.original false && s.result.carrier == .fallible then
      value ctx env a
      return #[.ret p (.call (s.constructor k false) #[a])]
  | .var k =>
    if k.text == s.original false && s.result.carrier == .optional then
      return #[.ret p (.var (s.constructor k false))]
  | _ => pure ()
  throw (p.error "PROJECTION: 投影出口需要直接交付成功位置或失败变体")

-- 闭包可以有自己的显式宿主。捕获组只创建环境，不参与来源推导。
private def closure? (ctx : Context) (env : Env) (e : Expr) : Gen (Option Plan) := do
  let (p,args) ← match e with
    | .var p => pure (p,#[])
    | .call p xs => pure (p,xs)
    | _ => return none
  let some n := ctx.lambdas.lookup p.text | return none
  if n != args.size || (n == 0 && !(e matches .var _)) then return none
  let some plan := ctx.funcs.lookup p.text | return none
  checkCaptures ctx env p args
  for a in args do value ctx env a
  return some plan

private partial def block (ctx : Context) (start : Env) (body : Array Stmt) : Gen (Array Stmt) := do
  let go := block ctx
  let mut out := #[]
  let mut env := start
  let mut pending : Option (Array Stmt) := none
  for st in body, i in [:body.size] do
    let tail := fun (_ : Unit) => body.extract (i+1) body.size
    let check := value ctx env
    match st with
    | .bind x ty e =>
      if let .call op args := e then
        if let some mode := op.loan? then
          let some a := ty | throw (x.error "LOAN: 局部借用需要类型")
          if let #[src] := args then
            if let some r ← request? ctx env src then
              return out ++ (← consume go env r x ty (some op) none (tail ()))
          check e
          env := (x.text,loanLocal env a mode args) :: env
          out := out.push st
          continue
      if let some plan ← closure? ctx env e then
        if ty.isSome then throw (x.error "PROJECTION_ESCAPE: 投影函数不能转换为普通函数类型")
        env := (x.text,{selector := some plan}) :: env
      else if let some r ← request? ctx env e then
        if let some (.cases p src arms) := body[i+1]? then
          if x.text.startsWith "#match" && x.text == src.text then
            let branches ← dispatch go env r p arms
            return out ++ branches ++ (← go env (body.extract (i+2) body.size))
        throw (x.error "PROJECTION_ESCAPE: 请使用显式 ref 或 mut 绑定，或立即匹配借用结果")
      else
        check e
        env := (x.text,{}) :: env
      out := out.push st
    | .bindMatch pat x ty e =>
      if pat.target.text == "#exit" then
        let some no := pending | throw (x.error "RESULT: 缺少失败出口")
        let p := pat.site
        let failure := (pat.stop,if pat.nullary then none else some (renamed x "_"),
          #[Stmt.scope pat.target no])
        let arms := #[(pat.keep,some x,tail ()),failure]
        if let some r ← request? ctx env e then
          if pat.loan.any (·.loan? != some r.plan.sig.result.mode) then
            throw (x.error "PROJECTION_MODE: 局部借用必须与投影出口同权限")
          return out ++ (← dispatch go env r p arms)
        if pat.loan.isSome then throw (x.error "PROJECTION: 不能从普通载荷借出位置")
        check e
        let branches := #[(pat.keep,some x,← go ((x.text,{}) :: env) (tail ())),
          (failure.1,failure.2.1,← go env failure.2.2)]
        return out ++ Stmt.matchOnce p e branches
      if ctx.output.any (fun sig => sig.wrapper.isNone || pat.target.text != sig.bad) then
        throw (pat.site.error "PROJECTION: 匹配的提前出口只能返回失败变体")
      if let some r ← request? ctx env e then
        return out ++ (← consume go env r x ty pat.loan pat (tail ()))
      if pat.loan.isSome then throw (x.error "PROJECTION: 普通值的匹配不能建立借用")
      check e
      env := (x.text,{}) :: env
      out := out.push st
    | .ret p e =>
      if let some sig := ctx.output then out := out ++ (← returned ctx go env sig p e)
      else
        check e
        out := out.push st
    | .unpack _ xs src =>
      check (.var src)
      for x in xs do env := (x.text,{}) :: env
      out := out.push st
    | .cases p src arms =>
      check (.var src)
      let mut branches := #[]
      for (k,binder,b) in arms do
        let inner := match binder with
          | some x => (x.text,{}) :: env
          | none => env
        branches := branches.push (k,binder,← go inner b)
      out := out.push (.cases p src branches)
    | .scope p b =>
      if p.text == "#otherwise" then pending := some b
      else out := out.push (.scope p (← go env b))
    | .branch p e a b =>
      check e
      out := out.push (.branch p e (← go env a) (← go env b))
    | .attempt p e x a b =>
      check e
      out := out.push (.attempt p e x (← go ((x.text,{}) :: env) a) (← go env b))
    | .loop p e b =>
      check e
      out := out.push (.loop p e (← go env b))
    | .discard _ e | .write _ e | .assign _ e =>
      check e
      out := out.push st
    | _ => out := out.push st
  if pending.isSome then throw "RESULT: 失败出口没有匹配的绑定"
  return out

private partial def calls (pending : List String) : Expr → Bool
  | .call p args => pending.contains p.text || args.any (calls pending)
  | .var p => p.text.startsWith "#lambda" && pending.contains p.text
  | .alloc _ e => calls pending e
  | .binary _ a b => calls pending a || calls pending b
  | _ => false

private partial def depends (names : List String) (body : Array Stmt) : Bool :=
  body.any fun st =>
    let sub := depends names
    match st with
    | .bind _ _ e | .bindMatch _ _ _ e | .ret _ e => calls names e
    | .cases _ _ arms => arms.any fun (_,_,b) => sub b
    | .branch _ _ a b | .attempt _ _ _ a b => sub a || sub b
    | .scope _ b | .loop _ _ b => sub b
    | _ => false

private def rewrite (ctx : Context) (f : Func) : Checked (Array Stmt × State) := do
  let mut env : Env := []
  for (x,_) in f.params do
    let origin := match ctx.output with
      | some sig => if x.text == sig.host.text then Origin.first sig.result.mode {} else .other
      | none => .other
    env := (x.text,{origin}) :: env
  (block ctx env f.body).run {}

-- 无投影的模块只需处理带自定义失败臂的绑定和误用借用修饰词的匹配。
private partial def hasBinding (body : Array Stmt) : Bool :=
  body.any fun st => match st with
    | .bindMatch p _ _ _ => p.loan.isSome || p.target.text == "#exit"
    | .cases _ _ arms => arms.any fun (_,_,b) => hasBinding b
    | .branch _ _ a b | .attempt _ _ _ a b => hasBinding a || hasBinding b
    | .scope _ b | .loop _ _ b => hasBinding b
    | _ => false

def run (m : Module) : Checked Module := do
  let mut pending := m.funcs.filter (·.projection.isSome)
  let declared := pending.toList.map (·.name.text)
  let lambdas := m.funcs.toList.filterMap fun f =>
    if f.name.text.startsWith "#lambda" || f.captures > 0 then some (f.name.text,f.captures) else none
  let mut plans := []
  let mut done := []
  let mut records := m.records
  let mut enums := m.enums
  -- 被调者先确定出口形状，声明顺序不影响结果。没有有限展开依据的投影递归先拒绝。
  while !pending.isEmpty do
    let names := pending.toList.map (·.name.text)
    let mut rest := #[]
    for f in pending do
      if depends names f.body then
        rest := rest.push f
        continue
      let some result := f.projection | throw "PROJECTION: 缺少出口"
      let sig ← signature m f result plans.length
      let (code,st) ← rewrite ⟨plans,declared,some sig,lambdas⟩ f
      if st.routes.isEmpty then throw (f.name.error "PROJECTION_SOURCE: 没有可借出的成功路径")
      let plan : Plan := ⟨sig,st.routes,st.width⟩
      records := records.push plan.record
      if let some d := sig.choice? then enums := enums.push d
      plans := (f.name.text,plan) :: plans
      done := (f.name.text,{f with result := sig.resultTy, projection := none, body := plan.finish code}) :: done
    if rest.size == pending.size then
      throw (rest[0]!.name.error "PROJECTION_CYCLE: 投影路径不能递归展开")
    pending := rest
  let funcs ← m.funcs.mapM fun f => do
    if let some g := done.lookup f.name.text then return g
    if declared.isEmpty && !hasBinding f.body then return f
    let (body,_) ← rewrite ⟨plans,declared,none,lambdas⟩ f
    return {f with body}
  return {m with funcs,records,enums}

end Accord.Projections
