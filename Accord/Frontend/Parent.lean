import Accord.Frontend.Parser

/-!
把 parent! 的静态归还义务消解为普通的 mut 调用。输入已经具化，仍可辨认
结构体和枚举。输出交给 Expand、Lower 和原有的权限检查，不向运行时传递父表。
-/
namespace Accord.Parent

private abbrev Check := Except String

private def function? (m : Module) (n : String) := m.funcs.find? (·.name.text == n)

private def intent (f : Func) (x : Token) := (f.intents.lookup x.text).getD .byValue

private structure Route where
  handleTy : Ty
  parent : Ty
  handler : Token
  target : Token
  deriving Inhabited

-- 只允许直接委托。原始方法仍须先通过 Release 接口的 Self -> () 检查。
-- 用定义模块的内部转发函数固定调用目标，避免私有方法外泄或被调用处的同名变量遮蔽。
private def route (m : Module) (f : Func) (k : Token) : Check (Route × Func) := do
  let fail := k.error "PARENT: 归还函数需要 (mut 父对象, Self) -> ()"
  if !f.clauses.isEmpty || f.total then throw (k.error "PARENT: 请把契约写在归还函数上")
  let #[(_,handleTy)] := f.params | throw fail
  let some g := function? m k.text | throw (k.error s!"PARENT: 没有归还函数 {k.text}")
  let #[(p,ty),(h,child)] := g.params | throw fail
  let .named n := ty | throw fail
  unless !g.isRelease && g.ffi.isNone && g.result == .unit && handleTy == child && ty != child &&
      intent g p == .writeback && intent g h == .byValue &&
      m.records.any (fun d => d.name.text == n && !d.copyable) do throw fail
  if g.modulePath != f.modulePath || g.library != f.library then
    throw (k.error "PARENT: 归还函数须与 Release 实现在同一模块")
  let name := {k with text := "#parent." ++ f.name.text}
  let wrapper := {g with
    name, libraryPrivate := false, exported := false
    body := #[.discard k (.call k #[.var p,.var h]),.ret k .unit], clauses := [], total := false }
  return (⟨handleTy,ty,g.name,name⟩,wrapper)

private structure Shape where
  route : Route
  choice : Option (EnumDef × String) := none
  deriving Inhabited

private def shape? (m : Module) (rs : List Route) (ty : Ty) : Option Shape := do
  if let some r := rs.find? (·.handleTy == ty) then return {route := r}
  let .named n := ty | none
  let some d := m.enums.find? (·.name.text == n) | none
  let [(tag,r)] := d.variants.toList.filterMap (fun (k,a) =>
      (rs.find? (·.handleTy == a)).map (k.text,·)) | none
  return ⟨r, some (d,tag)⟩

-- 输出有两种来源。parent! 发行新份额，拒收函数的返回臂只能交还原来的份额。
private inductive Origin where
  | fresh (index : Nat)
  | forward (index : Nat)
  deriving Inhabited

private structure Output where
  shape : Shape
  origin : Origin
  deriving Inhabited

private def Output.arg (o : Output) := match o.origin with
  | .fresh i | .forward i => i

private def forwarded (s : Shape) (x : Token) (e : Expr) : Bool := Id.run do
  match s.choice, e with
  | none, .var t => return t.text == x.text
  | some (d,k), .call tag #[.var y] =>
    return tag.text == d.name.text ++ "." ++ k && y.text == x.text
  | some (d,k), .var t =>
    return d.nullary.any fun a => a != k && t.text == d.name.text ++ "." ++ a
  | _, _ => return false

private def forwards (m : Module) (s : Shape) (x : Token) (f : Func) : Bool := Id.run do
  match f.body with
  | #[.ret _ e] =>
    if s.choice.isSome && (e matches .var ..) then return false
    return forwarded s x e
  | #[.branch _ (.call k args) #[.ret _ empty] #[],.ret _ full] =>
    -- 条件调用只允许读取凭证字段，不得转出凭证本身。是否受理由库维护。
    let some g := function? m k.text | return false
    let .var p :: fields := args.toList | return false
    let some (arg,t) := g.params[0]? | return false
    return s.choice.isSome && (empty matches .var ..) && (full matches .call ..) &&
      forwarded s x empty && forwarded s x full && g.modulePath == f.modulePath &&
      g.library == f.library && t == s.route.parent && intent g arg == .writeback &&
      f.params.any (fun (a,ty) => a.text == p.text && ty == t && intent f a == .writeback) &&
      !fields.isEmpty && fields.all (fun e => match e with
        | .field t _ => t.text == x.text
        | _ => false)
  | _ => return false

private def summary (m : Module) (rs : List Route) (f : Func) : Check (Option Output) := do
  let some s := shape? m rs f.result | do
    if let some t := f.parentSource then
      throw (t.error "PARENT: 返回值需要委托给 parent 的 Release 实现")
    return none
  if let some t := f.parentSource then
    let some i := f.params.findIdx? (·.1.text == t.text)
      | throw (t.error "PARENT: 未知的父参数")
    let (p,a) := f.params[i]!
    unless a == s.route.parent && intent f p == .writeback && f.ffi.isNone do
      throw (t.error s!"PARENT: 需要 mut {s.route.parent} 形参")
    return some ⟨s,.fresh i⟩
  let [(p,i)] := f.params.toList.zipIdx.filterMap (fun ((x,a),i) =>
      if s.route.handleTy == a && intent f x == .byValue then some (x,i) else none)
    | throw (f.name.error "PARENT: 返回凭证需要 parent! 指定来源")
  -- 整值转交不可调用消费函数。允许库在检查自身字段后拒收并退回原件。
  -- 只有定义方能解释自己的拒收协议，外部代码只能原样转交。
  if s.choice.isSome then
    if let .named n := s.route.handleTy then requireFields (m.hiddenFields f) p n
  unless f.ffi.isNone && forwards m s p f do
    throw (f.name.error "PARENT: 无法证明返回的是原凭证")
  return some ⟨s,.forward i⟩

private structure Context where
  m : Module
  routes : List Route
  outputs : List (String × Output)
  func : Func
  unsafeWrites : List (String × Nat)

-- mut 只承诺有值。整体赋值、转出和调用可能替换实际接收者，字段更新保持其身份。
private partial def preserves (m : Module) (bad : List (String × Nat)) (p : String)
    (e : Expr) : Bool :=
  match e with
  | .var x | .clone x => x.text != p
  | .call k args => args.toList.zipIdx.all fun (a,i) =>
    if let .var x := a then
      if x.text == p then
        ((function? m k.text).any fun f => args.size == f.params.size &&
          f.params[i]?.any fun (formal,_) => intent f formal != .byValue && !bad.contains (k.text,i))
      else true
    else preserves m bad p a
  | .alloc _ a => preserves m bad p a
  | .binary _ a b => preserves m bad p a && preserves m bad p b
  | _ => true

private partial def intact (m : Module) (bad : List (String × Nat)) (p : String)
    (body : Array Stmt) : Bool :=
  body.all fun st =>
    let go := preserves m bad p
    let sub := intact m bad p
    match st with
    | .assign t e | .bind t _ e | .bindMatch _ t _ e | .propagate _ t e => t.text != p && go e
    | .unpack _ _ t => t.text != p
    | .ret _ e | .discard _ e | .write _ e => go e
    | .branch _ e a b | .attempt _ e _ a b => go e && sub a && sub b
    | .loop _ e a => go e && sub a
    | .scope _ a => sub a
    | .cases _ _ arms => arms.all fun (_,_,a) => sub a
    | _ => true

private def replacements (m : Module) (rs : List Route) : List (String × Nat) := Id.run do
  let mut watched := []
  for f in m.funcs do
    for (x,a) in f.params, i in [:f.params.size] do
      if intent f x == .writeback && rs.any (·.parent == a) then
        watched := (f,x.text,i) :: watched
  let mut bad := []
  for _ in [:watched.length + 1] do
    let before := bad.length
    for (f,x,i) in watched do
      if !bad.contains (f.name.text,i) && !intact m bad x f.body then
        bad := (f.name.text,i) :: bad
    if before == bad.length then break
  return bad

private structure Debt where
  handle : Token
  pool : Token
  shape : Shape
  depth : Nat
  deriving Inhabited

private abbrev Debts := List Debt
private abbrev Gen := StateT Nat (Except String)

private def fresh (t : Token) : Gen Token := do
  let n ← get
  set (n+1)
  return {t with text := s!"#parent{n}"}

private def owes (ds : Debts) (x : Token) := ds.any (·.pool.text == x.text)
private def debt? (ds : Debts) (x : Token) := ds.find? (·.handle.text == x.text)
private def remove (ds : Debts) (x : Token) := ds.filter (·.handle.text != x.text)
private def holds (ds : Debts) (x : Token) := owes ds x || (debt? ds x).isSome

private def giveBack (d : Debt) (atExit : Token) : Gen Stmt := do
  let dest := {atExit with text := d.shape.route.target.text}
  let call := fun (x : Token) => Stmt.discard atExit (.call dest #[.var d.pool,.var x])
  let some (choice,tag) := d.shape.choice | return call d.handle
  let x ← fresh atExit
  let arms := choice.variants.map fun (k,_) =>
    if k.text == tag then (k,some x,#[call x])
    else (k,if choice.nullary.contains k.text then none else some {x with text := "_"},#[])
  return .cases atExit d.handle arms

private def cleanup (ds : Debts) (pos : Token) : Gen (Array Stmt) := do
  return (← ds.mapM (giveBack · pos)).toArray

-- 用户写的名字可在内层遮蔽。发生冲突时仅给新绑定起源码不可拼写的名字。
private abbrev Names := List (String × String)

private def renamed (env : Names) (t : Token) : Token := Id.run do
  let root :: rest := t.text.splitOn "." | return t
  let some key := env.lookup root | return t
  return {t with text := String.intercalate "." (key :: rest)}

private partial def resolve (env : Names) (e : Expr) : Expr :=
  let r := renamed env
  let go := resolve env
  match e with
  | .var x => .var (r x)
  | .clone x => .clone (r x)
  | .read x => .read (r x)
  | .field x k => .field (r x) k
  | .call k args => .call (r k) (args.map go)
  | .alloc t a => .alloc t (go a)
  | .binary t a b => .binary t (go a) (go b)
  | _ => e

private def unbound (t : Token) := t.error "PARENT: 需要唯一且存活的父对象，不能隐式携带或丢弃凭证"

-- 一般表达式不能把义务藏入构造器、闭包或下游的未知调用。支持读取、
-- 保持父身份的字段更新，以及最外层已知签名的整值交接。
private partial def inspect (c : Context) (ds : Debts) (e : Expr) (outerCall := false) : Check Unit := do
  let visit := fun a => inspect c ds a false
  match e with
  | .var t =>
    if holds ds t || (c.outputs.lookup t.text).isSome then throw (unbound t)
  | .clone t =>
    if let some d := debt? ds t then
      if let .named n := d.shape.route.handleTy then requireFields (c.m.hiddenFields c.func) t n
      throw (t.error "PARENT: 不能克隆凭证，请调用发行函数")
  | .call k args =>
    if !outerCall && (c.outputs.lookup k.text).isSome then throw (k.error "PARENT: 发行结果请先独立绑定")
    let f := function? c.m k.text
    if c.routes.any (·.handleTy == .named k.text) then
      requireFields (c.m.hiddenFields c.func) k k.text
      unless outerCall do throw (unbound k)
    for arg in args, i in [:args.size] do
      if let .var t := arg then
        if holds ds t then
          let some callee := f | do
            if let some d := debt? ds t then
              if let .named n := d.shape.route.handleTy then requireFields (c.m.hiddenFields c.func) t n
            throw (unbound t)
          let some (p,_) := callee.params[i]? | throw (unbound t)
          unless args.size == callee.params.size do throw (unbound k)
          let mode := intent callee p
          if mode == .readOnly then continue
          if owes ds t && mode == .writeback && !c.unsafeWrites.contains (k.text,i) then continue
          throw (t.error "PARENT: 活跃凭证或其父对象不能在此移交、替换或捕获")
      visit arg
  | .alloc _ a => visit a
  | .binary _ a b => visit a; visit b
  | _ => pure ()

private def payload? (d : Debt) (k : Token) := d.shape.choice.any fun (ty,tag) =>
  k.text == ty.name.text ++ "." ++ tag

-- 解析一条完整右值。新值接管一份义务，或把原义务带入接收/拒收结果。
private def value (c : Context) (ds : Debts) (dst : Token) (level : Nat) (e : Expr) :
    Check (Debts × Option Debt) := do
  if let .var src := e then
    if let some d := debt? ds src then
      return (remove ds src,some {d with handle := dst, depth := level})
    if owes ds src then
      if dst.text.contains '.' then throw (unbound dst)
      return (ds.map (fun d => if d.pool.text == src.text then {d with pool := dst} else d),none)
  if let .call k args := e then
    -- 直接构造也建立义务，包括 Some (Ticket ...)。未标注的函数不能凭空发行。
    let raw := fun (ctor : Token) (args : Array Expr) (s : Shape) => do
      inspect c ds (.call ctor args) true
      let some p := c.func.parentSource | throw (unbound ctor)
      unless (c.outputs.lookup c.func.name.text).any (·.shape.route.handleTy == s.route.handleTy) do
        throw (unbound ctor)
      return (ds,some (Debt.mk dst p s level))
    if let some r := c.routes.find? (·.handleTy == .named k.text) then
      return ← raw k args {route := r}
    if let #[.call t xs] := args then
      if let some r := c.routes.find? (·.handleTy == .named t.text) then
        for en in c.m.enums do
          if let some s := shape? c.m c.routes (.named en.name.text) then
            if s.route.handleTy == r.handleTy && s.choice.any (fun (d,tag) => k.text == d.name.text ++ "." ++ tag) then
              return ← raw t xs s
    if let some summary := c.outputs.lookup k.text then
      let some f := function? c.m k.text | throw (unbound k)
      let i := summary.arg
      let some (.var src) := args[i]? | throw (unbound k)
      unless args.size == f.params.size do throw (k.error "PARENT: 必须完整调用发行函数")
      match summary.origin with
      | .fresh _ =>
        if c.func.intents.lookup src.text == some .readOnly then
          throw (src.error "PARENT: 只读父对象不能接收归还")
        if c.unsafeWrites.contains (k.text,i) && owes ds src then throw (unbound k)
        if src.text.contains '.' then throw (unbound src)
        inspect c ds e true
        return (ds,some ⟨dst,src,summary.shape,level⟩)
      | .forward _ =>
        if let some d := debt? ds src then
          if d.shape.choice.isSome || d.shape.route.handleTy != summary.shape.route.handleTy then
            throw (unbound k)
          for arg in args, j in [:args.size] do
            if i == j then continue
            if let .var a := arg then
              if owes ds a && intent f f.params[j]!.1 == .writeback &&
                  !c.unsafeWrites.contains (k.text,j) then continue
            inspect c ds arg
          return (remove ds src,some {d with handle := dst, shape := summary.shape, depth := level})
    if let #[.var p,.var h] := args then
      if let some d := debt? ds h then
        if d.shape.route.handler.text == k.text then
          if d.pool.text != p.text || d.shape.choice.isSome then throw (unbound h)
          return (remove ds h,none)
    if let #[.var x] := args then
      if let some d := debt? ds x then
        if d.shape.choice.isNone then
          for en in c.m.enums do
            if let some s := shape? c.m c.routes (.named en.name.text) then
              if s.route.handleTy == d.shape.route.handleTy && payload? {d with shape := s} k then
                return (remove ds x,some {d with handle := dst,shape := s,depth := level})
  inspect c ds e
  return (ds,none)

private def same (a b : Debts) : Bool :=
  let key := fun (d : Debt) => (d.handle.text,d.pool.text)
  (a.map key) == (b.map key)

private def enter (c : Context) (ds : Debts) (env : Names) (x : Token) : Gen (Token × Names) := do
  if holds ds (renamed env x) || c.func.parentSource.any (·.text == x.text) then
    let new ← fresh x
    return (new,(x.text,new.text) :: env)
  return (x,env.filter (·.1 != x.text))

private def consume (c : Context) (ds : Debts) (t : Token) (e : Expr) : Check Debts := do
  if let .var v := e then
    if owes ds v then throw (unbound v)
  let (ds,transfer) ← value c ds t 0 e
  if let some d := transfer then
    unless c.func.parentSource.any (·.text == d.pool.text) do throw (unbound t)
  else if c.func.parentSource.isSome then
    let some o := c.outputs.lookup c.func.name.text | throw (unbound t)
    let some (ty,active) := o.shape.choice | throw (unbound t)
    let some tag := (match e with | .var x | .call x _ => some x | _ => none) | throw (unbound t)
    unless ty.variants.any (fun (k,_) => k.text != active && tag.text == ty.name.text ++ "." ++ k.text) do
      throw (unbound t)
  return ds

private structure Block where
  body : Array Stmt
  falls : Bool
  deriving Inhabited

-- 不在汇合后猜测父对象。各分支独立编译，继续执行的出口保留外层的同一组义务。
private partial def block (c : Context) (site : Token) (outer : Debts) (names : Names)
    (level : Nat) (input : Array Stmt) (loopFrame : Option (Nat × Debts) := none)
    (initial : Debts := []) : Gen Block := do
  let mut ds := initial ++ outer
  let mut env := names
  let mut locals := if level == 0 then c.func.params.toList.map (·.1.text) else initial.map (·.handle.text)
  let mut code := #[]
  let mut falls := true
  for st in input do
    let r := renamed env
    let rhs := resolve env
    let sub := fun pos xs => block c pos ds env (level+1) xs loopFrame
    if !falls then throw (site.error "UNREACHABLE: 跳转后仍有语句")
    match st with
    | .bind x ann e =>
      let e := rhs e
      let (dst,env') ← enter c ds env x
      let (next,acquired) ← ofExcept (value c ds dst level e)
      if locals.contains x.text && holds next (r x) then
        throw (x.error "DUPLICATE: 同一作用域内仍有同名的活跃凭证或父对象")
      if acquired.any (·.pool.text == dst.text) then throw (unbound x)
      locals := x.text :: locals
      ds := acquired.toList ++ next
      code := code.push (.bind dst ann e)
      env := env'
    | .assign x e =>
      let dst := r x
      let e := rhs e
      if owes ds dst then throw (x.error "PARENT: 不能替换仍有凭证的父对象")
      if let some old := debt? ds dst then
        if old.depth != level then throw (unbound x)
        let temp ← fresh x
        let (next,some d) ← ofExcept (value c ds temp level e) | throw (unbound x)
        if d.shape.route.handleTy != old.shape.route.handleTy ||
            d.shape.choice.map (·.1.name.text) != old.shape.choice.map (·.1.name.text) then
          throw (x.error "PARENT: 不能改变凭证类型")
        if (debt? next dst).isNone then throw (unbound x)
        let (new,env') ← enter c ds env x
        code := code ++ #[.bind temp none e,← giveBack old x,.bind new none (.var temp)]
        ds := {d with handle := new} :: remove next dst
        env := env'
      else
        let (next,transfer) ← ofExcept (value c ds dst level e)
        if transfer.isSome then throw (unbound x)
        ds := next
        code := code.push (.assign dst e)
    | .discard k e =>
      let e := rhs e
      if let .var v := e then
        if owes ds v then throw (unbound v)
      let tmp ← fresh k
      let (next,transfer) ← ofExcept (value c ds tmp level e)
      ds := next
      if let some d := transfer then
        code := code ++ #[.bind tmp none e,← giveBack d k]
      else code := code.push (.discard k e)
    | .ret k e =>
      let e := rhs e
      let live ← ofExcept (consume c ds k e)
      if live.isEmpty then code := code.push (.ret k e)
      else
        let tmp ← fresh k
        let finish ← cleanup live k
        if e matches .unit then code := code ++ finish ++ #[.ret k .unit]
        else code := code.push (.bind tmp (some c.func.result) e) ++ finish ++ #[.ret k (.var tmp)]
      falls := false
    | .branch k cond yes no =>
      ofExcept (inspect c ds (rhs cond))
      let a ← sub k yes
      let b ← sub k no
      code := code.push (.branch k (rhs cond) a.body b.body)
      falls := a.falls || b.falls
    | .cases k src arms =>
      let src := r src
      let debt := debt? ds src
      ds := remove ds src
      let mut branches := #[]
      falls := false
      for (tag,binder,arm) in arms do
        let mut inner := env
        let mut payload := binder
        let mut incoming := []
        if let some x := binder then
          let (x',env') ← enter c ds env x
          inner := env'
          payload := some x'
        if let some d := debt then
          let some (_,active) := d.shape.choice | throw (unbound k)
          if tag.text == active then
            let some x := payload | throw (unbound tag)
            let token ← if x.text == "_" then fresh x else pure x
            payload := some token
            incoming := [⟨token,d.pool,{d.shape with choice := none},level+1⟩]
        let b ← block c k ds inner (level+1) arm loopFrame incoming
        branches := branches.push (tag,payload,b.body)
        falls := falls || b.falls
      code := code.push (.cases k src branches)
    | .attempt k init x yes no =>
      ofExcept (inspect c ds (rhs init))
      let (x,env') ← enter c ds env x
      let a ← block c k ds env' (level+1) yes loopFrame
      let b ← sub k no
      code := code.push (.attempt k (rhs init) x a.body b.body)
      falls := a.falls || b.falls
    | .scope k xs =>
      let b ← sub k xs
      code := code.push (.scope k b.body)
      falls := b.falls
    | .loop k cond xs =>
      ofExcept (inspect c ds (rhs cond))
      let b ← block c k ds env (level+1) xs (some (level+1,ds))
      code := code.push (.loop k (rhs cond) b.body)
    | .jump k =>
      let some (floor,header) := loopFrame | throw (k.error "LOOP: 跳转必须位于循环内")
      let (leaving,kept) := ds.partition (·.depth ≥ floor)
      unless same kept header do throw (k.error "PARENT: 循环跳转改变了外层归还义务")
      code := code ++ (← cleanup leaving k) ++ #[st]
      falls := false
    | .unpack ctor ns src =>
      if holds ds (r src) then
        if let some d := debt? ds (r src) then
          if let .named n := d.shape.route.handleTy then
            ofExcept (requireFields (c.m.hiddenFields c.func) src n)
        throw (unbound src)
      let mut fields := #[]
      for key in ns do
        let (name,env') ← enter c ds env key
        if locals.contains key.text && holds ds (r key) then throw (unbound key)
        locals := key.text :: locals
        fields := fields.push name
        env := env'
      code := code.push (.unpack ctor fields (r src))
    | .write x e =>
      ofExcept (inspect c ds (rhs e))
      code := code.push (.write (r x) (rhs e))
    | .bindMatch {site := k, ..} _ _ _ | .propagate k _ _ =>
      if !ds.isEmpty || !env.isEmpty then
        throw (k.error "PARENT: 归还前的提前退出请用 match 显式分支")
      match st with
      | .bindMatch _ _ _ e | .propagate _ _ e => ofExcept (inspect c ds e)
      | _ => pure ()
      code := code.push st
    | _ => code := code.push st
  if falls then
    let (localDs,rest) := ds.partition (·.depth == level)
    unless same rest outer do throw (site.error "PARENT: 汇合时外层凭证或父对象已改变")
    code := code ++ (← cleanup localDs site)
  return ⟨code,falls⟩

def run (m : Module) : Check (Module × List String) := do
  unless m.funcs.any (fun f => f.parentSource.isSome || (f.isRelease && f.parentHandler?.isSome)) do
    return (m,[])
  let mut routes := []
  let mut fs := #[]
  for f in m.funcs do
    if f.isRelease then
      if let some k := f.parentHandler? then
        let (r,wrapper) ← route m f k
        routes := r :: routes
        fs := fs.push wrapper
        continue
    fs := fs.push f
  let m := {m with funcs := fs}
  let mut outputs := []
  for f in fs do
    if let some o ← summary m routes f then outputs := (f.name.text,o) :: outputs
  let bad := replacements m routes
  for r in routes do
    if bad.contains (r.handler.text,0) then
      throw (r.handler.error "PARENT: 归还方法不能替换整个父对象")
  let funcs ← fs.mapM fun f => do
    let ctx := Context.mk m routes outputs f bad
    let (b,_) ← (block ctx f.name [] [] 0 f.body).run 0
    return {f with body := b.body}
  -- 即使在没有本地发行记录的 ref 形参中，凭证也不能通过结构化 clone 复制。
  let tickets := routes.filterMap fun r => match r.handleTy with
    | .named n => some n
    | _ => none
  return ({m with funcs},tickets)

end Accord.Parent
