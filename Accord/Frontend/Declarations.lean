import Accord.IR.BodyViews

/-! L2 的声明视图。片段沿用输入词元，调用位置来自表达式树，不按文本搜索函数名。 -/
namespace Accord.Stage.Reflect
open Syntax

-- 视图只索引当前生成器收到的声明序列。下标由宿主对实际输入复核。
private def rawAt (decls : Array Tokens) : Call := fun args => do
  let #[_,i] := args | throw "L2: 需要声明视图和下标"
  let j ← index i
  let some ts := decls[j]? | throw s!"REFLECT: 声明下标 {j} 越界"
  intern ts

private def isFunction (ts : Tokens) : Bool :=
  ["fn","pub","total"].contains (word ts 0)

private def functionInfo (m : Module) : Call := fun args => do
  let #[raw] := args | throw "L2: 需要函数声明"
  let ts ← unbox raw
  let info ← ofExcept (partsOf m ts)
  let name ← intern #[info.decl.name]
  let head ← intern (ts.extract 0 info.paramsAt)
  let params ← intern (ts.extract info.paramsAt (info.resultAt-1))
  let result ← intern (ts.extract info.resultAt info.bodyAt)
  let body ← intern (ts.extract info.bodyAt ts.size)
  return .record #[raw,name,head,params,result,body,.scalar (if info.decl.params.isEmpty then 1 else 0)]

-- 当前仍指向顶层函数的名字。进入子块时复制集合，绑定在右侧求值后才生效。
private structure Names where
  targets : Std.HashSet String := {}
  bound : Std.HashSet String := {}
  snapshot : Module

private def Names.bind (ns : Names) (x : String) : Names :=
  {ns with targets := ns.targets.erase x, bound := ns.bound.insert x}

-- x.f() 在词法解析时保留完整路径，(x).f() 的调用词元则直接指向 f。
-- 与方法解析一致，模块名、已存在的限定入口和分配器调用均不作改写。
private def callSite? (ns : Names) (k : Token) : Option Nat := do
  if ns.targets.contains k.text then return k.col
  let [x,f] := k.text.splitOn "." | none
  guard (f != "try_new" && ns.bound.contains x && ns.targets.contains f)
  guard (find? ns.snapshot k.text).isNone
  return k.col + 2

private inductive Use where
  | direct | asValue

private abbrev Sites := Std.HashMap Nat Use

private partial def expressionSites (names : Names) (sites : Sites) (e : Expr) : Check Sites := do
  match e with
  | .call k args =>
    let start := if let some i := callSite? names k then sites.insert i .direct else sites
    args.foldlM (expressionSites names) start
  | .binary _ a b => expressionSites names (← expressionSites names sites a) b
  | .alloc _ v => expressionSites names sites v
  | .var x =>
    return if names.targets.contains x.text then sites.insert x.col .asValue else sites
  | _ => return sites

private partial def directSites (targets : Names) (body : Array Stmt) (init : Sites) : Check Sites := do
  let mut names := targets
  let mut sites := init
  for stmt in body do
    match stmt with
    | .bind x _ e | .bindOk _ x _ e =>
      sites ← expressionSites names sites e
      names := names.bind x.text
    | .unpack _ xs _ => for x in xs do names := names.bind x.text
    | .assign _ e | .write _ e | .ret _ e | .discard _ e | .propagate _ _ e =>
      sites ← expressionSites names sites e
    | .scope _ b => sites ← directSites names b sites
    | .branch _ e a b =>
      sites ← directSites names a (← expressionSites names sites e)
      sites ← directSites names b sites
    | .loop _ e b => sites ← directSites names b (← expressionSites names sites e)
    | .attempt _ e x a b =>
      sites ← directSites (names.bind x.text) a (← expressionSites names sites e)
      sites ← directSites names b sites
    | .cases _ _ arms =>
      for (_,x,b) in arms do
        let inner := x.map (fun k => names.bind k.text) |>.getD names
        sites ← directSites inner b sites
    | .jump _ => pure ()
    | _ => throw "REFLECT: 只接收展开前的函数体"
  return sites

-- 只为指定的直接调用前置一个实参。保留原有括号，仅在原实参非空时补逗号。
private def prependCalls (m : Module) : Call := fun args => do
  let #[raw,targets,value] := args | throw "L2: 需要函数、目标名称列表和实参名称"
  let ts ← unbox raw
  let arg ← spelling value
  let mut names : Names := {snapshot := m}
  for k in ← unbox targets do
    unless Parse.isName k.text do throw (k.error "REFLECT: 需要函数名称列表")
    names := {names with targets := names.targets.insert k.text}
  -- 宏可能把同一位置复制多次。只在私有副本上用独立序号定位，输出仍用原来的位置。
  if names.targets.contains arg then throw (ts[0]!.error s!"REFLECT: 实参名 {arg} 与目标函数重名")
  let indexed := ts.mapIdx fun i t => {t with col := i}
  let parts ← ofExcept (partsOf m indexed)
  for (p,_) in parts.decl.params do names := names.bind p.text
  let sites ← ofExcept (directSites names parts.decl.body {})
  let mut out := #[]
  let mut i := parts.bodyAt
  while i < ts.size do
    let t := ts[i]!
    out := out.push t
    match sites[i]? with
    | none => pure ()
    | some .asValue => throw (t.error "REFLECT: 无法自动改写作为值传递的函数")
    | some .direct =>
      unless word ts (i+1) == "(" do throw (t.error "REFLECT: 需要直接调用的实参列表")
      i := i+1
      let dep := {t with text := arg}
      let comma := {t with text := ","}
      if out.size > 1 && word out (out.size-2) == "." then
        -- obj.f(a) 要展开成 f(dep, obj, a)，不能把接收者当作写回依赖。
        let dot := out.size-2
        let start ← ofExcept (receiverStart out dot)
        out := out.extract 0 start ++ #[t,ts[i]!,dep,comma] ++ out.extract start dot
      else
        out := out.push ts[i]! |>.push dep
      if word ts (i+1) != ")" then out := out.push comma
    i := i+1
  intern out

def declarationCalls (m : Module) (src : Tokens) (site : Token) : Check (List (String × Call)) := do
  let ends ← Parse.declarationEnds (src.push {site with text := "<eof>"}) m.target m.handles
  let mut start := 0
  let mut slices := #[]
  for last in ends do
    slices := slices.push (src.extract start last)
    start := last
  let view : Call := fun args => do
    let #[source] := args | throw "L2: 需要声明序列"
    return .record #[source,.scalar ends.size]
  let test : Call := fun args => do
    let #[raw] := args | throw "L2: 需要声明"
    return .scalar (if isFunction (← unbox raw) then 1 else 0)
  return bodyCalls m ++ [("declarations_of",view),("raw_decl_at",rawAt slices),("is_function",test),
    ("function_info",functionInfo m),("prepend_calls",prependCalls m)]

end Accord.Stage.Reflect
