import Accord.Frontend.Declarations

/-! 把声明生成器编译成独立的 Accord 程序。生成的词元回到普通解析和检查入口。 -/
namespace Accord.Stage.Reflect

open Syntax

structure Generator where
  name : Token
  params : Array (Token × Ty)
  kind : String
  body : Tokens
  deriving Inhabited

private def cut (ts : Tokens) (start stop : Nat) : Tokens :=
  (ts.extract start stop).push ts.back!

private def Generator.takesModule (g : Generator) :=
  g.params.back?.any (·.2 == .named "Decls")

-- 末尾的 Decls 参数接收调用点之后的声明。纯 quote 模板仍由先前的词元展开器处理。
-- 导出仅保存声明宏本身的词元，不带 pub、模块私有环境或文件末尾标记。
-- 导入方按原有规则在调用点展开。私有宏和普通函数仍由各自的文件处理。
private def collect (ts : Tokens) (initial : Array Generator) (enabled := true) :
    Check (Tokens × Array Generator × Tokens) := do
  let mut out : Tokens := #[]
  let mut exposed := #[]
  let mut gs := initial
  let mut i := 0
  while i < ts.size do
    let t := ts[i]!
    let publicFn := out.back?.any (·.text == "pub")
    if (enabled || publicFn) && t.text == "fn" && word ts (i+2) == "=" then
      let mut j := i+1
      while j < ts.size && !["{",";"].contains (word ts j) do j := j+1
      let kind := word ts (j-1)
      if word ts j == "{" && ["Decl","Decls"].contains kind then
        let stop ← after ts j
        let (f,_) ← (Parse.func false).run {ts := ts.extract i (j+1) ++ cut ts (stop-1) stop}
        let suffix := kind == "Decls" && f.params.back?.any (·.2 == .named "Decls") &&
          word ts (j+1) != "quote"
        let ps := if suffix then f.params.pop else f.params
        if !f.params.isEmpty && ps.all (fun (_,a) => ["Type","Identifier","Interface"].contains (toString a)) then
          if gs.any (·.name.text == f.name.text) then throw (f.name.error "DUPLICATE: 声明生成器重名")
          unless f.constraints.isEmpty && f.clauses.isEmpty && (f.params.map (·.1.text)).toList.eraseDups.length == f.params.size do
            throw (f.name.error "REFLECT: 生成器需要互异的编译期参数，不接受附加契约")
          if publicFn then
            out := out.pop
            exposed := exposed ++ ts.extract i stop
          gs := gs.push ⟨f.name,f.params,kind,ts.extract (j+1) (stop-1)⟩
          i := stop
          continue
        if publicFn && word ts (j+1) == "quote" then
          -- 纯 quote 声明模板留给 Syntax 校验和展开。
          out := out.pop
          exposed := exposed ++ ts.extract i stop
    if t.text == "{" then
      let stop ← after ts i
      out := out ++ ts.extract i stop
      i := stop
    else
      out := out.push t
      i := i+1
  return (out,gs,exposed)

-- 宿主入口与普通函数使用同一套实参检查。只有预置签名能登记，执行时由只读调用表接管。
private def prototype (k : Token) (args : List Ty) (result : Ty) : Func :=
  let ps := args.zipIdx.map fun (a,i) => ({k with text := s!"__#arg{i}"},a)
  let call := Expr.call k (ps.toArray.map fun (x,_) => Expr.var x)
  {name := k, exported := false, groups := [ps], result, body := #[.ret k call]}

private def prelude (site : Token) (withDecls : Bool) : Check Module := do
  let extra := if withDecls then include_str "../../stdlib/lang/declarations.ac" else ""
  let m ← Parse.program ((include_str "../../stdlib/lang/reflect_types.ac") ++ "\n" ++ extra)
  let mut fs := #[]
  for (k,t) in m.interfaces.flatMap (·.methods) do
    let mut args := #[]
    let mut r := t
    repeat
      let .arrow [a] rest := r | break
      if a != .unit then args := args.push a
      r := rest
    fs := fs.push (prototype {site with text := k.text} args.toList r)
  -- 句柄的内部字段名不能从用户源代码拼出。
  let records := m.records.map fun d =>
    {d with fields := d.fields.map fun (k,a) => (if k.text == "key" then {k with text := "__#key"} else k,a)}
  return {m with records, interfaces := #[], funcs := m.funcs ++ fs}

private def emit (t : Token) (s : String) : Check Tokens := do
  return (← Parse.lex s).pop.map fun x => {t with text := x.text}

-- 只展开生成器体内的反射视图遍历。quote 内的代码交给展开后的语句解析。
private partial def lowerViewLoops (ts : Tokens) : Check Tokens := do
  let mut out := #[]
  let mut i := 0
  while i < ts.size do
    let t := ts[i]!
    if t.text == "quote" && word ts (i+1) == "{" then
      let stop ← after ts (i+1)
      out := out ++ ts.extract i stop
      i := stop
      continue
    if t.text == "for" && word ts (i+2) == "in" then
      let mut j := i+3
      while j < ts.size && !["{",";","}"].contains (word ts j) do
        if word ts j == "(" then j ← after ts j
        else j := j+1
      let name := ts[i+1]!
      unless Parse.isName name.text && j > i+3 && word ts j == "{" do
        throw (t.error "REFLECT: for 需要绑定名、视图和循环体")
      let stop ← after ts j
      -- 只求值一次。由普通方法解析按接收者类型选择 view_at，保留调用与循环的执行预算。
      let code ← emit t "{ let view = "
      let test ← emit t "; let index: usize = 0; while index < view.len { let element = (view).view_at(index); index = index + 1;"
      let rename := fun (x : Token) => if ["view","index"].contains x.text then
        {x with text := s!"__#{x.text}{t.line}_{t.col}"} else if x.text == "element" then name else x
      out := out ++ code.map rename ++ ts.extract (i+3) j ++ test.map rename
      out := out ++ (← lowerViewLoops (ts.extract (j+1) (stop-1))) ++ (← emit t "} }")
      i := stop
    else
      out := out.push t
      i := i+1
  return out

private def generatorBody (g : Generator) (m : Module) (host : Run.SyntaxHost) :
    Check (Module × Run.SyntaxHost × Array Stmt) := do
  let ts ← lowerViewLoops g.body
  let mut fs := m.funcs
  let mut table := host.calls
  let mut code := #[{g.name with text := "{"}]
  let mut i := 0
  while i < ts.size do
    let t := ts[i]!
    if t.text != "quote" || word ts (i+1) != "{" then
      code := code.push (if t.text == "Type" then {t with text := "RefType"} else t)
      i := i+1
      continue
    let stop ← after ts (i+1)
    let body := ts.extract (i+2) (stop-1)
    let k := {t with text := s!"__#quote{i}"}
    let mut holes := #[]
    for x in body, j in [:body.size] do
      if x.text == "#" then
        unless Parse.isName (word body (j+1)) do throw (x.error "REFLECT: # 后需要名称")
        holes := holes.push body[j+1]!
    fs := fs.push (prototype k (List.replicate holes.size Ty.i32) (.named "SyntaxValue"))
    table := (k.text,render body) :: table
    code := code ++ #[k,{t with text := "("}]
    for h in holes, j in [:holes.size] do
      if j != 0 then code := code.push {h with text := ","}
      code := code.push h ++ #[{h with text := "."},{h with text := "__#key"}]
    code := code.push {t with text := ")"}
    i := stop
  let (stmts,_) ← Parse.block.run {ts := code ++ #[{g.name with text := "}"},{g.name with text := "<eof>"}]}
  for (n,p) in (scan [] stmts [] true).sites do
    if ["RefType","Interface","Identifier","SyntaxValue","Fields","Methods","Decls","Declarations","FunctionDecl",
        "Parameters","Statements","Expressions","Parameter","Statement","Expression"].contains n then
      throw (p.error "REFLECT: 编译期句柄只能由编译器提供")
  return ({m with funcs := fs},{host with calls := table},stmts)

private def argument (m : Module) (importedTypes : List Token) (p : Token) (kind : Ty) (arg : Tokens) : Check Unit := do
  if kind == typeTy then
    let t ← readType m arg
    -- 直接导入的具体类型可按名字传给声明宏，不把它的字段或构造器放进反射快照。
    Data.valid m importedTypes p t
    return
  let #[x] := arg | throw (p.error "REFLECT: 需要一个名称")
  unless Parse.isName x.text do throw (x.error "REFLECT: 无效的名称")
  if kind == .named "Interface" && x.text != "Copy" && !m.interfaces.any (·.name.text == x.text) then
    throw (x.error s!"INTERFACE: 未声明的接口 {x.text}")

private def constant (x : Token) (ty : String) (key : Nat) : Stmt :=
  .bind x none (.call {x with text := ty} #[.num x key])

abbrev Prepare := Module → Limits → Check (Module × Limits)

private def generate (prepare : Prepare) (snapshot : Module) (importedTypes : List Token)
    (g : Generator) (args : Array Tokens) (site : Token)
    (limits : Limits) : Check (Tokens × Limits) := do
  unless args.size == g.params.size do throw (site.error "REFLECT: 实参个数不符")
  let mut init := #[]
  for (p,kind) in g.params, a in args, i in [:args.size] do
    if kind != .named "Decls" then argument snapshot importedTypes site kind a
    init := init.push (constant p (if kind == typeTy then "RefType" else toString kind) i)
  -- 只有 Copy 是内置接口，普通接口由当前可见声明提供。
  let names := ("Copy" :: snapshot.interfaces.toList.map (·.name.text)).eraseDups
  let mut pieces := args
  for name in names do
    if g.params.any (·.1.text == name) then continue
    let k := {site with text := name}
    init := init.push (constant k "Interface" pieces.size)
    pieces := pieces.push #[k]
  let extra ← if g.takesModule then declarationCalls snapshot args.back! site else pure []
  let host : Run.SyntaxHost := ⟨{pieces,remaining := limits.tokens,expansion := limits.expansions},extra ++ calls snapshot⟩
  let (m,host,body) ← generatorBody g (← prelude site g.takesModule) host
  let f : Func := {name := {site with text := "main"}, exported := false, groups := [[]],
                    result := .named "SyntaxValue", body := init ++ body}
  let m := {m with target := snapshot.target, funcs := m.funcs.push f}
  -- 只引入生成器实际调用的 Vec 库，不导入目标程序的函数和 FFI。
  let usesVec := (scan [] body [] true).names.any fun n => n.startsWith "Vec." || n.startsWith "vec."
  let libs := if usesVec && snapshot.libraries.contains "collections.vec" then #[{site with text := "collections.vec"}] else #[]
  let (m,next) ← prepare (← Stdlib.attach libs m) limits
  let ps ← compile (← Data.prepare m limits.instances) false
  let some p := ps.find? (·.name == "main") | throw "L2: 缺少生成器"
  let exec : Run.Execution := {remaining := some limits.heap, fuel := next.steps, events := none, syntaxHost := some host}
  let done ← Run.executeCode ps 1 p.code {exec}
  let .record #[key] ← Run.finish done | throw "L2: 需要声明"
  unless done.exec.remaining == some limits.heap do
    throw "LEAK: 声明生成器未归还临时资源"
  let some final := done.exec.syntaxHost | throw "L2: 反射会话丢失"
  let (ts,_) ← (piece key).run final.state
  -- 只交接源码，生成器中的名字和句柄不进入 L1。
  let ts := if g.takesModule then ts else ts.map fun t => {site with text := t.text}
  let left := {next with steps := done.exec.fuel, tokens := final.state.remaining, expansions := limits.expansions - 1}
  let (ts,left) ← expandGenerated ts left
  validateClosed site g.kind ts
  return (ts,left)

def expand (prepare : Prepare) (imports : Array Token) (body : Tokens) (target : IntTarget) (limits : Limits)
    (imported : Tokens := #[]) (importedTypes : List Token := []) :
    Check (Tokens × Array Token × Limits × Tokens) := do
  -- 声明生成器在 L2 登记，其依赖的普通库留给生成物。导入本身不执行平台调用。
  let mut libs := #[]
  let mut base := #[]
  let mut templates := #[]
  let mut pending := imports.toList
  let mut seen := []
  while !pending.isEmpty do
    let k :: rest := pending | break
    pending := rest
    if seen.contains k.text then continue
    seen := k.text :: seen
    let some source := Stdlib.generators? k.text | do
      libs := libs.push k
      continue
    let (deps,code) ← Stdlib.split (← Parse.lexSource {file := "std." ++ k.text, body := source})
    pending := pending ++ deps.toList.map fun dep => {k with text := dep.text}
    -- 库中的纯 quote 模板与用户模板共用展开器。只把生成器登记到 L2 调用表。
    let (rest,gs,_) ← collect code base
    templates := templates ++ rest.pop
    base := gs
  let (ordinary,body) ← Stdlib.withTemplates libs (templates ++ imported ++ body)
  libs := ordinary
  let enabled := !base.isEmpty || !imported.isEmpty
  let (ts,gs,exposed) ← if enabled || body.any (·.text == "pub") then collect body base enabled
    else pure (body,base,#[])
  if gs.isEmpty then
    let (ts,left) ← expandWithBudget ts limits
    return (ts,libs,left,exposed)
  let (src,left) ← expandWithBudget ts limits (gs.toList.map (·.name.text))
  let mut left := left
  let mut out := #[]
  let mut i := 0
  while i < src.size do
    let t := src[i]!
    if t.text == "{" then
      let stop ← after src i
      out := out ++ src.extract i stop
      i := stop
      continue
    if word src (i+1) == "!" then
      let some g := gs.find? (·.name.text == t.text) | throw (t.error "REFLECT: 未知生成器")
      if left.expansions == 0 then throw (t.error "LIMIT: L2 语法展开次数超限")
      let (args,stop) ← invocation src i
      unless word src stop == ";" do throw (t.error "REFLECT: 生成声明后需要分号")
      let snapshot ← Stdlib.parseWithImports libs (out.push src.back!) target
      if g.takesModule then
        -- 连续的模块变换按调用顺序应用。普通声明生成器可放在这组调用之前。
        let mut transforms := #[(g,args,t)]
        let mut first := stop+1
        while word src (first+1) == "!" do
          let site := src[first]!
          let some next := gs.find? (·.name.text == site.text) | break
          unless next.takesModule do break
          let (xs,endPos) ← invocation src first
          unless word src endPos == ";" do throw (site.error "REFLECT: 模块变换后需要分号")
          transforms := transforms.push (next,xs,site)
          first := endPos+1
        let mut part := src.extract first (src.size-1)
        for (transform,xs,site) in transforms do
          if left.expansions == 0 then throw (site.error "LIMIT: L2 语法展开次数超限")
          let (decls,next) ← (generate prepare snapshot importedTypes transform (xs.push part) site left).mapError
            fun e => site.error s!"L2: {site.text}! {e}"
          part := decls
          left := next
        return (out ++ part.push src.back!,libs,left,exposed)
      let (decls,next) ← (generate prepare snapshot importedTypes g args t left).mapError fun e => t.error s!"L2: {t.text}! {e}"
      out := out ++ decls
      left := next
      i := stop+1
    else
      out := out.push t
      i := i+1
  return (out,libs,left,exposed)

end Accord.Stage.Reflect
