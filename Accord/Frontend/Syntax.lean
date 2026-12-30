import Accord.Frontend.Parser

/-! 语法模板只在带 ! 的位置展开。保留参数的词法来源，模板中的局部绑定使用私有名字。 -/
namespace Accord.Stage

structure Limits where
  steps : Nat := 100000
  heap : Nat := 256
  instances : Nat := 256
  expansions : Nat := 1024
  tokens : Nat := 200000
  deriving Inhabited, BEq

namespace Syntax
open Parse
abbrev Tokens := Array Token

private def contractKind (s : String) := s == "Constraint" || s == "Constraints"

private structure Rule where
  name : Token
  params : List (String × String)
  result : String
  body : Tokens
  deriving Inhabited

-- 返回闭合括号后的位置，保留嵌套分隔符。
def after (ts : Tokens) (start : Nat) : Except String Nat := do
  let mut stack := []
  for i in [start:ts.size] do
    let t := ts[i]!
    match t.text with
    | "(" => stack := ")" :: stack
    | "{" => stack := "}" :: stack
    | ")" | "}" =>
      if stack.head? != some t.text then throw (t.error "MACRO: 括号不匹配")
      stack := stack.drop 1
      if stack.isEmpty then return i+1
    | _ => pure ()
  throw (ts[start]!.error "MACRO: 缺少右括号")

def word (ts : Tokens) (i : Nat) := (ts[i]?.map Token.text).getD ""

private def declarationKind (s : String) := s == "Decl" || s == "Decls"

private def Rule.moduleTransform (r : Rule) :=
  r.result == "Decls" && r.params.map Prod.snd == ["Decls"]

private def collect (ts : Tokens) : Except String (Tokens × Array Rule) := do
  let mut rules := #[]
  let mut out := #[]
  let mut i := 0
  while i < ts.size do
    let t := ts[i]!
    if t.text == "{" then
      let stop ← after ts i
      out := out ++ ts.extract i stop
      i := stop
      continue
    if t.text == "fn" && word ts (i+2) == "=" then
      let mut j := i+1
      while j < ts.size && word ts j != "{" && word ts j != ";" do j := j+1
      if word ts j == "{" && word ts (j+1) == "quote" && word ts (j+2) == "{" then
        if out.back?.any (fun (x : Token) => x.text == "pub") then
          throw (t.error "MACRO: 暂不导出语法模板")
        let stop ← after ts (j+2)
        unless word ts stop == "}" do throw (t.error "MACRO: quote 后需要函数结束")
        let head := ts.extract i (j+1) ++ #[ts[stop]!,ts.back!]
        let (f,_) ← (func false).run {ts := head}
        if let some source := f.parentSource then
          throw (source.error "PARENT: 语法模板没有运行时父对象")
        if rules.any (fun (r : Rule) => r.name.text == f.name.text) then
          throw (f.name.error "DUPLICATE: 模板重名")
        let result := toString f.result
        let mut ps := []
        for (x,a) in f.params do
          let kind := toString a
          if contractKind result then
            unless ["Expr","Interface","Type","Identifier"].contains kind do
              throw (x.error "MACRO: 约束模板形参需要 Expr、Interface、Type 或 Identifier")
          else unless ["Expr","Stmt"].contains kind || (declarationKind result && declarationKind kind) do
            throw (x.error "MACRO: 模板形参需要 Expr 或 Stmt，声明模板也可接收 Decl 或 Decls")
          if (ps.lookup x.text).isSome then throw (x.error "DUPLICATE: 模板形参重名")
          ps := (x.text,toString a) :: ps
        unless contractKind result || ["Expr","Stmt","Decl","Decls"].contains result do
          throw (t.error "MACRO: quote 需要语法结果类型")
        rules := rules.push ⟨f.name,ps.reverse,result,ts.extract (j+3) (stop-1)⟩
        i := stop+1
        continue
    out := out.push t
    i := i+1
  return (out,rules)

def arguments (ts : Tokens) (start stop : Nat) : Array Tokens := Id.run do
  if start == stop then return #[]
  let mut level := 0
  let mut k := start
  let mut args := #[]
  for j in [start:stop] do
    match ts[j]!.text with
    | "(" | "{" => level := level+1
    | ")" | "}" => level := level-1
    | "," => if level == 0 then
        args := args.push (ts.extract k j)
        k := j+1
    | _ => pure ()
  return args.push (ts.extract k stop)

-- 标准绑定模板与用户模板走同一套解析、替换和预算。模板本身不导入运行期声明。
private def prelude : Except String (Array Rule) := do
  let (_,rules) ← collect (← lex (include_str "../../stdlib/core/propagation.ac"))
  return rules

def hasInvocation (ts : Tokens) : Bool := ts.any (·.text == "!")

-- 最终生成物必须检查声明数量。写回仍含 !，此时也要检查。
def validateClosed (site : Token) (kind : String) (ts : Tokens) : Except String Unit := do
  let eof := {site with text := "<eof>"}
  let tokens := ts.push eof
  if kind == "Expr" then
    let (_,s) ← bindingValue.run {ts := tokens}
    if s.pos != ts.size then throw (site.error "MACRO: 需要单个表达式")
  else if kind == "Stmt" then
    let (_,s) ← block.run {ts := #[{site with text := "{"}] ++ ts ++ #[{site with text := "}"},eof]}
    if s.pos != ts.size+2 then throw (site.error "MACRO: 需要语句")
  else
    -- 只数源码顶层声明，函数内提升的匿名函数不额外占用一个 Decl。
    let ends ← Parse.declarationEnds tokens {} #[]
    if kind == "Decl" && ends.size != 1 then throw (site.error "MACRO: 需要单个声明")

-- 单独解析被丢弃的实参，避免 ignore! 吞掉损坏的源码。
-- 内层模板还没展开时留给后续展开和生成物的解析。
private def validate (site : Token) (kind : String) (ts : Tokens) : Except String Unit := do
  unless hasInvocation ts do validateClosed site kind ts

private def substitute (r : Rule) (args : Array Tokens) (site : Token)
    (serial budget : Nat) : Except String Tokens := do
  unless args.size == r.params.length do throw (site.error "MACRO: 参数个数不符")
  let mut values := []
  for (x,kind) in r.params, arg in args do
    if arg.isEmpty && kind != "Decls" then throw (site.error "MACRO: 空语法参数")
    if ["Interface","Type","Identifier"].contains kind then
      -- 这里传递模板形参名，等约束附着到签名后再解析其身份。
      unless arg.size == 1 && isName arg[0]!.text do
        throw (site.error s!"MACRO: {kind} 需要单个名称")
      values := (x,arg) :: values
      continue
    validate site kind arg
    if declarationKind kind then
      -- 声明片段保留原词元及作用域，不加表达式括号或语句块。
      values := (x,arg) :: values
      continue
    let left := if kind == "Expr" then "(" else "{"
    let right := if kind == "Expr" then ")" else "}"
    values := (x,#[{site with text := left}] ++ arg ++ #[{site with text := right}]) :: values
  let mut out := #[]
  let mut bindings : List (String × String) := []
  let mut scopes := []
  let mut pending : Option (String × String) := none
  let mut splice := false
  let mut prev := ""
  for t in r.body, j in [:r.body.size] do
    if splice then
      let some arg := values.lookup t.text | throw (t.error "MACRO: 未知插入参数")
      out := out ++ arg
      splice := false
    else if t.text == "#" then splice := true
    else if prev == "let" then
      if !isName t.text || !(["=",":"].contains (word r.body (j+1))) then
        throw (t.error "MACRO: 模板内只支持单名 let")
      let id := s!"__quote#{serial}#{j}#{t.text}"
      pending := some (t.text,id)
      let source := if contractKind r.result then site else t
      out := out.push {source with text := id}
    else
      if t.text == "{" then scopes := bindings :: scopes
      if t.text == "}" then
        bindings := scopes.headD []
        scopes := scopes.drop 1
      if t.text == ";" then
        if let some b := pending then bindings := b :: bindings
        pending := none
      let id := if prev == "." then t.text else (bindings.lookup t.text).getD t.text
      let source := if contractKind r.result then site else t
      out := out.push {source with text := id}
    if out.size > budget then throw (site.error "LIMIT: L2 展开长度超限")
    prev := t.text
  if splice then throw (site.error "MACRO: 缺少插入参数")
  return out

private def wrapped (site : Token) (left right : String) (ts : Tokens) :=
  #[{site with text := left}] ++ ts ++ #[{site with text := right}]

-- 纯模板、约束和反射生成器共用调用边界，空括号给出零个显式实参。
def invocation (src : Tokens) (i : Nat) : Except String (Array Tokens × Nat) := do
  unless word src (i+2) == "(" do throw (src[i]!.error "MACRO: 调用写作 name!(参数)")
  let stop ← after src (i+2)
  return (arguments src (i+3) (stop-1),stop)

private def emptyInvocation (src : Tokens) (i : Nat) :=
  word src (i+1) == "!" && word src (i+2) == "(" && word src (i+3) == ")"

-- primary 把 -1 读作一个字面量，但表达式 1 - 2.m!() 中的减号不属于 2。
private def signedLiteral (src : Tokens) (pos : Nat) : Bool :=
  let before := word src (pos-2)
  pos > 0 && word src (pos-1) == "-" && (word src pos).toList.head?.any Char.isDigit &&
    (pos == 1 || prec before != 0 || ["(", "{", ";", ",", "=", "return", "if", "while"].contains before)

-- 匿名函数的末尾和上一条 if 的末尾都可能紧邻 (x)。只有前者属于接收者。
private def lambdaStart? (src : Tokens) (last : Nat) : Option Nat := Id.run do
  let mut i := last
  let mut depth := 1
  while i > 0 && depth != 0 do
    i := i-1
    if word src i == "}" then depth := depth+1
    if word src i == "{" then depth := depth-1
  while i > 0 do
    i := i-1
    let t := word src i
    if t == "fn" then return some i
    if ["=", ";", "{", "}"].contains t then break
  return none

-- x.m!(a) 把 x 的原始词元作为第一个 Expr。向左只跨越完整调用、分组与点路径，
-- 遇到二元运算就停。接收者与普通实参一样在 substitute 中验证。
def receiverStart (src : Tokens) (dot : Nat) : Except String Nat := do
  let mut pos := dot
  repeat
    if pos == 0 then throw (src[dot]!.error "MACRO: 缺少后缀宏的接收者")
    pos := pos-1
    if word src pos == ")" then
      let mut level := 1
      while pos > 0 && level > 0 do
        pos := pos-1
        if word src pos == ")" then level := level+1
        if word src pos == "(" then level := level-1
      if level != 0 then throw (src[dot]!.error "MACRO: 接收者括号不匹配")
      let prev := word src (pos-1)
      if pos > 0 && (prev == ")" || isName prev || prev == "clone" || prev == Stdlib.cellName) then continue
      if pos > 0 && prev == "}" then
        if let some start := lambdaStart? src (pos-1) then return start
    else if word src pos == "}" then
      if let some start := lambdaStart? src pos then return start
    if signedLiteral src pos then return pos-1
    if pos == 0 || word src (pos-1) != "." then break
    pos := pos-1
  return pos

-- 旧式写回的失败载荷可能还携带被移出的值，不能用普通的提前返回取代。
-- 只保留完整的「路径 = 接收者.try!();」，包括嵌套字段，排除 let 和带类型的 let。
private def writeback (src : Tokens) (i : Nat) : Bool := Id.run do
  if i < 3 || word src i != "try" || word src (i-1) != "." ||
      !emptyInvocation src i || word src (i+4) != ";" then return false
  let .ok start := receiverStart src (i-1) | return false
  if start < 3 || word src (start-1) != "=" then return false
  let mut pos := start-2
  while pos ≥ 2 && word src (pos-1) == "." do pos := pos-2
  return pos > 0 && isName (word src pos) && ["{","}",";"].contains (word src (pos-1))

-- 连续的顶层 Decls -> Decls 调用共享一个后缀。按书写顺序把前一份输出传给下一项。
-- 已收集的模板定义和调用点之前的声明不在输入中，末尾保留原文件的 EOF。
private def expandSuffix (rules : Array Rule) (src : Tokens) (start count remaining limit : Nat) :
    Except String (Tokens × Nat × Nat) := do
  let mut pending := #[]
  let mut i := start
  while emptyInvocation src i do
    let some r := rules.find? (·.name.text == src[i]!.text) | break
    unless r.moduleTransform do break
    if count + pending.size ≥ limit then throw (src[i]!.error "LIMIT: L2 语法展开次数超限")
    pending := pending.push (r,src[i]!)
    i := i + 4
    if word src i == ";" then i := i + 1
  let mut body := src.extract i (src.size-1)
  let mut left := remaining
  for (r,t) in pending, serial in [count:count + pending.size] do
    body ← substitute r #[body] t serial left
    left := left - body.size
  return (src.extract 0 start ++ body.push src.back!,count + pending.size,left)

private def expandRules (src : Tokens) (limits : Limits) (rules : Array Rule)
    (deferred : List String) (generated : Bool) : Except String (Tokens × Limits) := do
  let standard ← prelude
  for r in standard do
    if deferred.contains r.name.text then throw (r.name.error "DUPLICATE: 声明生成器与预置模板重名")
  for r in rules do
    if standard.any (·.name.text == r.name.text) then throw (r.name.error "DUPLICATE: 与预置模板重名")
    if deferred.contains r.name.text then throw (r.name.error "DUPLICATE: 模板与声明生成器重名")
  if !rules.isEmpty then
    for j in [:src.size] do
      if ["struct","enum"].contains (word src j) && ["Expr","Stmt","Decl","Decls","Constraint","Constraints"].contains (word src (j+1)) then
        throw (src[j]!.error "MACRO: 语法类型与本地声明同名")
  let mut src := src
  let mut i := 0
  let mut count := 0
  let mut remaining := limits.tokens
  let mut depth := 0
  while i < src.size do
    let t := src[i]!
    if word src (i+1) != "!" then
      if t.text == "{" || t.text == "(" then depth := depth + 1
      if t.text == "}" || t.text == ")" then depth := depth - 1
      if rules.any (fun r => r.name.text == t.text && !contractKind r.result) && word src (i+1) != ":" then
        throw (t.error "MACRO: 展开调用需要 !")
      i := i+1
      continue
    if writeback src i || deferred.contains t.text then
      i := i+1
      continue
    let r ← match rules.find? (·.name.text == t.text) with
      | some r => pure r
      | none => do
        let some r := standard.find? (·.name.text == t.text)
          | throw (t.error (if generated then "REFLECT: 生成的声明不能再次请求展开" else "MACRO: 未声明的模板"))
        pure {r with body := r.body.map fun k => {t with text := k.text}}
    if count ≥ limits.expansions then throw (t.error "LIMIT: L2 语法展开次数超限")
    if r.moduleTransform && depth != 0 then
      throw (t.error "MACRO: 模块模板只能在顶层展开")
    if r.moduleTransform && emptyInvocation src i then
      let (next,n,left) ← expandSuffix rules src i count remaining limits.expansions
      src := next
      count := n
      remaining := left
      continue
    let (args,stop) ← invocation src i
    let mut args := args
    if i > 0 && word src (i-1) == "." then
      unless ["Expr","Stmt"].contains r.result && r.params.head?.any (·.2 == "Expr") do
        throw (t.error "MACRO: 后缀宏需要 Expr 首参和 Expr 或 Stmt 结果")
      let start ← receiverStart src (i-1)
      args := #[src.extract start (i-1)] ++ args
      i := start
    let body ← substitute r args t count remaining
    count := count+1
    -- 约束要在嵌套宏全部展开后，由签名解析器检查种类、数量和附着位置。
    unless contractKind r.result do validate t r.result body
    let part := match r.result with
      | "Constraint" | "Constraints" => wrapped t ("#" ++ r.result) "#endConstraint" (#[t] ++ body)
      | "Expr" => wrapped t "(" ")" body
      | "Stmt" => wrapped t "{" "}" body
      | _ => body
    if part.size > remaining then throw (t.error "LIMIT: L2 展开长度超限")
    remaining := remaining-part.size
    let endPos := if r.result != "Expr" && word src stop == ";" then stop+1 else stop
    src := src.extract 0 i ++ part ++ src.extract endPos src.size
  return (src,{limits with expansions := limits.expansions - count, tokens := remaining})

def expandWithBudget (ts : Tokens) (limits : Limits) (deferred : List String := []) : Except String (Tokens × Limits) := do
  if !(hasInvocation ts || ts.any (·.text == "quote")) then return (ts,limits)
  let (src,rules) ← collect ts
  expandRules src limits rules deferred false

-- 生成物仅可使用预置模板。既不收集新定义，也不进入用户模板或声明生成器。
def expandGenerated (ts : Tokens) (limits : Limits) : Except String (Tokens × Limits) := do
  if !hasInvocation ts then return (ts,limits)
  expandRules ts limits #[] [] true

def expand (ts : Tokens) (limits : Limits) : Except String Tokens := do
  return (← expandWithBudget ts limits).1

end Syntax
end Accord.Stage
