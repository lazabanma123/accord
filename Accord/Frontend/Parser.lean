import Accord.Frontend.Lambdas

namespace Accord
namespace Parse

structure Cursor where
  ts : Array Token
  target : IntTarget := {}
  pos : Nat := 0
  handles : Array Handle := #[]
  locals : List (String × Intent) := []
  lambdas : Array Func := #[]

abbrev Parser := StateT Cursor (Except String)

def peek (offset := 0) : Parser Token := do
  let st ← get
  return st.ts[st.pos + offset]?.getD st.ts.back!

def next : Parser Token := do
  let t ← peek
  if t.text == "<eof>" then throw (t.error "意外的文件结尾")
  modify fun st => {st with pos := st.pos + 1}
  return t

def accept (s : String) : Parser Bool := do
  if (← peek).text != s then return false
  let _ ← next
  return true

def expect (s : String) : Parser Unit := do
  unless ← accept s do
    let t ← peek
    throw (t.error s!"需要 '{s}'，读到 '{t.text}'")

def isName (s : String) :=
  s.toList.head?.any first && !s.startsWith "b'" && (Ty.builtin? s).isNone &&
    !["Type","Module","ref","mut","let","return","if","else","while","break","continue","fn","true","false","not","and","or","clone","heap","pub","struct","enum","match",Stdlib.cellName,"Heap","interface","impl","for","extern","with","mock","repr"].contains s

def name : Parser Token := do
  let t ← next
  unless isName t.text do throw (t.error "需要标识符")
  return t

-- 每层括号只消费自己的逗号，表达式、类型和解构共享同一条边界规则。
private def argumentsOf {α : Type} (item : Parser α) (allowEmpty := true) : Parser (Array α) := do
  expect "("
  let mut xs := #[]
  if allowEmpty && (← accept ")") then return xs
  repeat
    xs := xs.push (← item)
    unless ← accept "," do break
  expect ")"
  return xs

-- 函数类型整体加括号。组内逗号约束一次交接的实参数目。
partial def ty : Parser Ty := do
  if ← accept "(" then
    if ← accept ")" then return .unit
    let firstArg ← ty
    if ← accept ")" then return firstArg
    let mut ps := #[firstArg]
    while ← accept "," do ps := ps.push (← ty)
    expect "->"
    let r ← ty
    expect ")"
    return .arrow (if ps == #[.unit] then [] else ps.toList) r
  let t ← next
  if ["ref","mut"].contains t.text then
    throw (t.error "PARAM: ref 和 mut 只能修饰形参、局部借用或单源投影的成功出口")
  if t.text == Stdlib.cellName then
    expect "("
    let a ← ty
    expect ")"
    return Ty.owned a
  if let some a := Ty.builtin? t.text then return a
  match t.text with
  | "Type" | "Module" => return .named t.text
  | "Array" =>
    expect "("
    let kind ← next
    let some k := IntKind.parse kind.text | throw (kind.error "TYPE: Array 需要整数元素类型")
    expect ","
    let size ← next
    let some n := nat? size.text | throw (size.error "ARRAY_LENGTH: 需要正整数字面量")
    expect ")"
    let target := (← get).target
    let some width := (Ty.integer k).byteWidth? target | throw (kind.error "LAYOUT: 未知元素宽度")
    unless n > 0 && (target.range .usize).fits (n * width : Nat) do
      throw (size.error "ARRAY_LENGTH: 数组大小必须为正且不超出 usize")
    return .fixedArray k n
  | "Heap" => throw (t.error "TYPE: Heap(T) 已改名为 Owned(T)，分配仍用 heap.new")
  | _ =>
    if isName t.text then
      let mut t := t
      while ← accept "." do
        let k ← name
        t := {t with text := t.text ++ "." ++ k.text}
      if let some h := (← get).handles.find? (·.name.text == t.text) then
        return .handle t.text h.release.text
      if (← peek).text != "(" then return .named t.text
      return .applied t.text (← argumentsOf ty false).toList
    throw (t.error "需要类型")

def prec : String → Nat
  | "or" => 1
  | "and" => 2
  | "==" | "!=" => 3
  | "<" | "<=" | ">" | ">=" => 4
  | "|" => 5
  | "^" => 6
  | "&" => 7
  | "<<" | ">>" => 8
  | "+" | "-" => 9
  | "*" | "/" | "%" => 10
  | _ => 0

-- 源码标识符不含点，路径保留起点位置。最后一段 read() 和 write() 是访问操作。
def path (x : Token) : Parser Token := do
  let mut t := x
  while (← peek).text == "." do
    if ((← peek 1).text == "write" && (← peek 2).text == "(") || (← peek 2).text == "!" ||
       ((← peek 1).text == "read" && (← peek 2).text == "(" && (← peek 3).text == ")") then break
    expect "."
    let k ← name
    t := {t with text := t.text ++ "." ++ k.text}
  return t

-- 词法已检查转义和引号。解码时不替换二次转义中的反斜线。
private def literalString (t : Token) : Parser Expr := do
  let mut s := ""
  let mut escaped := false
  for c in (t.text.drop 1).dropEnd 1 do
    if escaped then
      s := s.push (match c with
        | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | '0' => Char.ofNat 0 | d => d)
      escaped := false
    else if c == '\\' then escaped := true
    else s := s.push c
  unless ((← get).target.range .usize).fits s.utf8ByteSize do
    throw (t.error "STRING_SIZE: 字节长度超出目标 usize")
  return .str t s

def param : Parser (Token × Ty) := do
  let x ← name
  expect ":"
  let a ← ty
  if a == .unit then throw (x.error "零参数请写 ()")
  return (x, a)

private def intent : Parser Intent := do
  if ← accept "ref" then return .readOnly
  if ← accept "mut" then return .writeback
  return .byValue

private def formal : Parser ((Token × Ty) × Intent) := do
  let x ← name
  expect ":"
  let mode ← intent
  let a ← ty
  if a == .unit then throw (x.error "零参数请写 ()")
  if mode != .byValue && a == .named "Module" then
    throw (x.error "MODULE: 编译期模块不接受 ref 或 mut")
  if mode != .byValue && (a == .named "Type" || a == .arrow [.named "Type"] (.named "Type")) then
    throw (x.error "PARAM: 类型参数不接受 ref 或 mut")
  return ((x,a),mode)

private def parameters (n : Token) :
    Parser (Array (List (Token × Ty)) × Array (String × Intent)) := do
  let mut groups := #[]
  let mut intents := #[]
  repeat
    if ← accept "(" then
      let mut ps := #[]
      if !(← accept ")") then
        repeat
          let (p,m) ← formal
          ps := ps.push p
          intents := intents.push (p.1.text,m)
          unless ← accept "," do break
        expect ")"
      if ps.isEmpty && !groups.isEmpty then throw (n.error "空参数组只能单独出现")
      groups := groups.push ps.toList
    else
      let (p,m) ← formal
      groups := groups.push [p]
      intents := intents.push (p.1.text,m)
    unless ← accept "->" do
      throw ((← peek).error "需要 '->'，普通函数返回类型不写名字")
    let nextGroup := (← peek 1).text == ":" ||
      ((← peek).text == "(" && (← peek 2).text == ":")
    if !nextGroup then break
    if groups[0]!.isEmpty then throw (n.error "空参数组只能单独出现")
  return (groups,intents)

-- 在最外层结果或标准载体的第一个参数处识别一次。其余位置继续走普通 ty。
private def resultType (groups : Array (List (Token × Ty))) (modes : Array (String × Intent)) :
    Parser (Ty × Option LoanResult) := do
  let start ← peek
  let wrapped := ["Option","Result"].contains start.text && (← peek 1).text == "(" &&
    ["ref","mut"].contains (← peek 2).text
  if wrapped then
    let _ ← next
    expect "("
  let mode ← intent
  if mode == .byValue then return (← ty,none)
  let first := groups.toList.flatten.find? fun (_,a) =>
    a != .named "Type" && a != .named "Module" && a != .arrow [.named "Type"] (.named "Type")
  if first.any (fun (x,_) => modes.toList.lookup x.text == some .byValue) then
    throw (start.error "PARAM: 按值形参不能充当借用出口的宿主")
  unless first.any (fun (x,_) => modes.toList.lookup x.text == some mode) do
    throw (start.error "PROJECTION_SOURCE: 投影需要同权限的首个显式运行期形参")
  let payload ← ty
  if !wrapped then return (payload,some ⟨mode,.direct⟩)
  if start.text == "Option" then
    expect ")"
    return (.applied start.text [payload],some ⟨mode,.optional⟩)
  expect ","
  let err ← ty
  expect ")"
  return (.applied start.text [payload,err],some ⟨mode,.fallible⟩)

private def withLocals {α : Type} (extra : List (String × Intent)) (body : Parser α) : Parser α := do
  let saved := (← get).locals
  modify fun s => {s with locals := extra ++ saved}
  let result ← body
  modify fun s => {s with locals := saved}
  return result

mutual
  partial def expr (minPrec : Nat := 1) : Parser Expr := do
    -- not 收入比较表达式，在 and、or 前停止。用 Bool 相等检查拒绝整数真值。
    let mut e ← if minPrec <= prec "==" && (← peek).text == "not" then do
        let op ← next
        pure (Expr.binary {op with text := "=="} (.bool op false) (← expr (prec "==")))
      else postfixExpr
    repeat
      let op ← peek
      let k := prec op.text
      if k < minPrec then break
      let _ ← next
      e := .binary op e (← expr (k+1))
    return e

  -- 额外的实参组保留自己的调用边界，不能把 pair(1)(2) 合并为 pair(1, 2)。
  partial def postfixExpr : Parser Expr := do
    let mut e ← primary
    repeat
      let t ← peek
      if t.text == "(" then
        let args ← argumentsOf expr
        e := match e with
          | .var k => .call k args
          | _ => .call {t with text := "#apply"} (#[e] ++ args)
      else if t.text == "." && (← peek 2).text != "!" then
        expect "."
        let k ← name
        if (← peek).text == "(" then
          let args ← argumentsOf expr
          e := .call {k with postfixCall := true} (#[e] ++ args)
        else
          e := .call {k with text := "#field_" ++ k.text} #[e]
      else break
    return e

  partial def primary : Parser Expr := do
    let t ← peek
    if ← accept "(" then
      if ← accept ")" then return .unit
      let e ← expr
      expect ")"
      return e
    if ← accept "fn" then
      let n := {t with text := s!"#lambda{hash t.file}_{(← get).pos}"}
      let (groups,intents) ← parameters n
      let (result,projection) ← resultType groups intents
      let body ← withLocals intents.toList block
      let f : Func := {
        name := n, exported := false, groups := groups.toList,
        intents := intents.toList, result, projection, body}
      let (lifted,value) ← ofExcept (liftLambda f (← get).locals)
      modify fun s => {s with lambdas := s.lambdas.push lifted}
      return value
    -- 旧的类型条件已使用 and(a, b) 和 or(a, b)。两种写法共享短路语义。
    if t.shortCircuit && (← peek 1).text == "(" then
      let _ ← next
      let #[a,b] ← argumentsOf expr | throw (t.error s!"ARITY: {t.text} 需要两个条件")
      return .binary t a b
    if ← accept "-" then
      if let some n := nat? (← peek).text then
        let _ ← next
        return .num t (-Int.ofNat n)
      if (← peek).text.toList.head?.any Char.isDigit then
        let n ← next
        let some bits := Decimal.parseBits ("-" ++ n.text) | throw (t.error "FLOAT: 非法或超出范围的 f64 字面量")
        return .real t bits
      return .binary t (.num {t with text := "#unaryZero"} 0) (← postfixExpr)
    if t.text == Stdlib.cellName then
      let _ ← next
      expect "("
      let payload ← expr
      expect ")"
      return .call {t with text := "#ownedType"} #[payload]
    if t.text.startsWith "\"" then return ← literalString (← next)
    if (Ty.builtin? t.text).isSome then return .var (← next)
    let heapCall := t.text == "heap" && (← peek 1).text == "." && (← peek 2).text == "try_new"
    if t.text == "heap" && !heapCall then
      expect "heap"
      expect "."
      if ["copy","clone"].contains (← peek).text then
        throw ((← peek).error "COPY: heap.copy 和 heap.clone 已移除，请使用 clone(x) 或 heap.new(x.read())")
      expect "new"
      expect "("
      let e ← expr
      expect ")"
      return .alloc t e
    if ← accept "clone" then
      expect "("
      let x ← name
      expect ")"
      return .clone x
    if t.text.startsWith "b'" then
      let some b := byte? t.text | throw (t.error "BYTE: 无效的字节字面量")
      return .byte (← next) b
    if ← accept "true" then return .bool t true
    if ← accept "false" then return .bool t false
    if let some n := nat? t.text then
      let _ ← next
      return .num t n
    if t.text.toList.head?.any Char.isDigit then
      let _ ← next
      let some bits := Decimal.parseBits t.text | throw (t.error "FLOAT: 非法或超出范围的 f64 字面量")
      return .real t bits
    let root ← if heapCall then next else name
    let x ← path root
    if (← peek).text == "." && (← peek 1).text == "read" then
      expect "."
      expect "read"
      expect "("
      expect ")"
      return .read x
    if (← peek).text == "(" then return .call x (← argumentsOf expr)
    if x.text != root.text then
      return .field root {root with text := x.text.drop (root.text.length + 1) |>.toString}
    return .var x

  -- 这里只接收能在当前作用域继续绑定的两臂 match。外层括号也可能来自 quote。
  partial def bindingValue : Parser (Expr × Option MatchBinding × Option (Array Stmt)) := do
    let mut depth := 0
    while (← peek depth).text == "(" do depth := depth + 1
    if (← peek depth).text != "match" then return (← expr, none, none)
    for _ in [:depth] do expect "("
    let site ← next
    let rhs ← expr
    expect "{"
    let family ← if (← peek 1).text == "." then do
        let t ← name
        expect "."
        pure (some t)
      else pure none
    let keep ← name
    expect "("
    let v ← name
    expect ")"
    expect "=>"
    if v.text == "_" then throw (v.error "PATTERN: 需要交付的载荷名")
    expect v.text
    expect ","
    if let some t := family then
      expect t.text
      expect "."
    let stop ← name
    let arg ← if ← accept "(" then do
        let x ← name
        if x.text == "_" then throw (x.error "PATTERN: 需要返回的载荷名")
        expect ")"
        pure (some x)
      else pure none
    expect "=>"
    if family.isNone && keep.text == "_" && stop.text == "_" && arg.isNone then
      let b ← block
      let _ ← accept ","
      expect "}"
      for _ in [:depth] do expect ")"
      let auto := match b with
        | #[.ret _ (.var x)] => x.text == "_"
        | _ => false
      let target := if auto then stop else {site with text := "#exit"}
      return (rhs,some {site, family, keep, stop, target, nullary := false},
        if auto then none else some b)
    expect "{"
    expect "return"
    if let some t := family then
      expect t.text
      expect "."
    let target ← name
    if let some x := arg then
      expect "("
      expect x.text
      expect ")"
    expect ";"
    expect "}"
    let _ ← accept ","
    expect "}"
    for _ in [:depth] do expect ")"
    return (rhs, some {site,family,keep,stop,target,nullary := arg.isNone}, none)

  private partial def binding : Parser (Stmt × Option (Array Stmt)) := do
    let x ← name
    if (← peek).text == "(" then
      let names ← argumentsOf name false
      expect "="
      return (.unpack x names (← name),none)
    let typed ← accept ":"
    let mode ← if typed then intent else pure .byValue
    let ann ← if typed then some <$> ty else pure none
    expect "="
    let (rhs,pat,failure) ← bindingValue
    let loan := if mode == .byValue then none else some (mode.loanOp x)
    if let some pat := pat then return (.bindMatch {pat with loan} x ann rhs,failure)
    if ← accept "else" then
      let k := {x with text := "_"}
      let pat : MatchBinding := {
        site := x, family := none, keep := k, stop := k,
        target := {x with text := "#exit"}, nullary := false, loan}
      return (.bindMatch pat x ann rhs,some (← block))
    if let some key := loan then
      if ← accept "[" then
        let index ← expr
        expect "]"
        return (.bind x ann (.call key #[rhs,index]),none)
      return (.bind x ann (.call key #[rhs]),none)
    return (.bind x ann rhs,none)

  -- 名字或字段路径也可能是普通表达式的开始。只有确认写操作才消耗前缀。
  private partial def assignment? (p : Token) : Parser (Option Stmt) := do
    unless isName p.text do return none
    let saved ← get
    let x ← path (← name)
    if ← accept "=" then
      let (rhs,pat,_) ← bindingValue
      if let some pat := pat then
        throw (pat.site.error "RESULT: 赋值不支持提前返回，请用 mut 参数、let 绑定或显式 match")
      return some (.assign x rhs)
    if (← peek).text == "." && (← peek 1).text == "write" then
      expect "."
      expect "write"
      expect "("
      let val ← expr
      expect ")"
      return some (.write x val)
    set saved
    return none

  -- 原始存储申请只接受固定顺序的两臂，不能放宽为任意枚举匹配。
  private partial def storageMatch (p : Token) (nested : Parser (Array Stmt)) : Parser Stmt := do
    expect "heap"
    expect "."
    let slice ← accept "try_slice"
    unless slice do expect "try_allocate"
    let args ← argumentsOf expr
    unless args.size == (if slice then 3 else 2) do throw (p.error "ARITY: 存储申请实参数量不符")
    let init := Expr.call {p with text := if slice then "#slice" else "#storage"} args
    expect "{"
    expect "Ok"
    expect "("
    let x ← name
    expect ")"
    expect "=>"
    let yes ← withLocals [(x.text,.byValue)] nested
    let _ ← accept ","
    expect "Err"
    expect "("
    expect "_"
    expect ")"
    expect "=>"
    let no ← nested
    let _ ← accept ","
    expect "}"
    return .attempt p init x yes no

  private partial def matchArms (nested : Parser (Array Stmt)) : Parser MatchArms := do
    expect "{"
    let mut arms := #[]
    while !(← accept "}") do
      let tag ← name
      let arg ← if ← accept "(" then do
          let x ← name
          expect ")"
          pure (some x)
        else pure none
      expect "=>"
      let locals := arg.toList.map (fun x => (x.text, Intent.byValue))
      let body ← withLocals locals do
        if (← peek).text == "{" then return ← nested
        let start ← peek
        let e ← expr
        expect ";"
        pure #[Stmt.discard start e]
      arms := arms.push (tag,arg,body)
      let _ ← accept ","
    return arms

  private partial def matchStmt (p : Token) (nested : Parser (Array Stmt)) : Parser Stmt := do
    let receiver ← peek
    if receiver.text == "heap" && ["try_allocate","try_slice"].contains (← peek 2).text then
      return ← storageMatch p nested
    let call ← expr
    let arms ← matchArms nested
    if let .var src := call then return .cases p src arms
    return .scope p (Stmt.matchOnce p call arms)

  partial def block : Parser (Array Stmt) := do
    expect "{"
    let outer := (← get).locals
    let mut code := #[]
    while !(← accept "}") do
      let p ← peek
      if ← accept "let" then
        let (b,failure) ← binding
        if let some no := failure then
          code := code.push (.scope {p with text := "#otherwise"} no)
        if let .bind x ann (.call op args) := b then
          if op.loan?.isSome then
            if let #[src,idx] := args then
              unless ← accept "else" do throw (x.error "BOUNDS: 按下标借用必须提供 else 退出分支")
              let no ← block
              let i := {x with text := s!"#index{(← get).pos}"}
              let guard := {x with text := "#inBounds"}
              let inputs := #[src,Expr.var i]
              code := code.push (.bind i (some (.integer .usize)) idx)
              code := code.push (.branch guard (.call guard inputs) #[] no)
              code := code.push (.bind x ann (.call op inputs))
            else code := code.push b
            -- 两种局部借用均不能进入闭包环境。实际读写权限跟随 op。
            modify fun s => {s with locals := (x.text,.readOnly) :: s.locals}
            expect ";"
            continue
        code := code.push b
        let names := match b with
          | .bind x .. | .bindMatch _ x .. => [x]
          | .unpack _ xs _ => xs.toList
          | _ => []
        let borrowed := match b with
          | .bindMatch pat .. => pat.loan.isSome
          | _ => false
        modify fun s => {s with locals := names.map (fun x => (x.text,if borrowed then .readOnly else .byValue)) ++ s.locals}
        expect ";"
      else if ← accept "match" then
        code := code.push (← matchStmt p block)
      else if ← accept "if" then
        let cond ← expr
        let yes ← block
        let no ← if ← accept "else" then block else pure #[]
        code := code.push (.branch p cond yes no)
      else if p.text == "break" || p.text == "continue" then
        let _ ← next
        expect ";"
        code := code.push (.jump p)
      else if ← accept "while" then
        code := code.push (.loop p (← expr) (← block))
      else if p.text == "{" then
        code := code.push (.scope p (← block))
      else if let some stmt ← assignment? p then
        code := code.push stmt
        expect ";"
      else
        let explicit ← accept "return"
        let (e,pat,failure) ← if explicit then do pure (← expr, none, none) else bindingValue
        if explicit then
          code := code.push (.ret p e)
          expect ";"
        else if let some pat := pat then
          if let some no := failure then
            code := code.push (.scope {p with text := "#otherwise"} no)
          let tmp := {p with text := s!"#unit{(← get).pos}"}
          code := code.push (.bindMatch pat tmp (some .unit) e)
          expect ";"
        else if ← accept ";" then
          code := code.push (.discard p e)
        else
          code := code.push (.ret p e)
          expect "}"
          break
    modify fun s => {s with locals := outer}
    return code
end

-- 只有语法展开器能发出带 # 的边界。组内只接受约束，不能插入声明或改写函数体。
-- 以显式栈核对嵌套模板的实际产物数，调用点保留作逻辑诊断。
private def attachments : Parser (List (Token × Token) × List Clause) := do
  let mut cs := #[]
  let mut clauses := #[]
  let mut stack : List (Token × Bool × Nat) := []
  repeat
    let k ← peek
    if k.text == "#Constraint" || k.text == "#Constraints" then
      let _ ← next
      let site ← name
      let origin := (stack.head?.map (·.1)).getD site
      stack := (origin,k.text == "#Constraint",cs.size + clauses.size) :: stack
      continue
    let (site,single,start) :: rest := stack | break
    if ← accept "#endConstraint" then
      let count := cs.size + clauses.size - start
      if count == 0 || (single && count != 1) then
        throw (site.error "MACRO: Constraint 需要一项，Constraints 至少需要一项")
      stack := rest
      continue
    if ← accept "implements" then
      expect "("
      let param ← name
      expect ","
      let iface ← name
      cs := cs.push (iface,param)
      expect ")"
    else if k.text == "precondition" || k.text == "postcondition" then
      let _ ← next
      expect "("
      clauses := clauses.push ⟨site,k.text == "postcondition",← expr⟩
      expect ")"
    else
      throw (site.error "MACRO: 约束模板只能生成接口约束、入口或出口条件")
    if (← peek).text != "#endConstraint" then expect ";"
  return (cs.toList,clauses.toList)

private def functionAttachments (intents : Array (String × Intent)) :
    Parser (List (Token × Token) × List Clause × Option Token) := do
  let (cs,clauses) ← attachments
  unless ← accept "#parent" do return (cs,clauses,none)
  expect "("
  let source ← name
  expect ")"
  let #[(_, .writeback)] := intents.filter (·.1 == source.text)
    | throw (source.error "PARENT: 需要唯一同名的 mut 形参")
  let (more,rest) ← attachments
  if (← peek).text == "#parent" then throw ((← peek).error "PARENT: 只能指定一个父对象")
  return (cs ++ more,clauses ++ rest,some source)

-- 保留参数、返回类型和函数体的起点，L2 可以原样传回未改动的语法。
structure FunctionParts where
  decl : Func
  paramsAt : Nat
  resultAt : Nat
  bodyAt : Nat

def functionParts (exported : Bool) (library : Option String := none) : Parser FunctionParts := do
  let total ← accept "total"
  expect "fn"
  let root ← name
  -- 用户限定声明的类型归属在整份文件解析后检查。
  let n ← if (← peek).text == "." && (library.isNone || exported) then do
      expect "."
      let member ← name
      pure {root with text := root.text ++ "." ++ member.text}
    else pure root
  expect "="
  let paramsAt := (← get).pos
  let (groups,intents) ← parameters n
  let resultAt := (← get).pos
  let (result,projection) ← resultType groups intents
  if (← peek).text == "->" then throw ((← peek).error "返回函数类型请加括号")
  let (constraints,clauses,parentSource) ← functionAttachments intents
  let bodyAt := (← get).pos
  let decl : Func := {
    name := n, exported, intents := intents.toList, groups := groups.toList, result, body := ← withLocals intents.toList block,
    constraints, clauses, total, parentSource, projection }
  return {decl,paramsAt,resultAt,bodyAt}

def func (exported : Bool) (library : Option String := none) : Parser Func := do
  return (← functionParts exported library).decl

private def typeParams : Parser (List Token) := do
  if (← peek).text != "(" then return []
  let ps ← argumentsOf name false
  for p in ps, i in [:ps.size] do
    if (ps.extract 0 i).any (·.text == p.text) then throw (p.error "DUPLICATE: 类型参数重名")
  return ps.toList

def recordDef : Parser RecordDef := do
  let n ← name
  let ps ← typeParams
  if ← accept ":" then throw (n.error s!"COPY: 请改用 impl Copy for {n.text}")
  expect "{"
  let mut fields := #[]
  while !(← accept "}") do
    let field ← param
    fields := fields.push field
    if !(← accept ",") then
      expect "}"
      break
  return ⟨n,false,fields,ps⟩

private def externalFn : Parser Func := do
  let n ← name
  expect ":"
  let mut params := #[]
  let mut modes := #[]
  let mut labels : List (String × Nat) := []
  let grouped ← accept "("
  let empty ← if grouped then accept ")" else pure false
  if !empty then
    repeat
      if (← peek 1).text == ":" then
        let x ← name
        expect ":"
        if (labels.lookup x.text).isSome then throw (x.error "DUPLICATE: 外部参数重名")
        labels := (x.text,params.size+1) :: labels
      let m ← if ← accept "shared" then pure Passing.shared
        else if ← accept "writeback" then pure .owned
        else if ← accept "move" then pure .taken
        else pure .value
      let a ← ty
      params := params.push ({n with text := s!"#arg{params.size}"},a)
      modes := modes.push m
      if !grouped then break
      if !(← accept ",") then break
    if grouped then expect ")"
  expect "->"
  let result ← ty
  let dep ← if ← accept "depends" then do
      let x ← name
      let some i := labels.lookup x.text | throw (x.error "DEPENDS: 需要具名的共享形参")
      pure (some i)
    else pure none
  let sync ← accept "sync"
  let mut caps := #[]
  if ← accept "with" then
    repeat
      let c ← name
      if caps.contains c.text then throw (c.error "DUPLICATE: 能力重名")
      caps := caps.push c.text
      if !(← accept ",") then break
  let mut model := ""
  let mut value := 0
  if ← accept "mock" then
    model := (← name).text
    if model == "const" || model == "open" then
      let neg ← accept "-"
      let k ← next
      let some v := nat? k.text | throw (k.error "FFI: 模拟值需要整数")
      value := if neg then -(v : Int) else (v : Int)
  expect ";"
  let spec : External := ⟨n.text,caps.toList.mergeSort,model,value,modes.toList,dep,sync⟩
  return {name := n, exported := false, groups := [params.toList], result, body := #[], ffi := some spec}

private def alignment : Parser Nat := do
  expect "("
  let t ← next
  let some k := nat? t.text | throw (t.error "LAYOUT: 需要对齐值")
  if ![1,2,4,8,16].contains k then throw (t.error "LAYOUT: 支持 1、2、4、8、16")
  expect ")"
  return k

private def externalDecl (m : Module) : Parser Module := do
  let external ← accept "extern"
  if external then
    expect "\"C\""
    if ← accept "fn" then
      return {m with funcs := m.funcs.push (← externalFn)}
  else
    expect "repr"
    expect "("
    expect "C"
    expect ")"
  let cap ← accept "capability"
  let pack ← if ← accept "packed" then do
      if (← peek).text == "(" then alignment else pure 1
    else pure 0
  let align ← if ← accept "align" then alignment else pure 0
  expect "struct"
  if (← peek 1).text == "{" && (← peek 2).text == "release" then
    let t ← name
    if !external || pack != 0 || align != 0 then throw (t.error "FFI: 不透明句柄不指定布局")
    expect "{"
    expect "release"
    let release ← name
    expect ";"
    expect "}"
    return {m with handles := m.handles.push ⟨t,release,cap⟩}
  if cap then throw ((← peek).error "FFI: capability 句柄需要 release")
  let r ← recordDef
  let layout : CLayoutDecl := ⟨r.name.text, r.name, pack, align⟩
  return {m with records := m.records.push r, layouts := m.layouts.push layout}

-- 固有方法只能落在本文件声明的类型上。内部名字和关联函数分开，
-- 因而同一类型的 T.new(...) 和 t.new(...) 可以同时存在。
private def inherent (m : Module) (library : Option String) : Parser Module := do
  let site ← peek
  let receiver ← ty
  let owner ← match receiver with
    | .named n | .applied n _ => pure n
    | _ => throw (site.error "METHOD: 固有方法需要本模块的结构体或枚举")
  let (cs,clauses) ← attachments
  unless clauses.isEmpty do throw (site.error "METHOD: impl 头只接受接口约束")
  expect "{"
  let mut funcs := m.funcs
  while !(← accept "}") do
    let publicMethod ← accept "pub"
    let f ← func publicMethod
    if f.name.text.contains "." then throw (f.name.error "METHOD: impl 内使用短方法名")
    unless f.receiver? == some receiver do
      throw (f.name.error s!"METHOD: 第一个运行期形参须为 {receiver}，可用 ref 或 mut 修饰")
    let key := match library with
      | some lib => Stdlib.stem lib ++ "." ++ f.name.text
      | none => s!"#method[{owner}].{f.name.text}"
    funcs := funcs.push {f with name.text := key, method := some f.name.text,
                                constraints := cs ++ f.constraints}
  return {m with funcs}

private def validateOwners (m : Module) (library : Option String) : Except String Unit := do
  -- 允许类型声明出现在实现之后，合并导入之前完成归属校验。
  for f in m.funcs do
    let isMember := f.method.isSome
    let [headName,member] := f.name.text.splitOn "." | continue
    -- try_new 保留给类型构造和分配器接收者，不能借标准库模块前缀声明。
    if !isMember && member != "try_new" && library.map Stdlib.stem == some headName then continue
    let (owner,args) ← if isMember then do
        match f.receiver? with
        | some (.named n) => pure (n,[])
        | some (.applied n args) => pure (n,args)
        | _ => throw (f.name.error "METHOD: 缺少接收者")
      else pure (headName,[])
    let ps := ((m.records.find? (·.name.text == owner)).map RecordDef.parameters).orElse fun _ =>
      (m.enums.find? (·.name.text == owner)).map EnumDef.parameters
    let some ps := ps | do
      let types := m.records.map (·.name.text) ++ m.enums.map (·.name.text)
      if let some correct := types.find? (·.toLower == owner.toLower) then
        throw (f.name.error s!"METHOD: 类型名区分大小写，请使用 {correct}")
      throw (f.name.error s!"METHOD: {owner} 必须在本模块定义，跨模块扩展请实现接口")
    if isMember && ps.map (fun t => Ty.named t.text) != args then
      throw (f.name.error s!"METHOD: impl 应使用 {owner} 声明中的类型形参")
    if !isMember && m.enums.any (fun d => d.name.text == owner && d.variants.any (·.1.text == member)) then
      throw (f.name.error "DUPLICATE: 关联函数与枚举变体重名")

private def modulePass (handles : Array Handle) (ts : Array Token) (target : IntTarget)
    (library : Option String) (capture := false) : Except String (Module × Array Nat) := do
  let p : Parser (Module × Array Nat) := do
    let mut ends := #[]
    let mut m : Module := {target}
    while (← peek).text != "<eof>" do
      if (← peek).text == "import" then
        throw ((← peek).error "IMPORT: 导入须置于文件开头")
      let publicDecl ← accept "pub"
      let sealedRecord ← accept "opaque"
      if sealedRecord && (← peek).text != "struct" then
        throw ((← peek).error "PRIVATE: opaque 只修饰 struct")
      if publicDecl then
        let kind ← peek
        if ["struct","enum","interface"].contains kind.text then
          m := {m with publicTypes := (← peek 1).text :: m.publicTypes}
        else if !["fn","total"].contains kind.text then
          throw (kind.error "IMPORT: pub 只修饰 fn、struct、enum 或 interface")
      if ["extern","repr"].contains (← peek).text then
        m ← externalDecl m
      else if ← accept "interface" then
        let n ← name
        expect "{"
        let mut methods := #[]
        let mut intents := []
        while !(← accept "}") do
          expect "fn"
          let k ← name
          expect ":"
          let mut sig := #[]
          let mut modes := #[]
          repeat
            let mode ← intent
            sig := sig.push (← ty)
            unless ← accept "->" do
              if mode != .byValue then throw (k.error "PARAM: 返回类型不能带 ref 或 mut")
              break
            modes := modes.push mode
          intents := (k.text,modes.toList) :: intents
          expect ";"
          let result := sig.pop.foldr (fun arg r => Ty.arrow [arg] r) sig.back!
          if sig.size < 2 then throw (k.error "INTERFACE: 方法需要参数和返回类型")
          methods := methods.push (k,result)
        m := {m with interfaces := m.interfaces.push ⟨n,methods,intents⟩}
      else if ← accept "impl" then
        if (← peek 1).text != "for" then
          m ← inherent m library
        else
          let n ← name
          expect "for"
          let receiver ← ty
          let (cs,clauses) ← attachments
          if let cl :: _ := clauses then
            throw (cl.keyword.error "MACRO: impl 头只接受接口约束")
          expect "{"
          let mut methods := #[]
          while !(← accept "}") do methods := methods.push (← func false)
          m := {m with implementations := m.implementations.push ⟨n,receiver,methods,cs⟩}
      else if ← accept "enum" then
        let n ← name
        let ps ← typeParams
        let mut nullary := []
        expect "{"
        let mut vs := #[]
        while !(← accept "}") do
          let tag ← name
          let empty := [",","}"].contains (← peek).text
          if empty then nullary := tag.text :: nullary
          let a ← if empty then pure Ty.unit else do
            expect "("
            let payload ← ty
            expect ")"
            pure payload
          vs := vs.push (tag,a)
          if !(← accept ",") then
            expect "}"
            break
        if vs.isEmpty then throw (n.error "TYPE: 枚举需要变体")
        m := {m with enums := m.enums.push ⟨n,vs,ps,nullary⟩}
      else if ← accept "struct" then
        let d ← recordDef
        if sealedRecord then
          m := {m with privateFields := (d.name.text, Module.localKey "") :: m.privateFields}
        m := {m with records := m.records.push d}
      else
        let f ← func publicDecl library
        m := {m with funcs := m.funcs.push f}
      if capture then ends := ends.push (← get).pos
    return ({m with funcs := m.funcs ++ (← get).lambdas},ends)
  return (← p.run {ts,handles,target}).1

-- 只在 L2 请求声明视图时记录源码顺序。沿用模块解析器的全部声明边界。
def declarationEnds (ts : Array Token) (target : IntTarget) (handles : Array Handle) :
    Except String (Array Nat) := do
  return (← modulePass handles ts target none true).2

def tokens (ts : Array Token) (target : IntTarget := {}) (library : Option String := none)
    (imported : Array Handle := #[]) (knownTypes : List String := []) : Except String Module := do
  let (m,_) ← modulePass imported ts target library
  let m ← if m.handles.isEmpty then pure m else Prod.fst <$> modulePass (imported ++ m.handles) ts target library
  validateOwners m library
  -- 在合并模块前绑定，避免用户声明的 struct T 捕获标准库里的 T。
  let known := knownTypes ++ m.records.toList.map (·.name.text) ++ m.enums.toList.map (·.name.text)
  let funcs := m.funcs.map fun f => Id.run do
    if f.ffi.isSome || f.captures > 0 then return f
    let mut inferred : List Token := []
    for (x,a) in f.params do
      for n in a.inputNames do
        if known.contains n || inferred.any (·.text == n) then continue
        if f.declaresType n then continue
        if (n.length == 1 && n.toList.all Char.isUpper) || f.constraints.any (·.2.text == n) then
          inferred := {x with text := n} :: inferred
    return {f with inferred := inferred.reverse}
  return {m with funcs}

def program (src : String) (target : IntTarget := {}) : Except String Module := do
  tokens (← lex src) target

end Parse
end Accord
