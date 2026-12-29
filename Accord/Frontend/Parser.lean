import Accord.Frontend.Integer
import Accord.Frontend.Decimal

/-! 新 L1 顺序子集。保留位置，以便在执行前报告名字、类型与所有权错误。 -/
namespace Accord

/-- 纯字符串入口仍不访问文件系统。文件入口额外保留前缀和正文各自的位置。 -/
structure SourceUnit where
  body : String
  file : String := ""
  header : Option (String × String) := none
  deriving BEq

structure SourceText extends SourceUnit where
  /-- 依赖在使用者之前，每个本地模块只出现一次。 -/
  modules : Array (String × SourceUnit) := #[]
  deriving BEq

instance : Coe String SourceText where
  coe body := {body}

structure Token where
  text : String
  line : Nat
  col : Nat
  file : String := ""
  deriving Inhabited, Repr

def Token.location (t : Token) : String :=
  let pos := s!"{t.line}:{t.col}"
  if t.file.isEmpty then pos else t.file ++ ":" ++ pos

def Token.error (atToken : Token) (msg : String) : String :=
  s!"{atToken.location}: {msg}"

-- match 的目标类型已确定。允许模式沿用变体的源码名，内部仍保存唯一的声明名。
def Token.matchesVariant (decl tag : Token) : Bool :=
  decl.text == tag.text || decl.text.startsWith (tag.text ++ "#mod#")

namespace Parse

def first (c : Char) := c.isAlpha || c == '_'
def ident (c : Char) := first c || c.isDigit

-- 保留 token 的原始拼写和列号。负号和目标位宽仍由表达式与类型检查处理。
def nat? (s : String) : Option Nat := do
  unless s.startsWith "0x" || s.startsWith "0X" do return ← s.toNat?
  let digits := s.drop 2
  guard (!digits.isEmpty)
  let mut n := 0
  for c in digits do
    guard c.isHexDigit
    let d := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
    n := n * 16 + d
  return n

private def lexFile (src file : String) : Except String (Array Token) := do
  let mut out : Array Token := #[]
  let mut line := 0
  for s in src.splitOn "\n" do
    line := line + 1
    let chars := s.toList.toArray
    let mut i := 0
    while i < chars.size do
      let c := chars[i]!
      let start := i
      i := i + 1
      if c.isWhitespace then continue
      let pair := String.ofList [c,chars[i]?.getD ' ']
      if pair == "//" then break
      if c == '"' then
        -- 先保留带引号的完整词元，避免注释、分隔符和宏处理观察到字面量内部。
        let mut closed := false
        while i < chars.size do
          let d := chars[i]!
          i := i + 1
          if d == '"' then
            closed := true
            break
          if d == '\\' then
            unless chars[i]?.any (fun e => ['n','t','r','0','"','\\'].contains e) do
              throw ((Token.mk "" line i file).error "STRING_ESCAPE: 未知或未完成的转义")
            i := i + 1
        unless closed do throw ((Token.mk "" line (start+1) file).error "STRING: 字符串缺少结束引号")
      else if pair == "0x" || pair == "0X" then
        i := i + 1
        while i < chars.size && chars[i]!.isHexDigit do i := i + 1
        if i == start + 2 || chars[i]?.any ident then
          throw ((Token.mk "" line (start+1) file).error "HEX: 十六进制字面量需要 0-9、a-f 或 A-F")
      else if first c then
        while i < chars.size && ident chars[i]! do i := i + 1
      else if c.isDigit then
        while i < chars.size && chars[i]!.isDigit do i := i + 1
        if chars[i]? == some '.' && chars[i+1]?.any Char.isDigit then
          i := i+1
          while i < chars.size && chars[i]!.isDigit do i := i+1
        if chars[i]?.any (fun d => d == 'e' || d == 'E') then
          i := i+1
          if chars[i]?.any (fun d => d == '+' || d == '-') then i := i+1
          unless chars[i]?.any Char.isDigit do
            throw ((Token.mk "" line (start+1) file).error "FLOAT: 指数需要十进制数字")
          while i < chars.size && chars[i]!.isDigit do i := i+1
      else if ["&&","|?","->","=>","==","!=","<=",">=","<<",">>"].contains pair then
        i := i + 1
      else if pair == "||" || !"(){}:;,.+-*/%=<>!#\"&|^".toList.contains c then
        throw ((Token.mk "" line (start+1) file).error s!"无法识别字符 {c}")
      -- parent! x 是签名标注，合成一个词元穿过 L2。parent!(...) 仍是普通模板调用。
      if c != '(' && out.size ≥ 2 && out.back!.text == "!" && out[out.size-2]!.text == "parent" then
        let site := out[out.size-2]!
        out := out.pop.pop.push {site with text := "#parent"}
      out := out.push ⟨String.ofList (chars.extract start i).toList,line,start+1,file⟩
  return out.push ⟨"<eof>",line+1,1,file⟩

def lex (src : String) := lexFile src ""

def lexSource (src : SourceUnit) : Except String (Array Token) := do
  let some (file,header) := src.header | return ← lexFile src.body src.file
  let before ← lexFile header file
  return before.pop ++ (← lexFile src.body src.file)

end Parse

-- 类型名字来自标准库。只接受预置的一元存储别名，用户源码不能据此声明平台原语。
def Stdlib.cellName : String := Id.run do
  let .ok ts := Parse.lex (include_str "../../stdlib/core/prelude.ac") | return ""
  let ["let",n,t,"=","Cell",u,";","<eof>"] := ts.toList.map Token.text | return ""
  return if t == u then n else ""

#guard !Stdlib.cellName.isEmpty

-- 模块身份始终包含目录。只有库内限定函数名和既有诊断码使用文件名。
def Stdlib.stem (path : String) : String := (path.splitOn ".").getLast!

inductive Expr where
  | num (t : Token) (n : Int)
  | str (t : Token) (text : String)
  | real (t : Token) (bits : UInt64)
  | bool (t : Token) (b : Bool)
  | var (t : Token)
  | alloc (t : Token) (init : Expr)
  | clone (x : Token)
  | call (t : Token) (args : Array Expr)
  | field (obj key : Token)
  | unit
  | read (t : Token)
  | binary (op : Token) (a b : Expr)
  deriving Inhabited, Repr

def Expr.storageRequest? : Expr → Option (Expr × Expr)
  | .call k #[_,size,alignment] => if k.text == "#slice" then some (size,alignment) else none
  | .call k #[size,alignment] => if k.text == "#storage" then some (size,alignment) else none
  | _ => none

-- 一元负号在语法树中补了一个左操作数。它不决定右侧的类型。
def Expr.unaryZero : Expr → Bool
  | .num t 0 => t.text == "#unaryZero"
  | _ => false

inductive Ty where
  | integer (kind : IntKind)
  | f64 | str
  | fixedArray (kind : IntKind) (length : Nat)
  | overflow (kind : IntKind)
  | bool | cell (payload : Ty) | storage | unit
  | handle (name release : String)
  | named (name : String)
  | applied (ctor : String) (args : List Ty)
  | arrow (params : List Ty) (result : Ty)
  deriving BEq, Inhabited, Repr

def Ty.resource : Ty → Bool
  | .cell .. | .storage | .handle .. => true
  | _ => false

def Ty.i32 := Ty.integer .i32

-- 已知标量直接进入整槽检查。复合目标留给布局检查。
def Ty.owned (arg : Ty) : Ty :=
  if arg matches .integer .. | .f64 | .bool then .cell arg else .applied Stdlib.cellName [arg]

@[match_pattern] def Ty.ownedI32 := Ty.cell (.integer .i32)

def Ty.payload? : Ty → Option Ty
  | .cell t => some t
  | _ => none

def Ty.byteWidth? (target : IntTarget) : Ty → Option Nat
  | .bool | .integer .i8 | .integer .u8 => some 1
  | .integer .i16 | .integer .u16 => some 2
  | .integer .i32 | .integer .u32 => some 4
  | .integer .i64 | .integer .u64 | .f64 => some 8
  | .integer .usize => some (match target.wordSize with
    | .bits16 => 2 | .bits32 => 4 | .bits64 => 8)
  | _ => none

def Ty.intKind? : Ty → Option IntKind
  | .integer k => some k
  | _ => none

def Ty.fixedArray? : Ty → Option (IntKind × Nat)
  | .fixedArray k n => some (k,n)
  | _ => none

partial def Ty.showType : Ty → String
  | .integer k => toString k
  | .str => "Str"
  | .f64 => "f64"
  | .fixedArray k n => s!"Array {k} {n}"
  | .overflow k => s!"Overflow {k}"
  | .bool => "Bool"
  | .cell a => Stdlib.cellName ++ " " ++ a.showType
  | .storage => "Buffer"
  | .handle n _ => n
  | .unit => "()"
  | .named s => s
  | .applied n args =>
    let fmt := fun (a : Ty) =>
      if a matches .applied .. | .cell .. then "(" ++ a.showType ++ ")" else a.showType
    String.intercalate " " (n :: args.map fmt)
  | .arrow ps r =>
    let args := match ps with
      | [a] => a.showType
      | [] => "()"
      | _ => String.intercalate ", " (ps.map Ty.showType)
    "(" ++ args ++ " -> " ++ r.showType ++ ")"

instance : ToString Ty := ⟨Ty.showType⟩

inductive Stmt where
  | unpack (ctor : Token) (names : Array Token) (src : Token)
  | cases (p src : Token) (arms : Array (Token × Option Token × Array Stmt))
  | propagate (p dst : Token) (expr : Expr)
  | bindOk (p x : Token) (ty : Option Ty) (expr : Expr)
  -- 以下交接语句只由复合值展开生成。间接拥有的后继只占一个叶位置。
  | seal (dst : Token) (storage : Option Token) (payload : Ty) (fields : List (Token × Ty))
  | openCell (src : Token) (payload : Ty) (fields : List (Token × Ty))
  | mark (x : Token) (consume : Bool)
  | vacant (x : Token) (ty : Ty)
  | ports (xs : List Token) (resume : Bool)
  | inactive (names : List Token)
  | gather (t : Token) (fields : List (Token × Ty))
  | scatter (t : Token) (args : Array Expr) (fields : List (Token × Ty)) (fill : List Token)
  | discard (p : Token) (expr : Expr)
  | attempt (p : Token) (init : Expr) (x : Token) (yes no : Array Stmt)
  | bind (x : Token) (ty : Option Ty) (val : Expr)
  | assign (x : Token) (expr : Expr)
  | write (x : Token) (expr : Expr)
  | ret (p : Token) (expr : Expr)
  | jump (p : Token)
  | scope (p : Token) (body : Array Stmt)
  | branch (p : Token) (cond : Expr) (yes no : Array Stmt)
  | loop (p : Token) (cond : Expr) (body : Array Stmt)
  deriving Inhabited, Repr

abbrev MatchArms := Array (Token × Option Token × Array Stmt)

-- 匹配调用只求值一次。不能在这里消掉具名 Err，后续语句可能还要读取它。
def Stmt.matchOnce (p : Token) (call : Expr) (arms : MatchArms) : Array Stmt :=
  let src := {p with text := s!"#match{p.line}_{p.col}"}
  #[.bind src none call, .cases p src arms]

-- 默认堆和 Vec 元素共用这种形状。选择哪种分配策略仍由各自的调用方决定。
def Stmt.directAttempt? (callee : String) (body : Array Stmt) : Option Stmt := do
  let #[.bind dst none (.call t #[value]),.cases p src arms] := body | none
  guard (dst.text == src.text && t.text == callee)
  let #[(ok,some x,yes),(err,some unused,no)] := arms | none
  guard (ok.text == "Ok" && err.text == "Err" && unused.text == "_")
  return .attempt p value x yes no

inductive Passing where
  | value | update | shared | owned | taken
  deriving BEq, Inhabited, Repr

def Passing.heap : Passing → Bool
  | .shared | .owned | .taken => true
  | _ => false

def Passing.exclusive : Passing → Bool
  | .update | .owned | .taken => true
  | _ => false

structure Handle where
  name : Token
  release : Token
  capability : Bool
  deriving Inhabited, Repr

structure External where
  symbol : String
  caps : List String
  model : String
  value : Int
  modes : List Passing
  depends : Option Nat := none
  sync : Bool := false
  deriving Inhabited, Repr

def External.callback (e : External) := ["serial","concurrent"].contains e.model

structure Clause where
  keyword : Token
  post : Bool
  expr : Expr
  deriving Inhabited, Repr

structure ReleasePlan where
  method : Token
  fields : List Token
  tags : List (Token × Nat)
  deriving Inhabited, Repr

-- 修饰词属于形参，不构造可存储的类型。内部生成的捕获形参没有源码声明。
inductive Intent where
  | byValue | readOnly | writeback
  deriving Inhabited, Repr, BEq

structure Func where
  name : Token
  exported : Bool
  -- 仅由标准库导入器设置，随特化保留。函数拼写不产生模块权限。
  library : Option String := none
  -- 本地模块的权限跟随定义处，在特化、闭包和接口方法展开时保留。
  modulePath : String := ""
  libraryPrivate : Bool := false
  -- 模块合并后，点调用仍取决于声明所在文件的导入。
  dotMethods : Bool := false
  groups : List (List (Token × Ty))
  result : Ty
  body : Array Stmt
  -- 聚合值展开后，保留清理方法和按形参顺序排列的内部字段名。
  releases : List ReleasePlan := []
  intents : List (String × Intent) := []
  -- 需要在闭包销毁时交回的内部叶子。目标在绑定处按词法身份解析。
  restores : List String := []
  outputs : Option (List Ty) := none
  widths : List Nat := []
  constraints : List (Token × Token) := []
  inferred : List Token := []
  instantiatedAt : Option Token := none
  ffi : Option External := none
  clauses : List Clause := []
  total : Bool := false
  parentSource : Option Token := none
  deriving Inhabited, Repr

def Func.isRelease (f : Func) := f.name.text.startsWith "#impl[Release,"

def Func.params (f : Func) := f.groups.flatten.toArray

-- 只在 Release 的实现中解释这种函数体。保留限定模块解析后的归还函数身份。
def Func.parentHandler? (f : Func) : Option Token := do
  let #[(x,_)] := f.params | none
  let e ← match f.body with
    | #[.discard _ e] | #[.discard _ e,.ret _ .unit] | #[.ret _ e] => some e
    | _ => none
  let .call t #[.var arg] := e | none
  let ["parent",handler] := t.text.splitOn "." | none
  guard (x.text == arg.text)
  return {t with text := handler}

def Func.declaresType (f : Func) (name : String) :=
  f.groups.any fun group => group.any fun (x,t) =>
    x.text == name && (t == .named "Type" || t == .arrow [.named "Type"] (.named "Type"))

def Func.needsTypes (f : Func) := !f.inferred.isEmpty || !f.constraints.isEmpty

-- 仅在值参数的数据类型中查找自由类型名，不从返回值或构造器位置猜测。
partial def Ty.inputNames : Ty → List String
  | .named n => [n]
  | .applied _ args => args.flatMap Ty.inputNames
  | _ => []

def Func.signature (f : Func) :=
  f.groups.foldr (fun ps r => Ty.arrow (ps.map Prod.snd) r) f.result

structure RecordDef where
  name : Token
  copyable : Bool
  fields : Array (Token × Ty)
  parameters : List Token := []
  deriving Inhabited, Repr

structure EnumDef where
  name : Token
  variants : Array (Token × Ty)
  parameters : List Token := []
  nullary : List String := []
  deriving Inhabited, Repr

structure Interface where
  name : Token
  methods : Array (Token × Ty)
  intents : List (String × List Intent) := []
  deriving Inhabited

structure Implementation where
  name : Token
  receiver : Ty
  methods : Array Func
  constraints : List (Token × Token) := []
  deriving Inhabited

structure Module where
  publicTypes : List String := []
  libraries : List String := []
  privateFields : List (String × String) := []
  privateClone : List String := []
  handles : Array Handle := #[]
  layouts : Array (String × Nat × Nat) := #[]
  interfaces : Array Interface := #[]
  implementations : Array Implementation := #[]
  enums : Array EnumDef := #[]
  target : IntTarget := {}
  funcs : Array Func := #[]
  records : Array RecordDef := #[]
  deriving Inhabited

-- 本地模块键带源码标识符不能包含的前缀，避免与同名标准库互相授权。
def Module.localKey (path : String) := "#" ++ path

def Module.opaqueOwner? (m : Module) (n : String) : Option String :=
  (m.privateFields.find? fun (ty,key) =>
    key.startsWith "#" && (n == ty || n.startsWith (ty ++ "["))).map Prod.snd

def Module.hiddenFields (m : Module) (f : Func) :=
  let owner := f.library.getD (localKey f.modulePath)
  m.privateFields.filter fun (_,lib) => owner != lib

def requireFields (hidden : List (String × String)) (x : Token) (n : String) :
    Except String Unit := do
  for (ty,lib) in hidden do
    if n == ty || n.startsWith (ty ++ "[") then
      if lib.startsWith "#" then
        let name := (ty.splitOn "#").headD ty
        throw (x.error s!"PRIVATE: 只能在定义模块内构造、访问字段或克隆不透明类型 {name}")
      throw (x.error s!"{(Stdlib.stem lib).toUpper}_PRIVATE: 请通过 std.{lib} 操作 {ty}")

namespace Parse

structure Cursor where
  ts : Array Token
  target : IntTarget := {}
  pos : Nat := 0
  externalResult : Bool := false
  handles : Array Handle := #[]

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
  s.toList.head?.any first && (IntKind.parse s).isNone && s != "f64" &&
    !["Type","Module","ref","mut","let","return","if","else","while","break","continue","fn","true","false","clone","heap","pub","struct","enum","match","Bool","Str",Stdlib.cellName,"Buffer","Heap","interface","impl","for","extern","with","mock","repr"].contains s

def name : Parser Token := do
  let t ← next
  unless isName t.text do throw (t.error "需要标识符")
  return t

-- 函数类型整体加括号。组内逗号约束一次交接的实参数目。
partial def typeExpr (allowArgs : Bool) : Parser Ty := do
  if ← accept "(" then
    if ← accept ")" then return .unit
    let firstArg ← typeExpr true
    if ← accept ")" then return firstArg
    let mut ps := #[firstArg]
    while ← accept "," do ps := ps.push (← typeExpr true)
    expect "->"
    let r ← typeExpr true
    expect ")"
    return .arrow (if ps == #[.unit] then [] else ps.toList) r
  let t ← next
  if ["ref","mut"].contains t.text then
    throw (t.error "PARAM: ref 和 mut 只能修饰函数形参")
  if t.text == Stdlib.cellName then return Ty.owned (← typeExpr false)
  if let some k := IntKind.parse t.text then return .integer k
  match t.text with
  | "Type" | "Module" => return .named t.text
  | "Array" =>
    let kind ← next
    let some k := IntKind.parse kind.text | throw (kind.error "TYPE: Array 需要整数元素类型")
    let size ← next
    let some n := nat? size.text | throw (size.error "ARRAY_LENGTH: 需要正整数字面量")
    let target := (← get).target
    let some width := (Ty.integer k).byteWidth? target | throw (kind.error "LAYOUT: 未知元素宽度")
    unless n > 0 && (target.range .usize).fits (n * width : Nat) do
      throw (size.error "ARRAY_LENGTH: 数组大小必须为正且不超出 usize")
    return .fixedArray k n
  | "Str" => return .str
  | "Bool" => return .bool
  | "f64" => return .f64
  | "Buffer" => return .storage
  | "Heap" => throw (t.error "TYPE: Heap T 已改名为 Owned T，分配仍用 heap.new")
  | _ =>
    if isName t.text then
      let mut t := t
      while ← accept "." do
        let k ← name
        t := {t with text := t.text ++ "." ++ k.text}
      if let some h := (← get).handles.find? (·.name.text == t.text) then
        return .handle t.text h.release.text
      if !allowArgs then return .named t.text
      let mut args := #[]
      repeat
        let a := (← peek).text
        if (← get).externalResult && ["depends","sync"].contains a then break
        unless (IntKind.parse a).isSome || ["Bool","Str","f64",Stdlib.cellName,"Buffer","Heap","("].contains a || isName a do break
        args := args.push (← typeExpr false)
      return if args.isEmpty then .named t.text else .applied t.text args.toList
    throw (t.error "需要类型")

def ty := typeExpr true

def prec : String → Nat
  | "==" | "!=" => 1
  | "<" | "<=" | ">" | ">=" => 2
  | "|" => 3
  | "^" => 4
  | "&" => 5
  | "<<" | ">>" => 6
  | "+" | "-" => 7
  | "*" | "/" | "%" => 8
  | _ => 0

def argStart (s : String) :=
  s.startsWith "\"" || isName s || s == "(" || s == "true" || s == "false" || s.toList.head?.any Char.isDigit

-- 源码标识符不含点，路径保留起点位置。最后一段 read () 和 write 是访问操作。
def path (x : Token) : Parser Token := do
  let mut t := x
  while (← peek).text == "." do
    if (← peek 1).text == "write" ||
       ((← peek 1).text == "read" && (← peek 2).text == "(") then break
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

mutual
  partial def expr (minPrec : Nat := 1) : Parser Expr := do
    let mut e ← atom true
    repeat
      let op ← peek
      let k := prec op.text
      if k < minPrec then break
      let _ ← next
      e := .binary op e (← expr (k+1))
    return e

  partial def atom (applyArgs : Bool) : Parser Expr := do
    let t ← peek
    if ← accept "(" then
      if ← accept ")" then return .unit
      let e ← expr
      expect ")"
      return e
    if ← accept "-" then
      if let some n := nat? (← peek).text then
        let _ ← next
        return .num t (-Int.ofNat n)
      if (← peek).text.toList.head?.any Char.isDigit then
        let n ← next
        let some bits := Decimal.parseBits ("-" ++ n.text) | throw (t.error "FLOAT: 非法或超出范围的 f64 字面量")
        return .real t bits
      return .binary t (.num {t with text := "#unaryZero"} 0) (← atom false)
    if t.text == Stdlib.cellName then
      let _ ← next
      return .call {t with text := "#ownedType"} #[← atom false]
    if t.text.startsWith "\"" then return ← literalString (← next)
    if t.text == "Str" || t.text == "Bool" || t.text == "f64" || t.text == "Buffer" || (IntKind.parse t.text).isSome then
      return .var (← next)
    let heapCall := t.text == "heap" && (← peek 1).text == "." && (← peek 2).text == "try_new"
    if t.text == "heap" && !heapCall then
      expect "heap"
      expect "."
      if (← peek).text == "copy" then
        throw ((← peek).error "COPY: 堆深拷贝请改用 heap.clone")
      if ← accept "clone" then return .alloc t (.read (← name))
      expect "new"
      return .alloc t (← expr)
    if ← accept "clone" then return .clone (← name)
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
    if ← accept "." then
      expect "read"
      expect "("
      expect ")"
      return .read x
    let plain := if x.text != root.text then
        Expr.field root {root with text := x.text.drop (root.text.length + 1) |>.toString}
      else Expr.var x
    if !applyArgs then return plain
    if (← peek).text == "(" && (← peek 1).text == ")" then
      let _ ← next
      let _ ← next
      return .call x (if x.text == "type_of" then #[.unit] else #[])
    let mut args := #[]
    -- 标量类型名只能在转换、布局或类型形参的位置消去。
    repeat
      let arg := (← peek).text
      if arg == "Str" || arg == "Bool" || arg == "f64" || arg == "Buffer" || (IntKind.parse arg).isSome then args := args.push (.var (← next))
      else if argStart arg then args := args.push (← atom false)
      else break
    return if args.isEmpty then plain else .call x args
end

private def binding : Parser Stmt := do
  let x ← name
  if isName (← peek).text then
    let mut names := #[]
    while isName (← peek).text do names := names.push (← name)
    expect "="
    return .unpack x names (← name)
  let ann ← if ← accept ":" then some <$> ty else pure none
  expect "="
  let rhs ← expr
  let op ← peek
  if ← accept "|?" then return .bindOk op x ann rhs
  return .bind x ann rhs

-- 名字或字段路径也可能是普通表达式的开始。只有确认写操作才消耗前缀。
private def assignment? (p : Token) : Parser (Option Stmt) := do
  unless isName p.text do return none
  let saved ← get
  let x ← path (← name)
  if ← accept "=" then
    let rhs ← expr
    if ← accept "|?" then return some (.propagate p x rhs)
    return some (.assign x rhs)
  if (← peek).text == "." && (← peek 1).text == "write" then
    expect "."
    expect "write"
    return some (.write x (← expr))
  set saved
  return none

-- 原始存储申请只接受固定顺序的两臂，不能放宽为任意枚举匹配。
private def storageMatch (p : Token) (nested : Parser (Array Stmt)) : Parser Stmt := do
  expect "heap"
  expect "."
  let init ← if ← accept "try_slice" then do
      let backing ← atom false
      let size ← atom false
      let alignment ← atom false
      pure (Expr.call {p with text := "#slice"} #[backing,size,alignment])
    else do
      expect "try_allocate"
      let size ← atom false
      let alignment ← atom false
      pure (Expr.call {p with text := "#storage"} #[size,alignment])
  expect "{"
  expect "Ok"
  let x ← name
  expect "=>"
  let yes ← nested
  let _ ← accept ","
  expect "Err"
  expect "_"
  expect "=>"
  let no ← nested
  let _ ← accept ","
  expect "}"
  return .attempt p init x yes no

private def matchArms (nested : Parser (Array Stmt)) : Parser MatchArms := do
  expect "{"
  let mut arms := #[]
  while !(← accept "}") do
    let tag ← name
    let arg ← if (← peek).text == "=>" then pure none else some <$> name
    expect "=>"
    let body ← if (← peek).text == "{" then nested else do
      let start ← peek
      let e ← expr
      expect ";"
      pure #[Stmt.discard start e]
    arms := arms.push (tag,arg,body)
    let _ ← accept ","
  return arms

private def matchStmt (p : Token) (nested : Parser (Array Stmt)) : Parser Stmt := do
  let receiver ← peek
  if receiver.text == "heap" && (← peek 2).text != "try_new" then
    return ← storageMatch p nested
  if (← peek 1).text != "." || (← peek 2).text != "try_new" then
    let src ← name
    return .cases p src (← matchArms nested)
  let call ← if receiver.text == "heap" then do
      expect "heap"
      expect "."
      expect "try_new"
      pure (Expr.call {receiver with text := "heap.try_new"} #[← expr])
    else expr
  let body := Stmt.matchOnce p call (← matchArms nested)
  -- 直接匹配 heap.try_new 仍可在未导入 Result 时使用。
  return (Stmt.directAttempt? "heap.try_new" body).getD (.scope p body)

partial def block : Parser (Array Stmt) := do
  expect "{"
  let mut code := #[]
  while !(← accept "}") do
    let p ← peek
    if ← accept "let" then
      code := code.push (← binding)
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
      let e ← expr
      if explicit then
        code := code.push (.ret p e)
        expect ";"
      else if ← accept ";" then
        code := code.push (.discard p e)
      else
        code := code.push (.ret p e)
        expect "}"
        break
  return code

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
      cs := cs.push (← name,← name)
    else if k.text == "precondition" || k.text == "postcondition" then
      let _ ← next
      clauses := clauses.push ⟨site,k.text == "postcondition",← expr⟩
    else
      throw (site.error "MACRO: 约束模板只能生成接口约束、入口或出口条件")
    if (← peek).text != "#endConstraint" then expect ";"
  return (cs.toList,clauses.toList)

private def functionAttachments (intents : Array (String × Intent)) :
    Parser (List (Token × Token) × List Clause × Option Token) := do
  let (cs,clauses) ← attachments
  unless ← accept "#parent" do return (cs,clauses,none)
  let source ← name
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
  -- 只有标准库可在自己的模块名下声明限定入口，普通声明保持无点标识符。
  let n ← if exported && library.map Stdlib.stem == some root.text && (← peek).text == "." then do
      expect "."
      let member ← name
      pure {root with text := root.text ++ "." ++ member.text}
    else pure root
  expect "="
  let paramsAt := (← get).pos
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
  let resultAt := (← get).pos
  let result ← ty
  if (← peek).text == "->" then throw ((← peek).error "返回函数类型请加括号")
  let (constraints,clauses,parentSource) ← functionAttachments intents
  let bodyAt := (← get).pos
  let decl : Func := {
    name := n, exported, intents := intents.toList, groups := groups.toList, result, body := ← block,
    constraints, clauses, total, parentSource }
  return {decl,paramsAt,resultAt,bodyAt}

def func (exported : Bool) (library : Option String := none) : Parser Func := do
  return (← functionParts exported library).decl

private def typeParams : Parser (List Token) := do
  let mut ps := #[]
  while isName (← peek).text do
    let p ← name
    if ps.any (fun (q : Token) => q.text == p.text) then throw (p.error "DUPLICATE: 类型参数重名")
    ps := ps.push p
  return ps.toList

def recordDef : Parser RecordDef := do
  let n ← name
  let ps ← typeParams
  if ← accept ":" then throw (n.error s!"COPY: 请改用 impl Copy for {n.text}")
  expect "{"
  let mut fields := #[]
  while !(← accept "}") do
    let field ← param
    if field.1.text == "write" then throw (field.1.error "当前解释器保留 write 作为堆写入方法")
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
  modify fun st => {st with externalResult := true}
  let result ← ty
  modify fun st => {st with externalResult := false}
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
  return {m with records := m.records.push r, layouts := m.layouts.push (r.name.text,pack,align)}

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
          let a ← if empty then pure Ty.unit else ty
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
    return (m,ends)
  return (← p.run {ts,handles,target}).1

-- 只在 L2 请求声明视图时记录源码顺序。沿用模块解析器的全部声明边界。
def declarationEnds (ts : Array Token) (target : IntTarget) (handles : Array Handle) :
    Except String (Array Nat) := do
  return (← modulePass handles ts target none true).2

def tokens (ts : Array Token) (target : IntTarget := {}) (library : Option String := none)
    (imported : Array Handle := #[]) (knownTypes : List String := []) : Except String Module := do
  let (m,_) ← modulePass imported ts target library
  let m ← if m.handles.isEmpty then pure m else Prod.fst <$> modulePass (imported ++ m.handles) ts target library
  -- 在合并模块前绑定，避免用户声明的 struct T 捕获标准库里的 T。
  let known := knownTypes ++ m.records.toList.map (·.name.text) ++ m.enums.toList.map (·.name.text)
  let funcs := m.funcs.map fun f => Id.run do
    if f.ffi.isSome then return f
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
