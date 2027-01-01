import Accord.Frontend.Integer
import Accord.Frontend.Decimal
import Accord.Package.Scope

/-! 新 L1 顺序子集。保留位置，以便在执行前报告名字、类型与所有权错误。 -/
namespace Accord

/-- 纯字符串入口仍不访问文件系统。文件入口额外保留前缀和正文各自的位置。 -/
structure SourceUnit where
  body : String
  file : String := ""
  header : Option (String × String) := none
  scope : Package.Scope := {}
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
  -- 后缀调用已把接收者放进实参数组，仍需与普通的同名调用区分。
  postfixCall : Bool := false
  deriving Inhabited, Repr, BEq

def Token.location (t : Token) : String :=
  let pos := s!"{t.line}:{t.col}"
  if t.file.isEmpty then pos else t.file ++ ":" ++ pos

def Token.error (atToken : Token) (msg : String) : String :=
  s!"{atToken.location}: {msg}"

-- match 的目标类型已确定。允许模式沿用变体的源码名，内部仍保存唯一的声明名。
def Token.matchesVariant (decl tag : Token) : Bool :=
  decl.text == tag.text || decl.text.startsWith (tag.text ++ "#mod#")

def Token.shortCircuit (op : Token) := op.text == "and" || op.text == "or"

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

-- 一个可打印 ASCII 字符或一次转义。原始拼写保留在词元中，穿过宏展开。
def byte? (s : String) : Option UInt8 := do
  match s.toList with
  | ['b','\'',c,'\''] =>
    guard (' ' ≤ c && c ≤ '~' && c != '\'' && c != '\\')
    return c.toNat.toUInt8
  | ['b','\'','\\',c,'\''] =>
    match c with
    | 'n' => return 10
    | 'r' => return 13
    | 't' => return 9
    | '0' => return 0
    | '\\' | '\'' | '"' => return c.toNat.toUInt8
    | _ => none
  | ['b','\'','\\','x',h,l,'\''] =>
    return (← nat? ("0x" ++ String.ofList [h,l])).toUInt8
  | _ => none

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
              throw ((Token.mk "" line i file false).error "STRING_ESCAPE: 未知或未完成的转义")
            i := i + 1
        unless closed do throw ((Token.mk "" line (start+1) file false).error "STRING: 字符串缺少结束引号")
      else if pair == "b'" then
        let size := if chars[i+1]? != some '\\' then 4 else if chars[i+2]? == some 'x' then 7 else 5
        i := start + size
        if i > chars.size || (byte? (String.ofList (chars.extract start i).toList)).isNone then
          throw ((Token.mk "" line (start+1) file false).error "BYTE: 需要一个可打印 ASCII 字符或有效的单字节转义")
      else if pair == "0x" || pair == "0X" then
        i := i + 1
        while i < chars.size && chars[i]!.isHexDigit do i := i + 1
        if i == start + 2 || chars[i]?.any ident then
          throw ((Token.mk "" line (start+1) file false).error "HEX: 十六进制字面量需要 0-9、a-f 或 A-F")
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
            throw ((Token.mk "" line (start+1) file false).error "FLOAT: 指数需要十进制数字")
          while i < chars.size && chars[i]!.isDigit do i := i+1
      else if ["&&","->","=>","==","!=","<=",">=","<<",">>"].contains pair then
        i := i + 1
      else if pair == "||" || !"(){}[]:;,.+-*/%=<>!#\"&|^".toList.contains c then
        throw ((Token.mk "" line (start+1) file false).error s!"无法识别字符 {c}")
      -- parent!(x) 是签名标注，保留括号并让标记穿过 L2。
      if c == '(' && out.size ≥ 2 && out.back!.text == "!" && out[out.size-2]!.text == "parent" then
        let site := out[out.size-2]!
        out := out.pop.pop.push {site with text := "#parent"}
      out := out.push ⟨String.ofList (chars.extract start i).toList,line,start+1,file,false⟩
  return out.push ⟨"<eof>",line+1,1,file,false⟩

def lex (src : String) := lexFile src ""

def lexSource (src : SourceUnit) : Except String (Array Token) := do
  let some (file,header) := src.header | return ← lexFile src.body src.file
  let before ← lexFile header file
  return before.pop ++ (← lexFile src.body src.file)

end Parse

-- 类型名字来自标准库。只接受预置的一元存储别名，用户源码不能据此声明平台原语。
def Stdlib.cellName : String := Id.run do
  let .ok ts := Parse.lex (include_str "../../stdlib/core/prelude.ac") | return ""
  let ["let",n,"(",t,")","=","Cell","(",u,")",";","<eof>"] := ts.toList.map Token.text | return ""
  return if t == u then n else ""

#guard !Stdlib.cellName.isEmpty

-- 模块身份始终包含目录。只有库内限定函数名和既有诊断码使用文件名。
def Stdlib.stem (path : String) : String := (path.splitOn ".").getLast!

inductive Expr where
  | num (t : Token) (n : Int)
  | byte (t : Token) (value : UInt8)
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

-- 编译器生成的交换不受源码遮蔽。普通 replace 只在没有用户声明时接管旧值。
private def exchangeOp := "#exchange"

def Expr.exchange (site dst next : Token) : Expr :=
  .call {site with text := exchangeOp} #[.var dst,.var next]

def Expr.exchange? (e : Expr) (unbound : Token → Bool) : Option (Token × Expr) := do
  let .call k #[.var dst,rhs] := e | none
  guard (k.text == exchangeOp || (k.text == "replace" && unbound k))
  return (dst,rhs)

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
  deriving Inhabited, Repr

-- 嵌套归纳类型的自动 BEq 对内核不透明。返回列的证明需要检查实际比较。
mutual
  def Ty.same : Ty → Ty → Bool
    | .integer x, .integer y | .overflow x, .overflow y => x == y
    | .fixedArray x n, .fixedArray y m => x == y && n == m
    | .f64, .f64 | .str, .str | .bool, .bool | .storage, .storage | .unit, .unit => true
    | .cell x, .cell y => x.same y
    | .handle x r, .handle y s => x == y && r == s
    | .named x, .named y => x == y
    | .applied x xs, .applied y ys => x == y && Ty.sameList xs ys
    | .arrow xs x, .arrow ys y => Ty.sameList xs ys && x.same y
    | _, _ => false

  def Ty.sameList : List Ty → List Ty → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.same y && Ty.sameList xs ys
    | _, _ => false
end

instance : BEq Ty := ⟨Ty.same⟩

-- 只收录单个名字就能确定的内置类型。Owned、Array 等另有参数语法。
def Ty.builtin? : String → Option Ty
  | "Bool" => some .bool
  | "Str" => some .str
  | "f64" => some .f64
  | "Buffer" => some .storage
  | n => Ty.integer <$> IntKind.parse n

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
  | .fixedArray k n => s!"Array({k}, {n})"
  | .overflow k => s!"Overflow({k})"
  | .bool => "Bool"
  | .cell a => Stdlib.cellName ++ "(" ++ a.showType ++ ")"
  | .storage => "Buffer"
  | .handle n _ => n
  | .unit => "()"
  | .named s => s
  | .applied n args =>
    n ++ "(" ++ String.intercalate ", " (args.map Ty.showType) ++ ")"
  | .arrow ps r =>
    let args := match ps with
      | [a] => a.showType
      | [] => "()"
      | _ => String.intercalate ", " (ps.map Ty.showType)
    "(" ++ args ++ " -> " ++ r.showType ++ ")"

instance : ToString Ty := ⟨Ty.showType⟩

-- 两臂匹配的绑定形式。一臂交付载荷，另一臂直接返回构造器。
-- 模式变量只允许原样转交，不进入外层的名字环境。
structure MatchBinding where
  site : Token
  family : Option Token
  keep : Token
  stop : Token
  target : Token
  nullary : Bool
  -- 仅 let 的局部借用携带 #ref / #mut。普通值传播不改变载荷权限。
  loan : Option Token := none
  deriving Inhabited, Repr

inductive Stmt where
  | unpack (ctor : Token) (names : Array Token) (src : Token)
  | cases (p src : Token) (arms : Array (Token × Option Token × Array Stmt))
  | bindMatch (pat : MatchBinding) (x : Token) (ty : Option Ty) (expr : Expr)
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

-- 修饰词属于形参或局部绑定，不构造可存储的类型。内部生成的捕获形参没有源码声明。
inductive Intent where
  | byValue | readOnly | writeback
  deriving Inhabited, Repr, BEq

-- 仅供 let 展开。词法器不把 # 和源码标识符合成一个名字。
def Token.loan? (t : Token) : Option Intent :=
  match t.text with
  | "#ref" | "#pathRef" => some .readOnly
  | "#mut" | "#mutBox" | "#pathMut" => some .writeback
  | _ => none

-- 仅在投影定义处已逐步核对的路径内使用。不能赋予接收者或用户语句模块权限。
def Token.replaysPath (t : Token) := t.text == "#pathRef" || t.text == "#pathMut"

-- 借用只修饰函数出口。Ty 仍只描述值的形状，泛型实参与字段没有这种构造。
inductive LoanCarrier where
  | direct | optional | fallible
  deriving Inhabited, Repr, BEq

structure LoanResult where
  mode : Intent
  carrier : LoanCarrier
  deriving Inhabited, Repr, BEq

def Intent.loanOp (mode : Intent) (t : Token) : Token :=
  {t with text := if mode == .readOnly then "#ref" else "#mut"}

structure Func where
  name : Token
  exported : Bool
  -- 仅由标准库导入器设置，随特化保留。函数拼写不产生模块权限。
  library : Option String := none
  -- 本地模块的权限跟随定义处，在特化、闭包和接口方法展开时保留。
  modulePath : String := ""
  libraryPrivate : Bool := false
  -- 只有 impl T 声明的函数才登记固有方法，不能从名字或形参类型猜测。
  method : Option String := none
  -- 匿名函数提升后，首组只接收词法捕获。其类型在创建闭包的位置确定。
  captures : Nat := 0
  groups : List (List (Token × Ty))
  result : Ty
  projection : Option LoanResult := none
  body : Array Stmt
  -- 聚合值展开后，保留清理方法和按形参顺序排列的内部字段名。
  releases : List ReleasePlan := []
  intents : List (String × Intent) := []
  -- 需要在闭包销毁时交回的内部叶子。目标在绑定处按词法身份解析。
  restores : List String := []
  outputs : Option (List Ty) := none
  widths : List Nat := []
  -- 降级时生成。共享形参沿这些下标和静态列读取实参的子树。
  -- 随签名进入增量缓存键，调用者无须检查目标的函数体。
  viewParams : List (String × List (Token × Option Nat)) := []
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

def Func.receiverIndex? (f : Func) : Option Nat :=
  f.params.findIdx? fun (_,a) => a != .named "Type" && a != .arrow [.named "Type"] (.named "Type")

def Func.receiver? (f : Func) : Option Ty := do
  return (← f.params[← f.receiverIndex?]?).2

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

/-- C 标识符和报错位置取自声明。模块限定只修改 record，保留包内类型身份。 -/
structure CLayoutDecl where
  record : String
  name : Token
  pack : Nat
  align : Nat
  deriving Inhabited, Repr

structure Module where
  publicTypes : List String := []
  libraries : List String := []
  -- 按调用方记录可见的固有方法与接口，避免把依赖的导入带入当前文件。
  methodScopes : List (String × List String) := []
  privateFields : List (String × String) := []
  handles : Array Handle := #[]
  layouts : Array CLayoutDecl := #[]
  interfaces : Array Interface := #[]
  implementations : Array Implementation := #[]
  enums : Array EnumDef := #[]
  target : IntTarget := {}
  funcs : Array Func := #[]
  records : Array RecordDef := #[]
  deriving Inhabited

def Module.cLayout? (m : Module) (record : String) : Option CLayoutDecl :=
  m.layouts.find? (·.record == record)

-- 类型特化前后都要检查标准库身份。透明同名枚举与带模块后缀的类型不取得权限。
def Module.carrier? (m : Module) (family : String) : Option LoanCarrier :=
  if family == "Option" && m.libraries.contains "core.option" then some .optional
  else if family == "Result" && m.libraries.contains "core.result" then some .fallible
  else none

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

end Accord
