import Accord.Frontend.Modes
import Accord.IR.Flow
import SHITalgebra.Derived.Concurrency.TaskLoans

/-! 同一棵控制流树供值执行、所有权投影与跨调用依赖检查使用。 -/
namespace Accord
open SHITalgebra
abbrev Check := Except String

inductive Binary where
  | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
  | wrappingAdd | saturatingAdd | addOverflow
  | bitAnd | bitOr | bitXor | shl | shr
  deriving Inhabited, BEq

def Binary.parse : String → Option Binary
  | "+" | "add" => some .add
  | "-" | "sub" => some .sub
  | "*" | "mul" => some .mul
  | "/" | "div" => some .div
  | "%" | "mod" => some .mod
  | "==" | "eq" => some .eq
  | "!=" | "ne" => some .ne
  | "<" | "lt" => some .lt
  | "<=" | "le" => some .le
  | ">" | "gt" => some .gt
  | ">=" | "ge" => some .ge
  | "wrapping_add" => some .wrappingAdd
  | "saturating_add" => some .saturatingAdd
  | "add_overflow" => some .addOverflow
  | "&" | "bit_and" => some .bitAnd
  | "|" | "bit_or" => some .bitOr
  | "^" | "bit_xor" => some .bitXor
  | "<<" | "shl" => some .shl
  | ">>" | "shr" => some .shr
  | _ => none

def Binary.comparison : Binary → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

-- 只有普通整数字面量的组合能接受另一侧的位宽。字节字面量已有固定的 u8 类型。
partial def Expr.literalArithmetic (primitive : Token → Bool) : Expr → Bool
  | .num .. => true
  | .call t #[a] => t.text == "bit_not" && primitive t && literalArithmetic primitive a
  | .binary t a b | .call t #[a,b] =>
    match Binary.parse t.text with
    | some op => !op.comparison && op != .addOverflow && primitive t &&
        literalArithmetic primitive a && literalArithmetic primitive b
    | none => false
  | _ => false

-- 特化与数据展开在降级前也要确定表达式的类型，尤其是 id(1 + b'A')。
def Expr.useRightWidth (e : Expr) (right : Option Ty) (m : Module) (bound : String → Bool) : Bool :=
  e.unaryZero || (right.any (·.intKind?.isSome) && e.literalArithmetic fun t =>
    !bound t.text && !m.records.any (·.name.text == t.text) && !m.funcs.any (·.name.text == t.text))

-- 浮点值在普通值槽里以 binary64 的位保存。位转换不改变值表示。
inductive FloatOp where
  | binary (op : Binary)
  | ofInt | toInt | finite
  deriving Inhabited

def floatPrimitive : String → Option (Ty × Ty × Option FloatOp)
  | "i64_to_f64" => some (.integer .i64,.f64,some .ofInt)
  | "f64_to_i64" => some (.f64,.integer .i64,some .toInt)
  | "f64_to_bits" => some (.f64,.integer .u64,none)
  | "f64_from_bits" => some (.integer .u64,.f64,none)
  | "f64_is_finite" => some (.f64,.bool,some .finite)
  | _ => none

-- 只有不携带子资源、引用或嵌套记录的元素可按值直接存储。
structure Column where
  offset : Nat
  bytes : Nat
  signed : Bool
  deriving Inhabited

inductive ElementRepr where
  | slots
  | scalar (signed : Bool)
  | flat (columns : List Column)
  deriving Inhabited

-- 模型堆每槽只存一个 Nat。字段编码仅用于解释器回放，不表示真实 ABI。
structure CellLayout where
  size : Nat
  alignment : Nat
  fields : List (Nat × Bool) := []  -- 字段位宽和有符号性
  elements : ElementRepr := .slots
  -- 独占借用和按下标移出只交换完整的资源对象，不能把枚举的占位当成元素。
  loan : Bool := false
  deriving Inhabited

-- 元素交接由本指令投影，整块读写单独检查。取出普通值时 slot 为 0。
inductive ElementOp where
  | append (block item : Nat) (ty : Ty)
  | take (block item : Nat) (ty : Ty) (slot : Nat)
  | get (block item index : Nat)
  | set (block index item : Nat)
  | swapLast (block index : Nat)
  | relocate (src dst : Nat)
  deriving Inhabited

-- 从唯一活根沿只读路径观察槽位。每步记录下标绑定和可选的装箱字段号。
-- 最后一步可读资源载荷、装箱内的值字段或直接存放的 Copy 元素。
inductive SlotResult where
  | payload
  | absent
  | field
  | item (layout : CellLayout)
  deriving Inhabited

abbrev SlotPath := List (Nat × Option Nat)

inductive StorageOp where
  | arrayRepeat (count width : Nat)
  | arrayGet (signed : Bool)
  | arraySet
  | reserve
  | child (owner parent : Nat)
  | valid | request | size | alignment | byte | initialize (block size alignment : Nat)
  | packValue (fields : List (Nat × Bool)) | unpackValue (fields : List (Nat × Bool))
  | inspect (block : Nat) (path : SlotPath) (result : SlotResult)
  deriving Inhabited

-- 字面量指向程序内不可变的 UTF-8 数据，不创建资源槽。
inductive TextOp where
  | literal (text : String)
  | length
  | byteAt
  deriving Inhabited

def textPrimitive : String → Option (Ty × TextOp)
  | "str.len" => some (.integer .usize,.length)
  | "str_byte_at" => some (.integer .u8,.byteAt)
  | _ => none

-- 只提供推导所需的结果类型。导入、私有访问和实参检查仍在降级时执行。
def fixedPrimitiveResult? (name : String) : Option Ty := do
  if let some (result,_) := textPrimitive name then return result
  let (_,result,_) ← floatPrimitive name
  return result

-- 槽号只在各自帧内有意义。跨帧交接按列比较类型，包含资源载荷。
def ResultPorts.sameTypes (actual expected : List (Nat × Ty)) : Bool :=
  actual.map Prod.snd == expected.map Prod.snd

-- 没有复合结果与返回零列是两种不同的调用约定。
def ResultPorts.compatible : Option (List (Nat × Ty)) → Option (List (Nat × Ty)) → Bool
  | none, none => true
  | some actual, some expected => ResultPorts.sameTypes actual expected
  | _, _ => false

/-- create/write 的载荷在执行时从值栈取得。投影只需要位置和访问方式。 -/
inductive Op where
  | host (spec : External) (live : Option Nat)
  | acquire (owner slot : Nat) (label : String)
  | text (op : TextOp)
  | push (n : Int)
  | get (id : Nat)
  | set (id : Nat)
  | binary (t : Token) (op : Binary) (range : IntRange)
  | floating (t : Token) (op : FloatOp)
  | convert (range : IntRange)
  -- 创建函数值只绑定环境。即使其余参数组为空，也必须等到显式调用。
  | function (name : String) (captures : Nat := 0)
  | worker (site : Token) (name : String)
  | launch (task : Nat) (input : Option Nat)
  | inactive (ids : List Nat)
  | apply (t : Token) (arity : Nat)
  | invoke (t : Token) (args : List (Passing × Nat)) (target : Option Nat)
      (outputs : Option (List (Nat × Ty))) (slots : List Nat)
  | seal (root : Nat) (fields : List (Nat × Ty))
  | openCell (root : Nat) (fields : List (Nat × Ty)) (slots : List Nat)
  | gather (fields : List (Nat × Ty))
  | port (i : Owner.Instr)
  | pack (count : Nat)
  | field (index : Nat)
  | drop
  | available
  | storage (op : StorageOp)
  | elements (op : ElementOp) (layout : CellLayout)
  | ret
  | mem (i : Owner.Instr) (label : String)
  | vacant (owner slot : Nat)
  | fresh (owner slot : Nat) (label : String)
  | duplicate (src owner slot : Nat) (fromLabel label : String)
  deriving Inhabited

abbrev Code := Control Op

-- 执行和投影共用同一份实参。调用方只移交义务，实际释放由接收方负责。
def Passing.effect : Passing × Nat → Option Owner.Instr
  | (.shared, x) => some (.read x)
  | (.owned, x) => some (.write x 0)
  | (.taken, x) => some (.free x)
  | (.value, _) | (.update, _) => none

-- 接收名来自实际结果列，槽号仅给 E 提示。提示不参与值执行。
def ResultPorts.owners (fields : List (Nat × Ty)) : List Nat :=
  fields.filterMap fun (id,ty) => if ty.resource then some id else none

def ResultPorts.targets (target : Option Nat) (outputs : Option (List (Nat × Ty))) : List Nat :=
  target.toList ++ ResultPorts.owners (outputs.getD [])

def ResultPorts.creates (ids slots : List Nat) : List Owner.Instr :=
  List.zipWith (fun id slot => .create id slot 0) ids slots

-- zipWith 可能截断，故最终过程必须逐条核对接收名和提示的数量。
def Op.hintsFit : Op → Bool
  | .invoke _ _ target outputs slots =>
    (ResultPorts.targets target outputs).length == slots.length
  | .openCell _ fields slots => (ResultPorts.owners fields).length == slots.length
  | .elements (.take _ _ ty slot) _ => ty.resource == (slot != 0)
  | _ => true

-- 一个计算操作可以要求多个有序动作。复制必须先读仍存活的源，才可创建目标。
def Op.effects : Op → List Owner.Instr
  | .mem i _ | .port i => [i]
  | .acquire x slot _ | .vacant x slot | .fresh x slot _ => [.create x slot 0]
  | .duplicate src x slot .. => [.read src, .create x slot 0]
  | .invoke _ args target outputs slots =>
    args.filterMap Passing.effect ++
      ResultPorts.creates (ResultPorts.targets target outputs) slots
  | .seal _ fields => (ResultPorts.owners fields).map Owner.Instr.free
  | .openCell _ fields slots => ResultPorts.creates (ResultPorts.owners fields) slots
  | .elements (.append _ id ty) _ => if ty.resource then [.free id] else []
  | .elements (.take _ id ty slot) _ => if ty.resource then [.create id slot 0] else []
  | .host .. | .text .. | .push .. | .get .. | .set .. | .binary .. | .floating .. | .convert .. | .function .. |
    .worker .. | .launch .. | .inactive .. | .apply .. |
    .gather .. | .pack .. | .field .. | .drop | .available | .storage .. | .elements .. | .ret => []

def Control.project : Code → Projection
  | .block ops => .block (ops.flatMap Op.effects)
  | .seq a b => .seq a.project b.project
  | .branch a b => .branch a.project b.project
  | .loop t b => .loop (t.flatMap Op.effects) b.project
  | .exit dest => .exit dest

-- 对降级后的真实操作再次检查形参权限，避免单靠源码扫描判定能否传入别名。
def Control.allOps (ok : Op → Bool) : Code → Bool
  | .block ops => ops.all ok
  | .seq a b | .branch a b => a.allOps ok && b.allOps ok
  | .loop test b => test.all ok && b.allOps ok
  | .exit _ => true

-- 值表示提示只用于 C 代码生成。未知编号一律可能持有记录或闭包。
structure Numbers where
  ids : Std.HashSet Nat := {}
  result : Bool := false
  deriving Inhabited

structure Procedure where
  name : String
  arity : Nat
  widths : List Nat
  modes : List Passing
  output : Option Nat
  code : Code
  warnings : Array String
  loans : TaskLoans.Links := []
  numbers : Numbers := {}
  deriving Inhabited

end Accord
