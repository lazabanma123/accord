import Accord.Frontend.Foreign

/-! 把外部声明中的值类型接到宿主 C 编译器。句柄的交接由调用方处理。 -/
namespace Accord.C11Host

structure Signature where
  args : List Ty
  result : Ty
  records : List RecordDef
  layouts : List CLayoutDecl
  target : IntTarget
  deriving Inhabited

instance : Repr Signature where
  reprPrec s prec := reprPrec (s.args, s.result, s.records, s.layouts, s.target.defaultInt,
    (Ty.integer .usize).byteWidth? s.target) prec

-- 只携带出现在该声明中的布局。Foreign.prepare 核对字段类型及定长数组长度。
def signature (m : Module) (f : Func) : Signature :=
  let args := f.params.toList.map Prod.snd
  let used := fun (n : String) => (f.result :: args).contains (.named n)
  ⟨args, f.result, m.records.toList.filter (used ·.name.text),
    m.layouts.toList.filter (used ·.record), m.target⟩

private def intType : IntKind → String
  | .i8 => "int8_t" | .i16 => "int16_t" | .i32 => "int32_t" | .i64 => "int64_t"
  | .u8 => "uint8_t" | .u16 => "uint16_t" | .u32 => "uint32_t" | .u64 => "uint64_t"
  | .usize => "size_t"

private def identifier (n : String) : Bool :=
  !n.isEmpty && Parse.first n.front && n.toList.all Parse.ident

private def layoutFor (s : Signature) (n : String) : Except String CLayoutDecl := do
  let some decl := s.layouts.find? (·.record == n) | throw s!"缺少 C 布局 {n}"
  unless identifier decl.name.text do
    throw (decl.name.error s!"外部结构名不能用于 C 标识符 {decl.name.text}")
  return decl

private def recordType (decl : CLayoutDecl) := "accord_record_" ++ decl.name.text
private def writerName (decl : CLayoutDecl) := "ac_to_" ++ decl.name.text

-- 只检查本次输出用到的声明。同一声明可供多个签名复用，不能按 C 文本合并不同类型。
def checkRecordNames (decls : List CLayoutDecl) : Except String Unit := do
  let mut seen : Std.HashMap String CLayoutDecl := {}
  for decl in decls do
    let key := recordType decl
    if let some prev := seen[key]? then
      if prev.record != decl.record then
        throw (decl.name.error s!"C 类型名 {key} 重复，另一声明在 {prev.name.location}")
    else
      seen := seen.insert key decl

def Signature.ctype (s : Signature) : Ty → Except String String
  | .integer k => pure (intType k)
  | .unit => pure "void"
  | .handle .. => pure "void *"
  | .named n => recordType <$> layoutFor s n
  | t => throw s!"不支持的 C 类型 {t}"

private def lookup (s : Signature) (n : String) : Except String RecordDef := do
  let some d := s.records.find? (·.name.text == n) | throw s!"未找到 C 结构 {n}"
  return d

def declarable (n : String) : Bool :=
  let keywords := ["auto","break","case","char","const","continue","default","do","double",
    "else","enum","extern","float","for","goto","if","inline","int","long","register","restrict",
    "return","short","signed","sizeof","static","struct","switch","typedef","union","unsigned",
    "void","volatile","while"]
  identifier n && !keywords.contains n && !n.startsWith "__" &&
    !(n.startsWith "_" && n.toList[1]?.any Char.isUpper)

private def fieldName (t : Token) : Except String String := do
  unless declarable t.text do throw (t.error s!"外部字段名不能用于 C 标识符 {t.text}")
  return t.text

private def recordDecl (s : Signature) (n : String) : Except String String := do
  let d ← lookup s n
  let m : Module := {layouts := s.layouts.toArray, target := s.target}
  let layout ← Foreign.layout m d
  let decl ← layoutFor s n
  let (pack,align) := (decl.pack,decl.align)
  let ty := recordType decl
  let mut code := ""
  if pack != 0 then code := s!"#pragma pack(push, {pack})\n"
  code := code ++ "typedef struct "
  -- 同时指定打包和整体对齐时，不能通过抬高首字段的对齐来改变打包规则。
  if align != 0 then
    code := code ++ s!"\n#ifdef _MSC_VER\n__declspec(align({align}))\n#else\n__attribute__((aligned({align})))\n#endif\n"
  code := code ++ ty ++ " {\n"
  for (field,t) in d.fields do
    if let some (k,len) := t.fixedArray? then
      code := code ++ s!"    {intType k} {← fieldName field}[{len}];\n"
    else
      code := code ++ s!"    {← s.ctype t} {← fieldName field};\n"
  code := code ++ "} " ++ ty ++ ";\n"
  if pack != 0 then code := code ++ "#pragma pack(pop)\n"
  code := code ++ s!"_Static_assert(sizeof({ty}) == {layout.size}, \"{ty} size\");\n" ++
    s!"_Static_assert(_Alignof({ty}) == {layout.alignment}, \"{ty} alignment\");\n"
  for (field,offset) in layout.offsets do
    code := code ++ s!"_Static_assert(offsetof({ty}, {field}) == {offset}, \"{ty}.{field} offset\");\n"
  return code

def typeDecls (s : Signature) : Except String (List (String × String)) := do
  let types := s.result :: s.args
  let mut decls := #[]
  let usesSize := fun (t : Ty) => t == .integer .usize || t.fixedArray?.any (·.1 == .usize)
  if types.any usesSize || s.records.any (·.fields.any (usesSize ·.2)) then
    let some w := (Ty.integer .usize).byteWidth? s.target | throw "缺少 usize 宽度"
    decls := decls.push ("#usize", s!"_Static_assert(sizeof(size_t) == {w}, \"usize width\");\n")
  for t in types.eraseDups do
    if let .named n := t then decls := decls.push (n, ← recordDecl s n)
  return decls.toList

private def readInt (s : Signature) (k : IntKind) (x : String) : String :=
  let neg := if (s.target.range k).lo < 0 then s!"({x}) < 0" else "0"
  s!"ac_num((uint64_t)({x}), {neg})"

private def writeInt (s : Signature) (k : IntKind) (x : String) : String :=
  -- 负数按补码恢复为 -1 - ~bits，最小 i64 也不会取负溢出或越界转型。
  let bits := s!"({x}).bits"
  if (s.target.range k).lo < 0 then
    s!"({intType k})(({x}).neg ? -1 - (int64_t)~{bits} : (int64_t){bits})"
  else s!"({intType k}){bits}"

-- 数组不能通过 C 赋值复制。按结构体生成一个写回函数，避免展开每个元素。
-- 从基址加字段偏移计算字节地址，packed 字段也无需构造未对齐的整数指针。
def writers (s : Signature) (types : List Ty) : Except String (List (String × String)) := do
  let mut out := #[]
  for ty in types.eraseDups do
    let .named n := ty | continue
    let d ← lookup s n
    unless d.fields.any (·.2.fixedArray?.isSome) do continue
    let decl ← layoutFor s n
    let t := recordType decl
    let mut body := "#include <string.h>\nstatic " ++ t ++ s!" {writerName decl}(ac_value v)" ++ " {\n" ++
      "    " ++ t ++ " out = {0};\n"
    for (field,ft) in d.fields, i in [:d.fields.size] do
      let name ← fieldName field
      let item := s!"ac_peek(v, {i})"
      if let some (k,len) := ft.fixedArray? then
        let ptr := s!"(unsigned char *)&out + offsetof({t}, {name})"
        let data := s!"ac_array_data({item}, {len}, sizeof({intType k}))"
        body := body ++ s!"    memcpy({ptr}, {data}, sizeof out.{name});\n"
      else
        let .integer k := ft | throw s!"不支持的 C 字段 {n}.{name}"
        body := body ++ s!"    out.{name} = {writeInt s k item};\n"
    out := out.push ("#write_" ++ n,body ++ "    return out;\n}\n")
  return out.toList

-- expr 必须是已求值的快照。toC 只借读记录，调用方仍负责释放原值。
def toC (s : Signature) (ty : Ty) (expr : String) : Except String String := do
  match ty with
  | .integer k => return writeInt s k expr
  | .named n =>
    let d ← lookup s n
    if d.fields.any (·.2.fixedArray?.isSome) then
      return s!"{writerName (← layoutFor s n)}({expr})"
    let mut fields := #[]
    for (_,t) in d.fields, i in [:d.fields.size] do
      let .integer k := t | throw s!"{n} 的 C 字段必须是整数"
      fields := fields.push (writeInt s k s!"ac_peek({expr}, {i})")
    return "(" ++ (← s.ctype ty) ++ "){" ++ String.intercalate ", " fields.toList ++ "}"
  | _ => throw s!"不支持按值传入 C 的类型 {ty}"

def fromC (s : Signature) (ty : Ty) (expr : String) : Except String String := do
  match ty with
  | .integer k => return readInt s k expr
  | .named n =>
    let d ← lookup s n
    let mut fields := #[]
    for (field,t) in d.fields do
      let name ← fieldName field
      if let some (k,len) := t.fixedArray? then
        let ptr := s!"(const unsigned char *)&({expr}) + offsetof({← s.ctype ty}, {name})"
        fields := fields.push s!"ac_array_from({ptr}, {len}, sizeof({intType k}))"
      else
        let .integer k := t | throw s!"不支持的 C 字段 {n}.{name}"
        fields := fields.push (readInt s k s!"({expr}).{name}")
    return s!"ac_pack({d.fields.size}, (ac_value[])" ++ "{" ++ String.intercalate ", " fields.toList ++ "})"
  | _ => throw s!"不支持从 C 按值返回的类型 {ty}"

end Accord.C11Host
