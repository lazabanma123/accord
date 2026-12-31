import Accord.IR.Lower.Calls
import Accord.IR.Lower.Layout

/-! 值表达式、数字类型传播与函数应用。直接调用复用 Calls 的实参和结果约定。 -/
namespace Accord
open Lower

def resolveValue (m : Module) (c : Context) (x : Token) : Check (Ty × List Op) := do
  -- heap 是根服务。点调用传递标准库的空值，局部名称不能截获生成的构造器。
  if x.text == "heap" && m.libraries.contains "memory.alloc" then
    unless (m.record? "HeapAlloc").any (fun d => d.copyable && d.fields.isEmpty) do
      throw (x.error "TYPE: 根分配器需要空的 HeapAlloc 值")
    return (.named "HeapAlloc",[.pack 0])
  if c.local? x then
    let b ← c.lookup x
    if b.ty.resource then throw (x.error s!"TYPE: {b.ty} 不能当作普通值读取")
    checkPlain m x b.ty
    return (b.ty,[.get b.id])
  let f ← findFn m x
  if !f.clauses.isEmpty || f.total then
    throw (x.error "LIR: 带契约的函数暂只支持直接调用")
  if f.direct c.modes then throw (x.error "CALL: 资源或写回函数暂不支持捕获或间接调用")
  return (f.signature,[.function x.text])

-- 类型只在当前表达式中传播，已绑定的名字、字段与用户函数都有独立类型。
def Lower.primitiveCall (fs : Module) (c : Context) (t : Token) : Bool :=
  !c.local? t && (fs.record? t.text).isNone && !fs.funcs.any (·.name.text == t.text)

private partial def literalArithmetic (fs : Module) (c : Context) : Expr → Bool
  | .num .. => true
  | .call t #[a] => t.text == "bit_not" && primitiveCall fs c t && literalArithmetic fs c a
  | .binary t a b | .call t #[a,b] =>
    match Binary.parse t.text with
    | some op => !op.comparison && op != .addOverflow && primitiveCall fs c t &&
        literalArithmetic fs c a && literalArithmetic fs c b
    | none => false
  | _ => false

private def projectField (fs : Module) (key : Token) (ty : Ty) (code : List Op) :
    Check (Ty × List Op) := do
  if let .overflow k := ty then
    match key.text with
    | "value" => return (.integer k,code ++ [.field 0])
    | "overflow" => return (.bool,code ++ [.field 1])
    | _ => throw (key.error "FIELD: 溢出结果只有 value 和 overflow")
  let mut ty := ty
  let mut ops := code.toArray
  for k in key.text.splitOn "." do
    let .named n := ty | throw (key.error "TYPE: 需要结构体")
    requireFields fs.privateFields key n
    let some d := fs.record? n | throw (key.error "TYPE: 未知结构体")
    let some i := d.fields.findIdx? (·.1.text == k) | throw (key.error "FIELD: 未知字段")
    ty := d.fields[i]!.2
    ops := ops.push (.field i)
  return (ty,ops.toList)

mutual
  partial def scalar (fs : Module) (c : Context) (e : Expr) (expected : Option Ty := none) :
      Check (Ty × List Op) := do
    match e with
    | .alloc t _ | .clone t =>
      throw (t.error "TYPE: 分配与克隆需要直接绑定、赋值或交给 replace")
    | .unit => return (.unit,[.push 0])
    | .var x => resolveValue fs c x
    | .field x key => do
      let b ← c.lookup x
      projectField fs key b.ty [.get b.id]
    | .str _ text => return (.str,[.text (.literal text)])
    | .real _ bits => return (.f64,[.push bits.toNat])
    | .num t n => do
      -- IEEE 754 一元负号要求 -0.0 - x，正负零互换。
      if e.unaryZero && expected == some .f64 then return (.f64,[.push (2^63)])
      let k := (expected.bind Ty.intKind?).getD fs.target.defaultInt
      unless (fs.target.range k).fits n do throw (t.error s!"OVERFLOW: 整数超出 {k} 范围")
      return (.integer k,[.push n])
    | .bool _ b => return (.bool,[.push (if b then 1 else 0)])
    | .read x => do
      let (b,ty) ← c.ownedPayload x
      let l ← cellLayout fs x ty
      let unpack := if l.fields.isEmpty then [] else [Op.storage (.unpackValue l.fields)]
      return (ty,(← c.readOps x b) ++ unpack)
    | .binary t a b => do
      if let .var x := a then
        if t.text == "-" && !c.local? x && fs.funcs.any (·.name.text == x.text) then
          throw (t.error s!"TYPE: 传入负参数请写 {x.text}(-1)")
      let some op := Binary.parse t.text | throw (t.error "未知运算")
      return ← lowerBinary fs c t op a b expected
    | .call t args => do
      if t.text == "#arrayLength" then
        -- 只查询布局，失败分支仍可访问来源。这里不能执行借用或求值任意表达式。
        let ty ← match args with
          | #[.var x] => do pure (← c.lookup x).ty
          | #[.field x key] => do pure (← scalar fs c (.field x key)).1
          | _ => throw (t.error "LOAN: 数组需要已绑定的名字或字段")
        let .fixedArray _ n := ty | throw (t.error "LOAN: 下标需要 Vec 或 Array")
        return (.integer .usize,[.push n])
      if t.text.startsWith "#field_" then
        let #[base] := args | throw (t.error "FIELD: 缺少接收者")
        let (ty,ops) ← scalar fs c base
        return ← projectField fs {t with text := (t.text.drop 7).toString} ty ops
      if !c.local? t then
        if let some d := fs.record? t.text then
          requireFields fs.privateFields t t.text
          unless d.copyable do throw (t.error "TYPE: Move 结构体请先绑定")
          if args.size != d.fields.size then throw (t.error "ARITY: 构造器需要完整字段")
          let mut ops := #[]
          for e in args, (_,ty) in d.fields do
            let (actual, part) ← scalar fs c e (some ty)
            requireTy t ty actual
            ops := ops ++ part.toArray
          return (.named t.text,ops.toList ++ [.pack args.size])
        -- 保留已有同名函数的普通调用和部分应用。
        if primitiveCall fs c t then
          if let some (src,dst,op) := floatPrimitive t.text then
            let #[arg] := args | throw (t.error s!"ARITY: {t.text} 需要一个实参")
            let (ty,ops) ← scalar fs c arg (some src)
            requireTy t src ty
            return (dst,ops ++ op.toList.map (Op.floating t))
          if let some (dst,op) := textPrimitive t.text then
            unless fs.libraries.contains "text.str" do
              throw (t.error "IMPORT: 访问 Str 需要 import std.text.str; 或 import std.text.string;")
            let a :: rest := args.toList | throw (t.error "ARITY: 缺少 Str 实参")
            let (ty,ops) ← scalar fs c a (some .str)
            requireTy t .str ty
            if let .length := op then
              unless rest.isEmpty do throw (t.error "ARITY: str.len 只接受一个 Str")
              return (dst,ops ++ [.text op])
            unless c.library == some "text.str" do throw (t.error "PRIVATE: 请用 std.text.str 的 str.get")
            let [i] := rest | throw (t.error "ARITY: 需要一个字节下标")
            let (kind,idx) ← scalar fs c i (some (.integer .usize))
            requireTy t (.integer .usize) kind
            return (dst,ops ++ idx ++ [.text op])
          if t.text == "array_repeat" then
            let #[.num _ n,init] := args | throw (t.error "ARRAY_LENGTH: 需要 array_repeat(正整数字面量, 初值)")
            let hint := expected.bind Ty.fixedArray?
            let (ty,ops) ← scalar fs c init (hint.map fun (k,_) => .integer k)
            let .integer k := ty | throw (t.error "TYPE: Array 需要整数初值")
            let some w := ty.byteWidth? fs.target | throw (t.error "LAYOUT: 未知元素宽度")
            unless n > 0 && (fs.target.range .usize).fits (n * w) do
              throw (t.error "ARRAY_LENGTH: 数组大小必须为正且不超出 usize")
            return (.fixedArray k n.toNat,ops ++ [.storage (.arrayRepeat n.toNat w)])
          if ["array_get","array_set","array_len"].contains t.text then
            let a :: rest := args.toList | throw (t.error "ARITY: 缺少数组")
            let (ty,load) ← scalar fs c a
            let .fixedArray k n := ty | throw (t.error "TYPE: 需要定长数组")
            if t.text == "array_len" then
              unless rest.isEmpty do throw (t.error "ARITY: array_len 只接受一个数组")
              return (.integer .usize,load ++ [.drop,.push n])
            let i :: rest := rest | throw (t.error "ARITY: 缺少下标")
            let (index,atOps) ← scalar fs c i (some (.integer .usize))
            requireTy t (.integer .usize) index
            if t.text == "array_get" then
              unless rest.isEmpty do throw (t.error "ARITY: array_get 只接受数组和下标")
              let signed := (fs.target.range k).lo < 0
              return (.integer k,load ++ atOps ++ [.storage (.arrayGet signed)])
            let [item] := rest | throw (t.error "ARITY: array_set 需要数组、下标和新元素")
            let (actual,write) ← scalar fs c item (some (.integer k))
            requireTy t (.integer k) actual
            return (ty,load ++ atOps ++ write ++ [.storage .arraySet])
          if ["value_size","value_align"].contains t.text then
            let [.var x] := args.toList | throw (t.error "TYPE: 需要已绑定的值")
            let b ← c.lookup x
            if let .fixedArray k n := b.ty then
              let some w := (Ty.integer k).byteWidth? fs.target | throw (x.error "LAYOUT: 未知元素宽度")
              return (.integer .usize,[.push (if t.text == "value_size" then n * w else w)])
            if let .named name := b.ty then
              if let some d := fs.record? name then
                if d.copyable && d.fields.any (·.2.fixedArray?.isSome) then
                  let l ← Foreign.valueLayout fs d
                  return (.integer .usize,[.push (if t.text == "value_size" then l.size else l.alignment)])
            let l ← cellLayout fs x b.ty
            return (.integer .usize,[.push (if t.text == "value_size" then l.size else l.alignment)])
          if t.text == "valid_layout" then
            let [size,alignment] := args.toList | throw (t.error "ARITY: 需要大小和对齐")
            return (.bool,(← layoutArgs fs c t size alignment) ++ [.storage .valid])
          if ["buffer_size","buffer_align","buffer_byte"].contains t.text then
            let .var x :: rest := args.toList | throw (t.error "TYPE: 需要 Buffer 绑定")
            let b ← c.lookup x
            requireTy x .storage b.ty
            let read ← c.readOps x b
            if t.text == "buffer_byte" then
              let [index] := rest | throw (t.error "ARITY: 需要字节索引")
              let (ty,ops) ← scalar fs c index (some (.integer .usize))
              requireTy t (.integer .usize) ty
              return (.integer .u8,read ++ ops ++ [.storage .byte])
            unless rest.isEmpty do throw (t.error "ARITY: 只需要一个存储块")
            return (.integer .usize,read ++ [.storage (if t.text == "buffer_size" then .size else .alignment)])
          if t.text == "copy" then
            if let [.var x] := args.toList then
              throw (t.error s!"UNBOUND: 没有内置 copy，Copy 值可直接绑定，显式复制请用 clone({x.text})")
          if t.text == "as_overflow" then
            let [.var target, value] := args.toList
              | throw (t.error "ARITY: 需要 as_overflow(目标整数类型, 值)")
            let some k := IntKind.parse target.text | throw (target.error "TYPE: 需要目标整数类型")
            let (src,ops) ← scalar fs c value
            unless src.intKind?.isSome do throw (t.error "TYPE: 只能转换整数")
            return (.overflow k,ops ++ [.convert (fs.target.range k)])
          if t.text == "bit_not" then
            let [a] := args.toList | throw (t.error "ARITY: bit_not 需要一个实参")
            let (.integer k,ops) ← scalar fs c a expected | throw (t.error "TYPE: bit_not 需要整数")
            let r := fs.target.range k
            -- 在操作数的位宽上取反。掩码按该类型表示，实参只求值一次。
            let mask := if r.lo < 0 then -1 else r.hi
            return (.integer k,ops ++ [.push mask,.binary t .bitXor r])
          if let some op := Binary.parse t.text then
            let [a,b] := args.toList | throw (t.error s!"ARITY: {t.text} 需要两个实参")
            return ← lowerBinary fs c t op a b expected
      if let some f := directFn? fs c t then
        let (ops,inputs) ← arguments c t f args (fun x ty => scalar fs c x (some ty))
        if f.result.resource || inputs.any (·.1 == .taken) then
          throw (t.error "CALL: 移交所有权的调用请先单独绑定结果")
        let (_,code,_) ← invoke c t f ops inputs
        return (f.result,code)
      -- 对返回的函数继续调用时，先求值一次目标，再独立检查这一对括号。
      let (start,head,args) ← if t.text == "#apply" then do
          let some fnValue := args[0]? | throw (t.error "ARITY: 缺少调用目标")
          let (ty,ops) ← scalar fs c fnValue
          pure (ty,ops,args.extract 1 args.size)
        else do
          let (ty,ops) ← resolveValue fs c t
          pure (ty,ops,args)
      -- 捕获环境与调用是两件事。fn () 没有显式实参，不能按扁平形参数提前执行。
      if let [.function n 0] := head then
        if let some f := fs.funcs.find? (·.name.text == n) then
          if f.captures > 0 && args.size == f.captures then
            let .arrow group ret := start | throw (t.error "TYPE: 缺少闭包环境")
            unless args.size == group.length do throw (t.error "ARITY: 闭包环境不完整")
            let mut bound := #[]
            for arg in args, want in group do
              let (actual, part) ← scalar fs c arg (some want)
              requireTy t want actual
              bound := bound ++ part.toArray
            return (ret,bound.toList ++ [.function n args.size])
      let mut ty := start
      let mut ops := head.toArray
      let mut i := 0
      repeat
        let .arrow group result := ty | throw (t.error "ARITY: 调用目标或参数数量不匹配")
        if group.length > args.size - i || (group.isEmpty && !args.isEmpty) then
          throw (t.error s!"ARITY: 此组须一次提供 {group.length} 个实参")
        for want in group do
          let (actual, part) ← scalar fs c args[i]! (some want)
          requireTy t want actual
          ops := ops ++ part.toArray
          i := i + 1
        ops := ops.push (.apply t group.length)
        ty := result
        if i == args.size then break
      return (ty,ops.toList)

  partial def lowerBinary (fs : Module) (c : Context) (t : Token) (op : Binary)
      (a b : Expr) (expected : Option Ty) : Check (Ty × List Op) := do
    let hint := match op, expected with
      | .addOverflow, some (.overflow k) => some (Ty.integer k)
      | .addOverflow, _ => none
      | _, _ => if op.comparison then none else expected
    -- 先从非字面量的一侧取类型。执行顺序始终是左、右、运算。
    let ((ta,left),(tb,right)) ←
      if hint.isNone && !(b matches .num ..) && literalArithmetic fs c a then do
        let r ← scalar fs c b none
        pure (← scalar fs c a (some r.1), r)
      else do
        let l ← scalar fs c a hint
        pure (l, ← scalar fs c b (some l.1))
    requireTy t ta tb
    if ta == .f64 then
      unless op.comparison || [.add,.sub,.mul,.div].contains op do
        throw (t.error "TYPE: f64 只支持四则运算与比较")
      return (if op.comparison then .bool else .f64,left ++ right ++ [.floating t (.binary op)])
    let (result,range) ← match ta with
      | .integer k =>
        let ty := if op.comparison then Ty.bool else if op == .addOverflow then .overflow k else ta
        pure (ty,fs.target.range k)
      | .bool =>
        unless op == .eq || op == .ne do throw (t.error "TYPE: 布尔值只支持相等比较")
        pure (.bool,IntRange.mk 0 1)
      | _ => throw (t.error "TYPE: 二元运算需要整数或布尔值")
    return (result, left ++ right ++ [.binary t op range])
  partial def layoutArgs (fs : Module) (c : Context) (t : Token)
      (size alignment : Expr) : Check (List Op) := do
    let (a,left) ← scalar fs c size (some (.integer .usize))
    let (b,right) ← scalar fs c alignment (some (.integer .usize))
    requireTy t (.integer .usize) a
    requireTy t (.integer .usize) b
    return left ++ right
end

def condition (fs : Module) (c : Context) (t : Token) (e : Expr) : Check (List Op) := do
  let (ty, ops) ← scalar fs c e
  requireTy t .bool ty
  return ops

end Accord
