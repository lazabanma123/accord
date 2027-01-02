import Accord.IR.Plan
import Accord.IR.Boundary
import Accord.IR.TypedTask
import Accord.Backend.C11Bridge
import Accord.Optimization.C11Frames
import Accord.Optimization.C11Transfer
import Accord.Optimization.C11RecordRange
import Accord.Optimization.C11Counter
import Accord.Optimization.C11ResultSlot
import Accord.Backend.C11Callback
import Accord.Backend.C11Bytes

/-! 将检查后的过程树直接写成 C11。值栈只在生成阶段存在，名字一律用内部编号。 -/
namespace Accord.C11

private def header := r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline void ac_fail(const char *why) {
    fprintf(stderr, "%s\n", why);
#ifdef AC_WITH_TASKS
    fflush(stderr);
    _Exit(1);
#else
    exit(1);
#endif
}

/* Audit counters are optional and never participate in ownership decisions. */
#ifdef ACCORD_AUDIT
#if (defined(AC_WITH_TASKS) || defined(AC_WITH_HOST)) && defined(_MSC_VER)
#define AC_LOCAL __declspec(thread)
#elif defined(AC_WITH_TASKS) || defined(AC_WITH_HOST)
#define AC_LOCAL _Thread_local
#else
#define AC_LOCAL
#endif
static AC_LOCAL size_t ac_allocations, ac_releases;
#endif

"#

-- 辅助函数没有相互依赖。只发出生成物实际调用的函数。
private def helpers : List (String × String) := [
  ("ac_new", r#"static inline int64_t *ac_new(int64_t n) {
    int64_t *p = malloc(sizeof *p);
    if (!p) ac_fail("OOM");
    *p = n;
#ifdef ACCORD_AUDIT
    ++ac_allocations;
#endif
    return p;
}"#),
  ("ac_free", r#"static inline void ac_free(int64_t *p) {
#ifdef ACCORD_AUDIT
    if (!p) ac_fail("INVALID_FREE");
    ++ac_releases;
#endif
    free(p);
}"#),
  ("ac_check", r#"static inline int64_t ac_check(int64_t n, int64_t lo, int64_t hi) {
    if (n < lo || n > hi) ac_fail("OVERFLOW");
    return n;
}"#),
  ("ac_wrap", r#"static inline int64_t ac_wrap(int64_t n, int64_t lo, int64_t hi) {
    int64_t size = hi - lo + 1;
    int64_t diff = (n - lo) % size;
    return lo + (diff < 0 ? diff + size : diff);
}"#),
  ("ac_sat", r#"static inline int64_t ac_sat(int64_t n, int64_t lo, int64_t hi) {
    return n < lo ? lo : n > hi ? hi : n;
}"#),
  ("ac_div", r#"static inline int64_t ac_div(int64_t a, int64_t b, int64_t lo, int rem) {
    if (!b) ac_fail("DIV_ZERO");
    if (a == lo && b == -1) ac_fail("OVERFLOW");
    return rem ? a % b : a / b;
}"#),
  ("ac_mul_u32", r#"static inline int64_t ac_mul_u32(int64_t a, int64_t b) {
    if (b && a > 4294967295LL / b) ac_fail("OVERFLOW");
    return a * b;
}"#)
]

-- 在附加用户 C 源码之前收集生成物的内部标识符。函数作参数时也要保留，
-- 而 accord_host_ac_task_start 等外部符号不会引入同名的内部实现。
private def references (body : String) (seen : Std.HashSet String := {}) : Std.HashSet String := Id.run do
  let mut refs := seen
  for token in body.split (fun c : Char => !Parse.ident c) do
    if token.startsWith "ac_" then refs := refs.insert token.toString
  return refs

private def prelude (body : String) : String :=
  let refs := references body
  helpers.foldl (fun s (name,code) =>
    if refs.contains name then s ++ code ++ "\n\n" else s) header

-- 同一套过程与控制流生成器使用两种内部表示。只含小整数及其整槽的
-- 程序沿用 int64_t。需要复合值时，整个可达调用图换用一致的 ac_value ABI。
private inductive Problem where
  | general
  | invalid (message : String)

private inductive Item where
  | scalar (text : String) (number : Bool := false)
  | fnRef (id arity : Nat) (bound : List String)
  | pending (text cell : String)
  deriving Inhabited

-- 普通入口、布局视图和已证明范围的视图可以由同一过程同时生成。
private inductive Access where
  | ordinary | view | bounded
  deriving BEq, Inhabited

private def Access.name (idx : Nat) : Access → String
  | .ordinary => s!"ac_fn{idx}"
  | .view => s!"ac_view_fn{idx}"
  | .bounded => s!"ac_bound_fn{idx}"

private structure LoopSite where
  name : String
  variant : Access
  fallback : Bool

private structure State where
  general : Bool
  taskLibrary : Bool
  freestanding : Bool := false
  host : Option Module := none
  processLib : Option Module := none
  byteOps : List (String × ByteView.Action) := []
  usedProcess : Bool := false
  usedHost : Bool := false
  bindings : List C11Host.Binding := []
  thunks : List String := []
  stack : List Item := []
  refs : Array (Nat × Access) := #[]
  -- 当前调用点已证明稳定的视图，以及当前过程是否为只接收视图的内部特化。
  loopView : Option LoopSite := none
  counter : Option Counter.Fact := none
  recordPlan : Option (String × RecordRange.Plan) := none
  growth : Option (String × LoopGrowth.Plan) := none
  variant : Access := .ordinary
  adapters : List Nat := []
  decls : Array String := #[]
  locals : List Nat := []
  scratch : Nat := 0
  lines : Array String := #[]
  level : Nat := 1
  serial : Nat := 0

private abbrev Emit := StateT State (Except Problem)

private def fail {α} (msg : String) : Emit α := throw (.invalid msg)

private def requireGeneral : Emit Unit := do
  unless (← get).general do throw .general

private def checked {α} (x : Check α) : Emit α := do
  match x with
  | .ok a => return a
  | .error msg => fail msg

-- std.concurrency.task 由 Stdlib 单独解析并保留名字。用户声明的同名 mock 不能启动线程。
private inductive TaskOp where
  | shared | taken | result | wait
  deriving BEq

private def taskOp? (s : External) : Emit (Option TaskOp) := do
  unless (← get).taskLibrary && s.caps == ["Thread"] do return none
  match s.symbol, s.model, s.modes, s.depends, s.sync with
  | "spawn", "spawn", [.value,.shared], some 2, false => return some .shared
  | "spawn_owned", "spawn", [.value,.taken], none, false => return some .taken
  | "result", "result", [.taken], none, true => return some .result
  | "wait_task", "release", [.taken], none, true => return some .wait
  | _, _, _, _, _ => return none

private def bindHost (s : External) : Emit C11Host.Binding := do
  if s.sync || s.depends.isSome || s.model == "spawn" then fail "原生任务需要 std.concurrency.task 的平台契约"
  let st ← get
  -- 只绑定平台模块实际引入的声明。用户自写的同名 extern 不能接通进程 API。
  let builtin := st.processLib.any fun m => m.funcs.any fun f =>
    f.name.text == s.symbol && f.library == some "platform.process"
  let some m := (if builtin then st.processLib else st.host)
    | fail s!"外部调用 {s.symbol} 需要 --host FILE.c"
  requireGeneral
  let b ← checked (C11Host.binding m s)
  modify fun st => {st with
    usedProcess := st.usedProcess || builtin, usedHost := st.usedHost || !builtin
    bindings := b :: st.bindings}
  return b

private def valueType (general : Bool) := if general then "ac_value" else "int64_t"
private def cellType (general : Bool) := if general then "ac_cell" else "int64_t"

private def line (s : String) : Emit Unit := do
  let indent := String.ofList (List.replicate (4 * (← get).level) ' ')
  modify fun st => {st with lines := st.lines.push (indent ++ s)}

private def freshName : Emit String := do
  let id := (← get).serial
  modify fun st => {st with serial := id + 1}
  return s!"t{id}"

private def push (v : Item) : Emit Unit :=
  modify fun st => {st with stack := v :: st.stack}

private def pop : Emit Item := do
  let x :: xs := (← get).stack | fail "缺少操作数"
  modify fun st => {st with stack := xs}
  return x

private def arrayArgs (xs : List String) : String :=
  if xs.isEmpty then "0, NULL"
  else toString xs.length ++ ", (ac_value[]){" ++ String.intercalate ", " xs ++ "}"

-- 只有逃出静态调用位置的函数才构造捕获环境。已绑定的实参都是独立快照。
private def asValue : Item → Emit String
  | .scalar x _ => pure x
  | .pending .. => fail "分配请求未交接"
  | .fnRef i n bound => do
    requireGeneral
    if (← get).freestanding then fail "FREESTANDING: 函数值需要捕获环境"
    modify fun s => {s with adapters := i :: s.adapters}
    let fn := s!"ac_function(ac_adapter{i}, {n})"
    let name ← freshName
    if !bound.isEmpty && n == bound.length then
      -- ac_apply 会立即执行实参已满的函数。零参闭包仅在随后调用时执行。
      line s!"ac_value {name} = ac_record_new({n});"
      line s!"{name}.record->code = ac_adapter{i};"
      line s!"{name}.record->arity = {n};"
      for x in bound, j in [:n] do line s!"{name}.record->items[{j}] = {x};"
    else
      let value := if bound.isEmpty then fn else s!"ac_apply({fn}, {arrayArgs bound})"
      line s!"ac_value {name} = {value};"
    return name

private def value : Emit String := pop >>= asValue

private def takeArgs (n : Nat) : Emit (List String) := do
  let mut xs := []
  for _ in [:n] do xs := (← value) :: xs
  return xs

-- 在指令处固定读取与调用结果，避免 C 的实参求值顺序改变计算。
private def snapshot (expr : String) (number := false) : Emit Unit := do
  let name ← freshName
  line s!"{valueType (← get).general} {name} = {expr};"
  push (.scalar name number)

private def store (p : Procedure) (id : Nat) (heap : Bool) (expr : String) : Emit Unit := do
  let general := (← get).general
  let freestanding := (← get).freestanding
  let name := (if heap then "r" else "v") ++ toString id
  let managed := general && !freestanding && !heap && !p.numbers.ids.contains id
  if id > p.arity then
    let ty := if heap then cellType general ++ " *" else valueType general ++ " "
    -- Clang 在 -O0 下可能为结构体的 {0} 初始化引入外部 memset。
    let init := if !general || heap then ""
      else if freestanding then " = ac_num(0, 0)" else " = {0}"
    let decl := ty ++ name ++ init ++ ";"
    unless (← get).decls.contains decl do
      modify fun s => {s with
        decls := s.decls.push decl
        locals := if managed then id :: s.locals else s.locals}
  if managed then line s!"ac_drop({name});"
  let unused := if heap || managed then "" else s!" (void){name};"
  line s!"{name} = {expr};{unused}"

private def resolve (ps : Array Procedure) (name : String) (variant := Access.ordinary) : Emit Nat := do
  let some i := ps.findIdx? (·.name == name) | fail s!"未知过程 {name}"
  unless (← get).refs.contains (i, variant) do
    modify fun st => {st with refs := st.refs.push (i, variant)}
  return i

-- 每字节两个十六进制数字，确保嵌入 NUL、引号、换行及非 ASCII 不经过 C 源文件编码。
private def textLiteral (s : String) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut out := "ac_text(\""
  for byte in s.toUTF8.data do
    let n := byte.toNat
    out := (((out ++ "\\x").push hex[n/16]!).push hex[n%16]!)
  return out ++ s!"\", UINT64_C({s.utf8ByteSize}))"

private def literal (n : Int) := s!"({n}LL)"

private def intWidth (r : IntRange) : Emit Nat := do
  let size := (r.hi - r.lo + 1).toNat
  let width := size.log2
  unless 0 < width && width ≤ 64 && size == 2^width &&
      (r.lo == 0 || r.lo == -Int.ofNat (size / 2)) do fail "不支持的整数范围"
  return width

private def intFormat (r : IntRange) : Emit String := do
  return s!"{← intWidth r}, {if r.lo < 0 then 1 else 0}"

-- 只生成对应运算。i64 除法和取余先检查零及最小值，再做有符号运算。
private def integerExpr (safe : Bool) (op : Binary) (r : IntRange) (a b : String) : Emit String := do
  let width ← intWidth r
  let sign := if r.lo < 0 then 1 else 0
  let args := s!"{a}, {b}, {width}, {sign}"
  let flag := fun (x : String) => s!"ac_num({x}, 0)"
  let bits := fun (k : String) => s!"ac_int_wrap({a}.bits {k} {b}.bits, UINT64_C(1) << {width - 1}, {sign})"
  return match op with
    | .add => if safe then s!"ac_int_add({args}, AC_WRAP)" else s!"ac_int_add({args}, AC_ADD)"
    | .wrappingAdd => s!"ac_int_add({args}, AC_WRAP)"
    | .saturatingAdd => s!"ac_int_add({args}, AC_SAT)"
    | .addOverflow => s!"ac_int_add({args}, AC_OVERFLOW)"
    | .sub => if safe then bits "-" else s!"ac_int_sub({args})"
    | .mul => if safe then bits "*" else s!"ac_int_mul({args})"
    | .div | .mod =>
      let rem := if op matches .mod then 1 else 0
      if width == 64 && sign == 1 then s!"ac_i64_div({a}, {b}, {rem})"
      else s!"ac_int_div({a}, {b}, {width}, {rem})"
    | .eq => flag s!"ac_int_eq({a}, {b})"
    | .ne => flag s!"!ac_int_eq({a}, {b})"
    | .lt => flag s!"ac_int_lt({a}, {b})"
    | .le => flag s!"!ac_int_lt({b}, {a})"
    | .gt => flag s!"ac_int_lt({b}, {a})"
    | .ge => flag s!"!ac_int_lt({a}, {b})"
    | .shl => s!"ac_int_shift({args}, 1)"
    | .shr => s!"ac_int_shift({args}, 0)"
    | .bitAnd => bits "&"
    | .bitOr => bits "|"
    | .bitXor => bits "^"

private def floatExpr (safe : Bool) (op : Binary) (a b : String) : Emit String := do
  let operation := fun (k : String) => s!"ac_float_read({a}) {k} ac_float_read({b})"
  let store := if safe then "ac_float_unchecked" else "ac_float_result"
  let result := fun (k : String) => s!"{store}({operation k})"
  let test := fun (k : String) => s!"ac_num({operation k}, 0)"
  match op with
  | .div => return s!"ac_float_div({a}, {b})"
  | .add => return result "+"
  | .sub => return result "-"
  | .mul => return result "*"
  | .eq => return test "=="
  | .ne => return test "!="
  | .lt => return test "<"
  | .le => return test "<="
  | .gt => return test ">"
  | .ge => return test ">="
  | _ => fail "未知的浮点操作"

private def binary (safe : Bool) (op : Binary) (r : IntRange) : Emit Unit := do
  let b ← value
  let a ← value
  if (← get).general then
    return ← snapshot (← integerExpr safe op r a b) (!(op matches .addOverflow))
  if r.lo < -2147483648 || r.hi > 4294967295 then throw .general
  let lo := literal r.lo
  let hi := literal r.hi
  let add := s!"{a} + {b}, {lo}, {hi}"
  let code ← match op with
    | .add => pure s!"ac_check({add})"
    | .wrappingAdd => pure s!"ac_wrap({add})"
    | .saturatingAdd => pure s!"ac_sat({add})"
    | .sub => pure s!"ac_check({a} - {b}, {lo}, {hi})"
    | .mul => pure (if r.hi == 4294967295 then s!"ac_mul_u32({a}, {b})"
        else s!"ac_check({a} * {b}, {lo}, {hi})")
    | .div => pure s!"ac_div({a}, {b}, {lo}, 0)"
    | .mod => pure s!"ac_div({a}, {b}, {lo}, 1)"
    | .eq => pure s!"{a} == {b}"
    | .ne => pure s!"{a} != {b}"
    | .lt => pure s!"{a} < {b}"
    | .le => pure s!"{a} <= {b}"
    | .gt => pure s!"{a} > {b}"
    | .ge => pure s!"{a} >= {b}"
    | .addOverflow | .bitAnd | .bitOr | .bitXor | .shl | .shr => throw .general
  snapshot code

private def slot (id : Nat) (ty : Ty) : String :=
  if ty.resource then "(ac_slot){.r = r" ++ toString id ++ "}"
  else "(ac_slot){.v = ac_copy(v" ++ toString id ++ ")}"

-- 复合结果在当前指令内解包，后续调用可覆盖同一暂存区。每层递归各有一份。
private def scratch (n : Nat) : Emit String := do
  modify fun s => {s with scratch := max s.scratch (max 1 n)}
  return "ac_scratch"

private def unpack (p : Procedure) (name : String) (fields : List (Nat × Ty)) : Emit Unit := do
  for (id,ty) in fields, i in [:fields.length] do
    let member := if ty.resource then "r" else "v"
    store p id ty.resource s!"{name}[{i}].{member}"

-- 输出区由调用者提供。各出口的变量编号可以不同，布局必须一致。
private def bundle (p : Procedure) : Bool :=
  !p.code.allOps (fun op => !(op matches .gather ..))

private def indented (emit : Emit Unit) : Emit Unit := do
  modify fun s => {s with level := s.level + 1}
  emit
  modify fun s => {s with level := s.level - 1}

private def invoke (ps : Array Procedure) (p : Procedure) (t : Token)
    (args : List (Passing × Nat)) (dst : Option Nat) (outputs : Option (List (Nat × Ty))) :
    Emit Unit := do
  let view := (← get).loopView
  let variant := (view.map LoopSite.variant).getD .ordinary
  let i ← resolve ps t.text variant
  let target := ps[i]!
  unless target.modes == args.map Prod.fst && target.output.isSome == dst.isSome &&
      bundle target == outputs.isSome do fail (t.error "调用端口与声明不符")
  let mut vals ← takeArgs (args.countP (·.1 == .value))
  let mut actual := #[]
  for (mode,id) in args do
    let arg ← match mode with
      | .value => do
        let x :: xs := vals | fail "缺少按值实参"
        vals := xs
        pure x
      | .update => pure s!"&v{id}"
      | .owned => pure s!"&r{id}"
      | .shared | .taken => pure s!"r{id}"
    actual := actual.push (if actual.isEmpty then (view.map LoopSite.name).getD arg else arg)
  -- refine? 已保证守卫回退中的 shared 访问器以第 3 个实参为下标。
  -- 隔离慢调用对完整值的需求，避免热循环为传参反复写入空元数据。
  if view.any (·.fallback) && target.modes == [.shared, .value, .value] then
    actual := actual.modify 2 fun x => s!"ac_dense_index({x})"
  let name := variant.name i
  let call := fun xs => name ++ "(" ++ String.intercalate ", " xs ++ ")"
  if let some fields := outputs then
    requireGeneral
    unless target.code.allOps (ResultSlot.layoutOK fields) do fail (t.error "复合结果布局不一致")
    let receive := fun (out : String) => do
      line (call (actual.push out).toList ++ ";")
      unpack p out fields
    -- 把小结果的生存期限制到调用和解包。只有每条路径都写满时，旧槽内容才无关。
    if variant == .bounded && !fields.isEmpty && fields.length ≤ 4 &&
        fields.all (fun f => !f.2.resource) && ResultSlot.complete target.code then
      let out := (← freshName) ++ "_result"
      line "{"
      indented do
        line s!"ac_slot {out}[{fields.length}];"
        receive out
      line "}"
    else receive (← scratch fields.length)
  else if let some id := dst then store p id true (call actual.toList)
  else snapshot (call actual.toList) target.numbers.result

private def applyFn (ps : Array Procedure) (t : Token) (n : Nat) : Emit Unit := do
  let args ← takeArgs n
  match ← pop with
  | .fnRef i arity bound =>
    let all := bound ++ args
    if all.length < arity then push (.fnRef i arity all)
    else
      let target := ps[i]!
      unless all.length == arity && target.modes.all (· == .value) &&
          target.output.isNone && !bundle target do fail (t.error "普通函数调用与形参不匹配")
      snapshot (s!"ac_fn{i}(" ++ String.intercalate ", " all ++ ")") target.numbers.result
  | .scalar x _ =>
    requireGeneral
    if (← get).freestanding then fail "FREESTANDING: 只允许静态函数调用"
    snapshot s!"ac_apply({x}, {arrayArgs args})"
  | .pending .. => fail (t.error "不能调用分配请求")

-- 尝试分配先预留单元，再分流。成功臂的 fresh 接管，失败臂只丢弃初值。
private def attempt (pool : Option String) : Emit Unit := do
  requireGeneral
  let initial ← value
  let cell ← freshName
  let request := match pool with
    | some backing => s!"ac_reserve(&{backing}, {initial})"
    | none => "ac_try_cell()"
  line s!"ac_cell *{cell} = {request};"
  push (.pending initial cell)
  snapshot s!"ac_num({cell} != NULL, 0)"
  if let some backing := pool then push (.scalar backing)

private def denseRead (l : CellLayout) (fromPtr : String) : Emit String := do
  let ptr ← freshName
  line s!"const unsigned char *{ptr} = {fromPtr};"
  match l.elements with
  | .slots => fail "元素缺少紧凑布局"
  | .scalar signed =>
    return s!"ac_load_number({ptr}, {l.size}, {if signed then 1 else 0})"
  | .flat cols =>
    let mut args := #[]
    let mut signs := #["0"]
    for col in cols, i in [:cols.length] do
      let v ← freshName
      line s!"ac_value {v} = ac_load_number({ptr} + {col.offset}, {col.bytes}, {if col.signed then 1 else 0});"
      args := args.push v
      if col.signed then signs := signs.push s!"((unsigned){v}.neg << {i})"
    return s!"ac_inline_record({arrayArgs args.toList}, {String.intercalate " | " signs.toList})"

-- 路径在编译期展开。每次从仍受保护的根读取，不导出指针或分配子对象。
private def inspectSlot (root : Nat) (path : SlotPath) (result : SlotResult) : Emit Unit := do
  line s!"ac_drop({← value});"
  let mut cell := s!"r{root}"
  for (i,field) in path, pos in [:path.length] do
    let last := pos + 1 == path.length
    if last then
      if let .item l := result then
        let layout := s!"UINT64_C({l.size}), UINT64_C({l.alignment})"
        if l.elements matches .slots then
          return ← snapshot s!"ac_element({cell}, v{i}, {layout})"
        return ← snapshot (← denseRead l s!"ac_dense_at({cell}, v{i}, {layout})")
    let item ← freshName
    line s!"const ac_slot *{item} = ac_slot_at({cell}, v{i});"
    if let some j := field then
      line s!"{item} = ac_slot_at({item}->r, ac_num(UINT64_C({j}), 0));"
    if last && (result matches .field) then
      line s!"if ({item}->r) ac_fail(\"COPY\");"
      return ← snapshot s!"ac_copy({item}->v)"
    if last && (result matches .absent) then
      line s!"if ({item}->r) ac_fail(\"MATCH\");"
      return ← snapshot "ac_num(0, 0)" true
    cell := item ++ "->r"
  snapshot s!"ac_read({cell})"

private def storage (op : StorageOp) (immediateStore : Bool) : Emit Unit := do
  requireGeneral
  match op with
  | .inspect root path kind => inspectSlot root path kind
  | .arrayRepeat n w => snapshot s!"ac_array_repeat(UINT64_C({n}), {w}, {← value})"
  | .arrayGet signed =>
    let idx ← value
    snapshot s!"ac_array_get({← value}, {idx}, {if signed then 1 else 0})"
  | .arraySet =>
    let x ← value
    let idx ← value
    let update := s!"ac_array_set({← value}, {idx}, {x})"
    -- 三个实参均已固定。紧邻 set 时由 store 先释放目标旧值，
    -- 让 a = array_set a i x 在没有其他副本时直接更新。
    if immediateStore then push (.scalar update) else snapshot update
  | .valid | .request =>
    let align ← value
    let size ← value
    if op matches .valid then snapshot s!"ac_num(ac_valid({size}, {align}), 0)"
    else snapshot s!"ac_request({size}, {align})"
  | .reserve => attempt (some (← value))
  | .size => snapshot s!"ac_num(({← value}).bits, 0)"
  | .alignment => snapshot s!"ac_num(({← value}).alignment, 0)"
  | .byte =>
    let idx ← value
    snapshot s!"ac_byte({← value}, {idx})"
  | .initialize _ size alignment =>
    let x ← value
    snapshot s!"ac_initialize({← value}, {x}, UINT64_C({size}), UINT64_C({alignment}))"
  | .child x parent => line s!"if (!r{x} || !r{parent}) ac_fail(\"ARENA\");"
  -- 模型堆只能保存 Nat。原生单元直接保存已检查的不可变记录。
  | .packValue .. | .unpackValue .. => pure ()

-- The slot path owns resources and dynamic records. Plain scalar vectors use
-- constant offsets instead, retaining the checked stride even for packed fields.
private def denseStore (l : CellLayout) (toPtr : String) (id : Nat) : Emit Unit := do
  let ptr ← freshName
  line s!"unsigned char *{ptr} = {toPtr};"
  match l.elements with
  | .slots => fail "元素缺少紧凑布局"
  | .scalar _ =>
    line s!"ac_array_write({ptr}, {l.size}, v{id}.bits);"
  | .flat cols =>
    line s!"if (v{id}.small_count != {cols.length}) ac_fail(\"FIELD\");"
    for col in cols, member in ["bits", "alignment", "cursor", "fourth"] do
      line s!"ac_array_write({ptr} + {col.offset}, {col.bytes}, v{id}.{member});"

private def denseLoad (p : Procedure) (id : Nat) (l : CellLayout) (fromPtr : String) : Emit Unit := do
  store p id false (← denseRead l fromPtr)

private def elements (p : Procedure) (op : ElementOp) (l : CellLayout) : Emit Unit := do
  requireGeneral
  if l.loan then fail "LOAN: 独占槽位交接必须在同一个直线段中配对"
  let layout := s!"UINT64_C({l.size}), UINT64_C({l.alignment})"
  let variant := (← get).variant
  let atIndex := fun (x i : Nat) => match variant with
    | .bounded => s!"view.items + (size_t)v{i}.bits * UINT64_C({l.size})"
    | .view => s!"ac_dense_view_at(view, v{i}, UINT64_C({l.size}))"
    | .ordinary => s!"ac_dense_at(r{x}, v{i}, {layout})"
  unless l.elements matches .slots do
    match op with
    | .append x y _ => return ← denseStore l s!"ac_dense_push(r{x}, {layout})" y
    | .take x y _ _ => return ← denseLoad p y l s!"ac_dense_take(r{x}, {layout})"
    | .get x y i =>
      return ← denseLoad p y l (atIndex x i)
    | .set x i y =>
      return ← denseStore l (atIndex x i) y
    | .relocate .. | .swapLast .. => pure ()
  match op with
  | .append x y ty => line s!"ac_append(r{x}, {slot y ty}, {layout});"
  | .take x y ty _ =>
    let name ← freshName
    line s!"ac_slot {name} = ac_take(r{x}, {layout});"
    store p y ty.resource (name ++ (if ty.resource then ".r" else ".v"))
  | .get x y i => store p y false s!"ac_element(r{x}, v{i}, {layout})"
  | .set x i y => line s!"ac_set_element(r{x}, v{i}, ac_copy(v{y}), {layout});"
  | .swapLast x i => line s!"ac_swap_last(r{x}, v{i}, {layout});"
  | .relocate x y => line s!"ac_relocate(r{x}, r{y}, {layout});"

private def create (p : Procedure) (id : Nat) : Emit Unit := do
  match ← pop with
  | .pending initial cell => store p id true s!"ac_init_cell({cell}, {initial})"
  | item => store p id true s!"ac_new({← asValue item})"

-- 只合并标记为整格操作的连续交接。独占借用和按下标移出共用取出路径，普通 pop 不参与。
-- 检查每一次访问的块、布局和方向。不能跨语句或跨控制流边界。
private def loanPair (p : Procedure) (x : Nat) (rest : List Op) : Emit Bool := do
  let .elements first l :: .mem (.write a 0) _ :: .mem (.read b) _ ::
      .elements second other :: .mem (.write c 0) _ :: _ := rest | return false
  unless l.loan && other.loan && x == a && x == b && x == c &&
      l.size == other.size && l.alignment == other.alignment do return false
  requireGeneral
  let layout := s!"UINT64_C({l.size}), UINT64_C({l.alignment})"
  match first,second with
  | .swapLast u i,.take v y ty _ =>
    unless u == x && v == x && ty.resource do return false
    store p y true s!"ac_lend_slot(r{x}, v{i}, {layout})"
  | .append u y ty,.swapLast v i =>
    unless u == x && v == x && ty.resource do return false
    line s!"ac_return_slot(r{x}, v{i}, r{y}, {layout});"
  | _,_ => return false
  return true

private def ops (ps : Array Procedure) (p : Procedure) (xs : List Op) (exiting := false) : Emit Unit := do
  let general := (← get).general
  let managed := general && !(← get).freestanding
  let st ← get
  let xs := match st.growth, st.loopView with
    | some (_, plan), some ⟨_, .bounded, _⟩ => LoopGrowth.specialize plan xs
    | _, _ => xs
  let hints := match st.recordPlan, st.loopView with
    | some (_, plan), some ⟨_, .bounded, _⟩ => RecordRange.hints plan xs
    | _, _ => none
  let marks := match general, hints with
    | false, _ => #[]
    | true, some bits => bits
    | true, none => ValueRange.localMarks xs ((st.counter.map Counter.Fact.env).getD [])
  let mut rest := xs
  let mut skip := 0
  for op in xs, pos in [:xs.length] do
    rest := rest.drop 1
    if skip > 0 then
      skip := skip - 1
      continue
    match op with
    | .push n =>
      if general then
        if n < -(2^63) || n ≥ 2^64 then fail "整数字面量超出 64 位范围"
        push (.scalar s!"ac_num(UINT64_C({n % (2^64)}), {if n < 0 then 1 else 0})" true)
      else
        if n < -2147483648 || n > 4294967295 then throw .general
        push (.scalar (literal n))
    | .get x =>
      if managed then
        if Transfer.selfStore p x rest then
          -- 紧凑帧可能把相邻读写映到同一槽。栈不变，无需先增加再减少同一引用。
          skip := 1
        else if let .field i :: _ := rest then
          -- 两条指令之间没有写入。父值仍由局部槽持有，只需取得字段快照。
          snapshot s!"ac_copy(ac_peek(v{x}, {i}))"
          skip := 1
        else if p.numbers.ids.contains x then snapshot s!"v{x}" true
        else snapshot s!"ac_copy(v{x})"
      else snapshot s!"v{x}"
    | .set x => store p x false (← value)
    | .drop =>
      let item ← pop
      let x ← match item with
        | .pending initial _ => pure initial
        | _ => asValue item
      line (if managed then s!"ac_drop({x});" else s!"(void){x};")
    | .binary _ k r => binary (marks[pos]?.getD false) k r
    | .text op =>
      requireGeneral
      match op with
      | .literal s => snapshot (textLiteral s)
      | .length => snapshot s!"ac_num({← value}.bits, 0)" true
      | .byteAt =>
        let i ← value
        snapshot s!"ac_text_byte({← value}, {i})" true
    | .floating _ op =>
      requireGeneral
      let safe := marks[pos]?.getD false
      let b ← value
      match op with
      | .binary k => snapshot (← floatExpr safe k (← value) b) true
      | .ofInt => snapshot s!"ac_i64_to_f64({b})" true
      | .toInt =>
        if safe then snapshot s!"ac_i64_unchecked(ac_float_read({b}))" true
        else snapshot s!"ac_f64_to_i64({b})" true
      | .finite => snapshot s!"ac_f64_finite({b})" true
    | .function name count =>
      let i ← resolve ps name
      push (.fnRef i ps[i]!.arity (← takeArgs count))
    | .apply t n => applyFn ps t n
    | .invoke t args dst outputs _ => invoke ps p t args dst outputs
    | .ret =>
      let x ← value
      if p.output.isNone && !bundle p then line s!"answer = {x};"
      else if general then line s!"ac_drop({x});"
    | .port _ => pure () -- 仅是投影端口，调用已经完成了交接。
    | .mem (.create 0 ..) _ => discard value
    | .mem (.free 0) _ => pure ()
    | .mem (.create x ..) _ | .fresh x .. | .acquire x .. => create p x
    | .duplicate src x _ _ _ =>
      store p x true (if general then s!"ac_duplicate(r{src})" else s!"ac_new(*r{src})")
    | .mem (.move x y) _ => store p y true s!"r{x}"
    | .mem (.read x) _ =>
      if ← loanPair p x rest then
        skip := 5
      else if let some (k, layout) := BufferAccess.fuse x rest then
        -- get/set 只访问元素，不动缓冲区头部。保留读、写原有的失败顺序。
        requireGeneral
        if (← get).variant == .ordinary then line s!"if (!r{x}) ac_fail(\"RESOURCE\");"
        elements p k layout
        skip := 2
      else snapshot (if general then s!"ac_read(r{x})" else s!"*r{x}")
    | .mem (.write x _) _ =>
      let v ← value
      line (if general then s!"ac_write(r{x}, {v});" else s!"*r{x} = {v};")
    | .mem (.free x) _ => line s!"ac_free(r{x});"
    | .host spec (some id) =>
      if (← taskOp? spec) == some .wait then
        requireGeneral
        -- 清理计划的下一条 free 释放槽。未激活的枚举分量没有任务。
        line s!"if (r{id}) ac_drop(ac_task_wait(r{id}));"
      else
        let b ← bindHost spec
        line (← checked (C11Host.cleanup b spec id))
    | .host spec none => fail s!"未识别的外部调用位置 {spec.symbol}"
    | .worker t name =>
      requireGeneral
      let i ← resolve ps name
      let target := ps[i]!
      unless (← get).taskLibrary && target.modes == [.value] && target.arity == 1 &&
          target.output.isNone && !bundle target do fail (t.error "TASK: 需要 std.concurrency.task 的静态一元任务入口")
      -- 没有 with 的外部声明仍可能触及不安全的宿主状态。
      unless (Boundary.summarize ps name).trusted.isEmpty do
        fail (t.error s!"TASK_FFI: 工作函数 {name} 不能调用外部实现")
      push (.fnRef i 1 [])
    | .launch .. => fail "未绑定的任务启动操作"
    | .available => attempt none
    | .storage k => storage k (rest matches .set _ :: _)
    | .elements k layout => elements p k layout
    | .pack n =>
      requireGeneral
      let plain := n > 0 && n ≤ 4 && ((← get).stack.take n).all (· matches .scalar _ true)
      let args ← takeArgs n
      if plain then
        let signs := args.zipIdx.map fun (v,i) => s!"((unsigned){v}.neg << {i})"
        snapshot s!"ac_inline_record({arrayArgs args}, {String.intercalate " | " signs})"
      else snapshot s!"ac_pack({arrayArgs args})"
    | .field i =>
      requireGeneral
      snapshot s!"ac_field({← value}, {i})"
    | .convert r =>
      requireGeneral
      snapshot s!"ac_convert({← value}, {← intFormat r})"
    | .gather fields =>
      requireGeneral
      if managed && exiting && Transfer.finalFields rest then
        for w in (Transfer.schedule (Transfer.localValue p) fields).2, i in [:fields.length] do
          let (id,ty) := w.field
          if w.take then
            line (s!"result[{i}] = (ac_slot)" ++ "{.v = v" ++ toString id ++ "};")
            line (s!"v{id} = " ++ "(ac_value){0};")
          else line s!"result[{i}] = {slot id ty};"
      else
        for (id,ty) in fields, i in [:fields.length] do
          line s!"result[{i}] = {slot id ty};"
    | .vacant x _ =>
      requireGeneral
      store p x true "NULL"
    | .inactive ids =>
      requireGeneral
      for id in ids do line s!"if (r{id}) ac_fail(\"MATCH\");"
    | .seal root fields =>
      requireGeneral
      let items := String.intercalate ", " (fields.map (fun (id,ty) => slot id ty))
      let data := if fields.isEmpty then "NULL" else "(ac_slot[]){" ++ items ++ "}"
      line s!"ac_seal(r{root}, {data}, {fields.length});"
    | .openCell root fields _ =>
      requireGeneral
      let name ← scratch fields.length
      line s!"ac_open(r{root}, {name}, {fields.length});"
      unpack p name fields

private def boundary : Emit Unit := do
  unless (← get).stack.isEmpty do fail "控制流边界仍有未消费的操作数"

private def indent (emit : Emit Unit) : Emit Unit := indented do
  emit
  boundary

private def condition : Emit String := do
  let x ← value
  return if (← get).general then s!"({x}).bits" else x

-- 两版复用同一份已检查的循环体。入口条件已经求值，回退也不重复它。
private def scanLoop (ps : Array Procedure) (p : Procedure) (test : List Op)
    (site : LoopSite) (emitBody : Emit Unit) : Emit Unit := do
  let outer := (← get).loopView
  line "for (;;) {"
  indent do
    modify fun s => {s with loopView := some site}
    emitBody
    modify fun s => {s with loopView := outer}
    boundary
    ops ps p test
    line s!"if (!{← condition}) break;"
  line "}"

-- 非负起点使字面量上界成为最多轮数。短路保护零轮和空向量，预检不提前报错。
private def growthGuard (plan : LoopGrowth.Plan) : Emit (String × LoopGrowth.Plan) := do
  let flag := (← freshName) ++ "_growth"
  let k := plan.key
  let pass := s!"v{plan.pass}"
  let limit := s!"v{plan.scan.limit}"
  let args := s!"r{k.owner}, {limit}, v{plan.scan.length}, UINT64_C({k.stride}), " ++
    s!"UINT64_C({k.alignment}), UINT64_C({plan.budget.ceiling})"
  line (s!"const int {flag} = !{pass}.neg && {pass}.bits < UINT64_C({plan.budget.rounds}) && " ++
    s!"{limit}.bits && ac_dense_growth({args});")
  return (flag, plan)

private def recordGuard (plan : RecordRange.Plan) : Emit (String × RecordRange.Plan) := do
  let flag := (← freshName) ++ "_record"
  let k := plan.key
  let b := plan.pair.budget
  let extra := match plan.envelope with
    | none => "0, 0, 0"
    | some e => s!"{e.signedOffset}, {e.floatOffset}, {e.power}"
  let pass := s!"v{plan.pass}"
  let limit := s!"v{plan.scan.limit}"
  let args := s!"r{k.owner}, {limit}, v{plan.scan.length}, UINT64_C({k.stride}), " ++
    s!"UINT64_C({k.alignment}), UINT64_C({b.ceiling}), UINT64_C({b.amount}), " ++
    s!"{plan.a.offset}, {plan.b.offset}, {plan.b.bytes}, {extra}"
  line (s!"const int {flag} = !{pass}.neg && {pass}.bits < UINT64_C({b.rounds}) && " ++
    s!"{limit}.bits && ac_dense_pair({args});")
  return (flag, plan)

private def control (ps : Array Procedure) (p : Procedure) : Code → Emit Unit
  | .block xs => ops ps p xs
  | .seq (.block xs) b => do
    if (← get).variant == .bounded && LoopBound.lengthTest xs then
      push (.scalar "ac_num(0, 0)" true)
    else ops ps p xs (Transfer.exits b)
    control ps p b
  | .seq a b => do control ps p a; control ps p b
  | .branch a b => do
    line ("if (" ++ (← condition) ++ ") {")
    -- 两臂从同一个初值开始，独立消费请求。其他操作数不得跨过分流。
    let stack := (← get).stack
    unless stack.isEmpty || (stack matches [.pending ..]) do fail "分支处的操作数无效"
    indent (control ps p a)
    line "} else {"
    modify fun s => {s with stack}
    indent (control ps p b)
    line "}"
  | .loop test body => do
    boundary
    let st ← get
    -- 子循环替换而非继承入口界。比较指令自身不使用该界。
    let counter := if st.general && !st.freestanding then Counter.certify test body else none
    modify fun s => {s with counter}
    let key := if st.general && !st.freestanding then LoopView.certify ps test body else none
    if let some k := key then
      -- 先求值一次条件，首次成功后再准备。循环尾只为下一轮求值。
      ops ps p test
      line ("if (" ++ (← condition) ++ ") {")
      boundary
      indent do
        let tag ← freshName
        line s!"const ac_dense_view {tag}_view = ac_dense_prepare(r{k.owner}, UINT64_C({k.stride}), UINT64_C({k.alignment}));"
        let scan := fun kind fallback =>
          scanLoop ps p test ⟨tag ++ "_view", kind, fallback⟩ (control ps p body)
        if let some range := LoopBound.refine? ps test body then
          let args := s!"v{range.index}, v{range.limit}, v{range.length}"
          let guardFlag := st.growth.map Prod.fst <|> st.recordPlan.map Prod.fst
          let extra := (guardFlag.map (· ++ " && ")).getD ""
          line ("if (AC_DENSE_LIKELY(" ++ extra ++ "ac_dense_covers(" ++ tag ++ "_view, " ++ args ++ "))) {")
          indent (scan .bounded false)
          line "} else {"
          indent (scan .view true)
          line "}"
        else scan .view false
      line "}"
    else
      let plan := if st.general && !st.freestanding then LoopGrowth.certify ps test body else none
      let growth ← plan.mapM growthGuard
      let recordPlan ← if st.general && !st.freestanding && growth.isNone then
          (RecordRange.certify ps test body).mapM recordGuard else pure none
      line "for (;;) {"
      indent do
        ops ps p test
        line s!"if (!{← condition}) break;"
        boundary
        modify fun s => {s with growth, recordPlan}
        control ps p body
        modify fun s => {s with growth := st.growth, recordPlan := st.recordPlan}
      line "}"
    modify fun s => {s with counter := st.counter}
  | .exit .stop => line "break;"
  | .exit .again => line "continue;"
  | .exit .returned => do
    boundary
    line "goto ac_done;"

private def signature (p : Procedure) (idx : Nat) (general : Bool) (variant : Access) : String :=
  let v := valueType general
  let r := cellType general
  let args := p.modes.zipIdx.map fun (mode,i) =>
    let x := i + 1
    if variant != .ordinary && i == 0 then "ac_dense_view view" else match mode with
    | .value => s!"{v} v{x}"
    | .update => s!"{v} *out{x}"
    | .shared => s!"const {r} *r{x}"
    | .owned => s!"{r} **out{x}"
    | .taken => s!"{r} *r{x}"
  let args := if bundle p then args ++ ["ac_slot *result"] else args
  let result := if p.output.isSome then r ++ " *" else if bundle p then "void " else v ++ " "
  let name := variant.name idx
  result ++ name ++ "(" ++ (if args.isEmpty then "void" else String.intercalate ", " args) ++ ")"

-- 任务把按值快照与 taken 端口直接交给工作函数。shared 指针的依赖
-- 由任务借用检查保留到 join。工作函数只向独立任务槽提交一次结果。
private def startTask (ps : Array Procedure) (idx : Nat) (p : Procedure) (xs : List Op) :
    Emit Unit := do
  requireGeneral
  let [.invoke t args dst outputs _] := xs.filter (· matches .invoke ..)
    | fail "TASK: 缺少唯一的工作函数"
  let [.seal root fields] := xs.filter (· matches .seal ..)
    | fail "TASK: 缺少唯一的结果布局"
  let i ← resolve ps t.text
  let worker := ps[i]!
  unless (p.name == "#task.start:" ++ t.text || p.name == "#task.owned:" ++ t.text) &&
      p.output == some root && !bundle p && p.modes == worker.modes &&
      p.arity == worker.arity && p.modes == args.map Prod.fst &&
      worker.output.isSome == dst.isSome && bundle worker == outputs.isSome do
    fail "TASK: 任务端口与工作函数不匹配"
  if let some symbol := TypedTask.forbiddenHost? ps t.text (← get).processLib then
    fail (t.error s!"TASK_FFI: 工作函数 {t.text} 禁止调用 {symbol}")
  let tag := s!"ac_args{idx}"
  let thunk := s!"ac_work{idx}"
  let mut members := ["    struct ac_task head;"]
  let mut actual := #[]
  line s!"struct {tag} *ctx = malloc(sizeof *ctx);"
  line "if (!ctx) ac_fail(\"OOM\");"
  line ("ctx->head = (struct ac_task){.typed = " ++ thunk ++ "};")
  for mode in p.modes, j in [1:p.arity+1] do
    let ty ← match mode with
      | .value => pure "ac_value "
      | .shared => pure "const ac_cell *"
      | .taken => pure "ac_cell *"
      | _ => fail "TASK: 工作函数不能写回参数"
    let name := (if mode.heap then "r" else "v") ++ toString j
    members := members ++ [s!"    {ty}{name};"]
    actual := actual.push ("ctx->" ++ name)
    line s!"ctx->{name} = {name};"
  line "return ac_task_submit(&ctx->head, ac_new(ac_num(0, 0)));"
  let call := fun params => s!"ac_fn{i}(" ++ String.intercalate ", " params ++ ");"
  let submit ← if let some out := outputs then do
      -- 封包在同一帧内还要核对槽号，工作函数内部只比较列类型。
      unless out == fields && worker.code.allOps (ResultSlot.layoutOK fields) do
        fail "TASK: 复合结果布局不一致"
      pure (call (actual.push "fields").toList)
    else do
      let [(id,ty)] := fields | fail "TASK: 单结果布局不一致"
      unless ty.resource == dst.isSome && dst.all (· == id) do fail "TASK: 结果端口不匹配"
      pure ("fields[0]." ++ (if ty.resource then "r" else "v") ++ " = " ++ call actual.toList)
  let code := "struct " ++ tag ++ " {\n" ++ String.intercalate "\n" members ++ "\n};\n" ++
    s!"static void {thunk}(struct ac_task *job, ac_cell *out)" ++ " {\n" ++
    s!"    struct {tag} *ctx = (struct {tag} *)job;\n    (void)ctx;\n" ++
    s!"    ac_slot fields[{max 1 fields.length}]" ++ " = {0};\n    " ++ submit ++
    s!"\n    ac_seal(out, fields, {fields.length});\n" ++ "}"
  modify fun st => {st with thunks := [code]}

-- host 位于过程入口时，整个模拟体由真实调用代替。作用域清理仍在原位置执行。
private def procedure (ps : Array Procedure) (idx : Nat) (p : Procedure) : Emit Unit := do
  let mut plan := p.code
  if let .seq (.block (.host s none :: xs)) tail := p.code then
    if s.model == "#typedStart" || s.model == "#typedResult" then
      requireGeneral
      unless (← get).taskLibrary && s.symbol == p.name && s.caps == ["Thread"] do
        fail "TASK: 未绑定静态任务入口"
      if s.model == "#typedStart" then return ← startTask ps idx p xs
      unless p.name.startsWith "#task.result:" && p.modes == [.taken] && s.sync &&
          xs.any (· matches .openCell 1 _ _) do fail "TASK: 结果端口错误"
      -- 等待后由原来的 openCell、free 与返回计划移出结果。
      line "ac_drop(ac_task_wait(r1));"
      plan := .seq (.block xs) tail
  if let .seq (.block (.host s none :: _)) _ := plan then
    if let some op := (← get).byteOps.lookup s.symbol then
      requireGeneral
      unless p.name == s.symbol && p.modes == s.modes && p.output.isNone &&
          p.arity == s.modes.length do fail "BYTE_VIEW: 端口不匹配"
      for text in ByteView.body s.symbol op do line text
      return
    if let some op ← taskOp? s then
      requireGeneral
      unless p.name == s.symbol && p.modes == s.modes && p.arity == s.modes.length &&
          p.output.isSome == (op == .shared || op == .taken) do fail "任务端口不匹配"
      match op with
      | .shared => line "return ac_task_start(v1, r2, NULL);"
      | .taken => line "return ac_task_start(v1, r2, r2);"
      | .result =>
        line "ac_value answer = ac_task_wait(r1);"
        line "ac_free(r1);"
        line "return answer;"
      | .wait => fail "等待只能由清理计划触发"
      return
    let b ← bindHost s
    if s.callback then
      let (refs,thunk,body) ← checked (C11Host.callbackBody ps p idx b.sig b.name)
      modify fun st => {st with refs := refs.toArray.map (·, .ordinary), thunks := [thunk]}
      for text in body do line text
    else
      for text in ← checked (C11Host.callBody b s p) do line text
    return
  let general := (← get).general
  let view := (← get).variant != .ordinary
  for mode in p.modes, i in [1:p.arity+1] do
    if view && i == 1 then continue
    match mode with
    | .owned => line s!"{cellType general} *r{i} = *out{i};"
    | .update => line s!"{valueType general} v{i} = *out{i};"
    | .shared | .taken => line s!"(void)r{i};"
    | .value => line s!"(void)v{i};"
  if bundle p then
    requireGeneral
    line "(void)result;"
  else if p.output.isNone then line s!"{valueType general} answer;"
  let frame := if general then Frames.compact {p with code := plan} else {p with code := plan}
  control ps frame frame.code
  boundary
  -- 返回值已经保存，且每条路径已执行源码的清理。这里只归还写回参数、
  -- 释放内部值表示。局部变量在函数入口清零，提前返回也可以统一处理。
  line "ac_done:"
  for mode in p.modes, i in [1:p.arity+1] do
    if mode == .owned && !view then line s!"*out{i} = r{i};"
    if mode == .update then line s!"*out{i} = v{i};"
    if mode == .value && general && !(← get).freestanding && !p.numbers.ids.contains i then
      line s!"ac_drop(v{i});"
  for id in (← get).locals do line s!"ac_drop(v{id});"
  if let some id := p.output then line s!"return r{id};"
  else if bundle p then line "return;"
  else line "return answer;"

private def adapter (idx : Nat) (p : Procedure) : Except Problem String := do
  unless p.modes.all (· == .value) && p.output.isNone && !bundle p do
    throw (.invalid s!"{p.name}: 函数值不能携带资源端口")
  let args := String.intercalate ", " ((List.range p.arity).map fun i => s!"args[{i}]")
  return s!"static ac_value ac_adapter{idx}(ac_value *args)" ++ " {\n" ++
    s!"    (void)args;\n    return ac_fn{idx}({args});\n" ++ "}"

/- 各片段先列类型，再按依赖顺序定义 static inline 辅助函数。
   逆序选择实际调用的定义，保持单文件产物和严格的未使用函数诊断。 -/
private def runtime (body : String) (freestanding : Bool) : String := Id.run do
  let mut refs := references body
  let tasks := refs.contains "ac_task_start" || refs.contains "ac_task_wait" ||
    refs.contains "ac_task_submit"
  let platform := if tasks then [include_str "C11/Task.h", include_str "C11/Thread.h"] else []
  let floats := if ["ac_float_read","ac_float_div","ac_i64_to_f64","ac_f64_to_i64","ac_f64_finite"].any refs.contains
    then [include_str "C11/Float.h"] else []
  let views := if refs.contains "ac_dense_prepare" then [include_str "C11/DenseView.h"] else []
  let sources := if freestanding then
      [include_str "C11/Integer.h", include_str "C11/Freestanding.h"]
    else platform ++ views ++ [include_str "C11/Layout.h", include_str "C11/Cells.h",
      include_str "C11/Arrays.h"] ++ floats ++ [include_str "C11/Integer.h", include_str "C11/Value.h"]
  let mut result := body
  for source in sources do
    let parts := source.splitOn "static inline "
    for part in parts.tail.reverse do
      let name := ((part.takeWhile (· != '(')).toString.splitOn "ac_").getLast!
      if refs.contains ("ac_" ++ name) then
        refs := references part refs
        result := "static inline " ++ part ++ "\n" ++ result
    result := parts.head! ++ "\n" ++ result
  if freestanding then return result
  -- 只有实际使用任务的产物需付原子计数成本。串行写密集程序沿用原布局。
  let snapshots := tasks && refs.contains "ac_vector_value"
  result := "#define AC_VECTOR_VALUES " ++ (if snapshots then "1" else "0") ++ "\n" ++ result
  if tasks then return "#define AC_WITH_TASKS 1\n" ++ header ++ result
  return header ++ result

private def entry (id : Nat) (general process io : Bool) :=
  let call := if general then
    s!"    ac_value out = ac_fn{id}();\n" ++
    "    int64_t answer = out.neg ? -(int64_t)(0 - out.bits) : (int64_t)out.bits;\n" ++
    "    ac_drop(out);\n#ifdef ACCORD_AUDIT\n    if (ac_records) ac_fail(\"VALUE_LEAK\");\n#endif\n"
    else s!"    int64_t answer = ac_fn{id}();\n"
  let start := if io then "\nint main(int argc, char **argv) {\n    if (ac_process_init(argc, argv)) return 2;\n"
    else "\nint main(void) {\n"
  let finish := if io then "    if (ac_process_done() && !answer) answer = 2;\n" else ""
  let status := if process then "    return (int)answer;\n}\n" else r#"    if (printf("%lld\n", (long long)answer) < 0) ac_fail("IO");
    return 0;
}
"#
  -- 仅返回退出码的常量程序也保留审计模式所需的失败入口。
  let auditRef := if process then "    (void)ac_fail;\n" else ""
  start ++ auditRef ++ call ++ finish ++ r#"#ifdef ACCORD_AUDIT
    fprintf(stderr, "alloc=%zu free=%zu\n", ac_allocations, ac_releases);
    if (ac_allocations != ac_releases) ac_fail("LEAK");
#endif
"# ++ status

-- 只检查导出入口能到达的过程。port 是投影，不会申请或归还存储。
-- 允许整数运算生成 (结果, 溢出) 并取字段。一般记录、闭包、资源操作均不在此子集。
-- function/apply 可能在生成时静态消去，真正构造或应用闭包时由 asValue/applyFn 拒绝。
private def freestandingOp (byteOps : List (String × ByteView.Action)) : Op → Bool
  | .push .. | .get .. | .set .. | .binary .. | .convert .. | .field ..
  | .function .. | .apply .. | .invoke _ _ none none _ | .port .. | .drop | .ret => true
  | .host spec none => (byteOps.lookup spec.symbol).any (fun op => !(op matches .visit ..))
  | _ => false

private def generate (ps : Array Procedure) (roots : Array Nat) (general : Bool)
    (host : Option Module) (taskLibrary : Bool) (processLib : Option Module)
    (exports : Option String := none) (byteOps : List (String × ByteView.Action) := [])
    (byteDecls : List String := []) (freestanding := false) : Except Problem String := do
  let mut queue := roots.map (·, Access.ordinary)
  let mut io := false
  let mut externalHost := false
  let mut adapters := #[]
  let mut signatures := #[]
  let mut definitions := #[]
  let mut prototypes := byteDecls.toArray
  let mut layouts := []
  let mut thunks := #[]
  let mut i := 0
  while i < queue.size do
    let (idx, variant) := queue[i]!
    let p := ps[idx]!
    if freestanding && (p.output.isSome || p.modes.contains .taken ||
        !p.code.allOps (freestandingOp byteOps)) then
      throw (.invalid s!"{p.name}: FREESTANDING: 只支持整数、静态调用和同步 ByteView 借用")
    let state ← match (procedure ps idx p).run {general,host,taskLibrary,processLib,byteOps,freestanding,variant} with
      | .ok (_,s) => pure s
      | .error (.invalid msg) => throw (.invalid s!"{p.name}: {msg}")
      | .error .general => throw .general
    io := io || state.usedProcess
    externalHost := externalHost || state.usedHost
    let declaration := signature p idx general variant
    let sig := (if exports.isSome then "static " else "") ++ declaration
    for binding in state.bindings.reverse do
      layouts := binding.sig.layouts ++ layouts
      for proto in binding.declarations do
        unless prototypes.contains proto do prototypes := prototypes.push proto
    thunks := thunks ++ state.thunks.toArray
    -- 内部过程只在本翻译单元可见。定义继承前置声明的链接属性，
    -- 保留可执行程序的定义行，供已有的任务审计探针定位。
    signatures := signatures.push ("static " ++ declaration ++ ";")
    let mut decls := state.decls.map ("    " ++ ·)
    if state.scratch > 0 then decls := decls.push s!"    ac_slot ac_scratch[{state.scratch}];"
    definitions := definitions.push (sig ++ " {\n" ++ String.intercalate "\n" (decls ++ state.lines).toList ++ "\n}")
    for j in state.refs do
      unless queue.contains j do queue := queue.push j
    for j in state.adapters do
      unless adapters.contains j do adapters := adapters.push j
    i := i+1
  if let .error msg := C11Host.checkRecordNames layouts then throw (.invalid msg)
  let wrappers ← adapters.mapM fun j => adapter j ps[j]!
  if host.isSome && !externalHost then throw (.invalid "没有可达的外部调用，请移除 --host")
  -- 两个块类型独立可达。只有生成了对应的 C 声明才能引用该结构体。
  let readChunk := if prototypes.any (·.contains " accord_host_process_file_read(") then
    "#define AC_PROCESS_READ_CHUNK 1\n" else ""
  let writeChunk := if prototypes.any (·.contains " accord_host_process_file_write(") then
    "#define AC_PROCESS_CHUNK 1\n" else ""
  let platform := if io then readChunk ++ writeChunk ++ (include_str "C11/Process.h") ++ "\n" else ""
  let tail := exports.getD (entry roots[0]! general processLib.isSome io)
  let body := String.intercalate "\n" (prototypes ++ signatures).toList ++ "\n\n" ++
    String.intercalate "\n\n" (thunks ++ wrappers ++ definitions).toList ++ "\n" ++
    platform ++ tail
  if !general then return prelude body ++ body
  return (if prototypes.isEmpty || freestanding then "" else "#define AC_WITH_HOST 1\n") ++
    runtime body freestanding

/-- 库的多个已检查入口共用过程定义，只有导出包装在翻译单元外可见。 -/
def emitLibrary (ps : Array Procedure) (roots : Array Nat) (exports : String)
    (byteOps : List (String × ByteView.Action) := []) (byteDecls : List String := [])
    (host : Option Module := none) (taskLibrary : Bool := false)
    (freestanding := false) : Check String := do
  if freestanding && (host.isSome || taskLibrary) then
    throw "FREESTANDING: 不支持宿主或任务"
  if roots.isEmpty || roots.any (· >= ps.size) then throw "C11: 无效的导出入口"
  match generate ps roots true host taskLibrary none (some exports) byteOps byteDecls freestanding with
  | .ok code => return code
  | .error (.invalid msg) => throw ("C11: " ++ msg)
  | .error .general => throw "C11: 不支持的导出类型"

/-- 只从已经通过 checkSource 的入口沿静态调用边生成代码。先声明所有过程，支持递归。 -/
def emit (ps : Array Procedure) (host : Option Module := none) (libraries : List String := [])
    (processLib : Option Module := none) : Check String := do
  let some root := ps.findIdx? (·.name == "main") | throw "C11: 缺少 main"
  let taskLibrary := libraries.contains "concurrency.task"
  let result := match generate ps #[root] false host taskLibrary processLib with
    | .error .general => generate ps #[root] true host taskLibrary processLib
    | other => other
  match result with
  | .ok code => return code
  | .error (.invalid msg) => throw ("C11: " ++ msg)
  | .error .general => throw "C11: 不支持的值表示"

end Accord.C11
