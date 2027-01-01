import Accord.IR.Instructions

/-! 复合实参和会移交资源的子调用在对应的求值点生成绑定。
    保存它们之前已经求值的普通值，移交仍由普通语句的降级路径处理。 -/
namespace Accord.Temporaries

-- 中间标记只在展开和实参检查之间存在。读取保存值，借用冲突检查仍看原位置。
private def savedOp := "#savedArgument"

def saved (origin : Expr) (name : Token) : Expr :=
  .call {name with text := savedOp} #[origin,.var name]

def saved? : Expr → Option (Expr × Token)
  | .call k #[a,.var x] => if k.text == savedOp then some (a,x) else none
  | _ => none

def member (name : Token) (i : Nat) := {name with text := s!"{name.text}_{i}"}

structure Binding where
  name : Token
  ty : Option Ty
  rhs : Expr
  release : List Token
  deriving Inhabited

-- 右侧的绑定、移交和清理与右值一起留在短路分支内。
inductive Step where
  | bind (arg : Binding)
  | guarded (op dst : Token) (steps : Array Step) (rhs : Expr) (release : List Token)
  deriving Inhabited

def Step.name : Step → Token
  | .bind arg => arg.name
  | .guarded _ dst .. => dst

structure Plan where
  value : Expr
  steps : Array Step := #[]
  release : List Token := []
  -- 只沿同类型的算术运算传播，给会被提前绑定的字面量表达式提供位宽。
  numeric : Option Ty := none
  deriving Inhabited

structure Context where
  target : String → Option (Func × Nat)
  record : String → Option RecordDef
  compound : Ty → Bool
  bound : String → Bool
  takes : String → Bool

variable {M : Type → Type} [Monad M]

private def save (fresh : Token → M Token) (p : Plan) (site : Token) (ty : Option Ty)
    (borrow := false) (keepSource := false) : M Plan := do
  let name ← fresh site
  return {
    value := if keepSource then saved p.value name else .var name
    steps := p.steps.push (.bind ⟨name,ty,p.value,p.release⟩)
    release := if borrow then [name] else []
    numeric := ty.filter (· matches .integer .. | .f64) }

-- 字面量组合仍由所在表达式决定整数位宽。局部值、读取和实际函数调用要先求值。
private partial def literals (c : Context) : Expr → Bool
  | .num .. => true
  | .binary _ a b => literals c a && literals c b
  | .call k xs => !xs.isEmpty && !c.bound k.text && (c.target k.text).isNone &&
      (c.record k.text).isNone && xs.all (literals c)
  | _ => false

private def earlier (c : Context) (fresh : Token → M Token) (p : Plan) (site : Token)
    (ty : Option Ty) (intent : Intent) (formal := false) : M Plan := do
  if intent == .writeback || ty.any (·.resource) then return p
  -- 函数名可以直接传递，返回函数的调用本身仍可能写回。
  if ty.any (· matches .arrow ..) && !(p.value matches .call ..) then return p
  match p.value with
  | .var x =>
    if p.steps.back?.any (·.name.text == x.text) then return p
  | .read .. | .call .. | .binary .. | .field .. => pure ()
  | _ => return p
  if ty.isNone && literals c p.value then return p
  let preserve := formal && (p.value matches .var .. | .field ..) &&
    (intent == .readOnly || ty.any c.compound)
  if ty.any c.compound && !preserve then return p
  save fresh p site ty (keepSource := preserve)

-- 原语有些实参表示位置或类型名，不能给它们制造新的绑定。
private def fixedOperand (k : String) (i : Nat) : Bool :=
  (i == 0 && (["replace","#exchange","as_overflow","init_buffer","#slice"].contains k ||
    k.startsWith "#element_")) || (i == 1 && k == "#element_relocate")

partial def plan (c : Context) (fresh : Token → M Token) (e : Expr) (nested := true) : M Plan := do
  match e with
  | .alloc k init =>
    let p ← plan c fresh init
    return {p with value := .alloc k p.value}
  | .binary k a b =>
    let left ← plan c fresh a
    let right ← plan c fresh b
    if k.shortCircuit then
      let name ← fresh k
      let init := left.steps.push (.bind ⟨name,some .bool,left.value,left.release⟩)
      return {value := .var name, steps := init.push (.guarded k name right.steps right.value right.release)}
    if left.steps.isEmpty && right.steps.isEmpty then return {value := e}
    let left ← if right.steps.isEmpty then pure left else earlier c fresh left k right.numeric .byValue
    let same := (Binary.parse k.text).any fun op => !op.comparison && op != .addOverflow
    return {
      value := .binary k left.value right.value
      steps := left.steps ++ right.steps
      numeric := if same then left.numeric <|> right.numeric else none }
  | .call k args =>
    let resolved := c.target k.text
    let target := resolved.map Prod.fst
    -- 标量表达式不返回更新后的资源表。完整调用若消耗实参或闭包环境，
    -- 先在当前位置绑定一次结果。构造闭包和部分应用都还没执行函数体。
    let transfer := nested && resolved.any fun (f,n) =>
      n + args.size == f.params.size && !(n == 0 && f.captures > 0 && args.size == f.captures) &&
      !f.result.resource && !c.compound f.result &&
      (c.takes f.name.text || f.params.any fun (x,ty) =>
        (ty.resource || c.compound ty) && f.intents.lookup x.text == some .byValue)
    unless transfer || args.any (· matches .call .. | .binary .. | .alloc ..) do
      return {value := e}
    let localName := c.bound k.text
    if !localName && target.isNone && (Binary.parse k.text).isSome && (c.record k.text).isNone then
      if let #[a,b] := args then
        let p ← plan c fresh (.binary k a b)
        return if p.steps.isEmpty then {value := e} else p
    let params := (resolved.map fun (f,n) => f.params.extract n f.params.size).getD #[]
    let fields := if localName || target.isSome then #[] else ((c.record k.text).map (·.fields)).getD #[]
    let mut parts := #[]
    let mut last := none
    let mut held := false
    for a in args, i in [:args.size] do
      let formal := params[i]?
      let intent := (formal.bind fun (x,_) => target.bind (·.intents.lookup x.text)).getD .byValue
      let ty := (formal <|> fields[i]?).map Prod.snd
      let fixed := !localName && target.isNone && fields.isEmpty && fixedOperand k.text i
      let mut p ← if intent == .writeback || fixed then pure {value := a} else plan c fresh a
      if let some (_,want) := formal then
        match a with
        | .call site _ | .alloc site _ =>
          -- 新建的独占值也需要一个可移交的位置。只对本次实际传值的实参建立它。
          let owned := want.resource && intent == .byValue && params.size == args.size
          if owned || (intent != .writeback && c.compound want && (a matches .call ..)) then
            p ← save fresh p site (some want) (intent == .readOnly)
            held := true
        | _ => pure ()
      if !p.steps.isEmpty then last := some i
      parts := parts.push (p,ty,intent,fixed)
    if last.isNone && !transfer then return {value := e}
    let boundary := last.getD 0
    let mut steps := #[]
    let mut values := #[]
    let mut release := []
    for (p,ty,intent,fixed) in parts, i in [:parts.size] do
      let p ← if i < boundary && !fixed then earlier c fresh p k ty intent (i < params.size) else pure p
      steps := steps ++ p.steps
      values := values.push p.value
      release := p.release ++ release
    let numeric := target.bind fun f =>
      if args.size == params.size && (f.result matches .integer .. | .f64) then some f.result else none
    let p : Plan := ⟨.call k values,steps,release,numeric⟩
    if nested && (held || transfer) then
      if let some f := target then
        if !c.compound f.result && !f.result.resource && args.size == params.size then
          return ← save fresh p k (some f.result)
    return p
  | _ => return {value := e}

end Accord.Temporaries
