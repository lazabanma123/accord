import Accord.Frontend.Surface

/-! 匿名函数按词法作用域提升为私有函数，复用已有的部分应用与写回机制。 -/

namespace Accord.Parse

private abbrev Signatures := Std.HashMap String (List Intent)
private abbrev CaptureM := StateM (Array (Token × Bool))

-- 路径只捕获根。第一次出现决定位置，后面的写入只提升权限。
private def noteCapture (bound : List String) (t : Token) (write := false) : CaptureM Unit := do
  let root := (t.text.splitOn ".").headD t.text
  if bound.contains root || root.startsWith "#" then return
  modify fun uses =>
    match uses.findIdx? (fun p => p.1.text == root) with
    | none => uses.push ({t with text := root}, write)
    | some i => if write then uses.modify i (fun p => (p.1, true)) else uses

private partial def captureExpr (calls : Signatures) (bound : List String) (e : Expr) : CaptureM Unit := do
  match e with
  | .var t | .clone t | .read t | .field t _ => noteCapture bound t
  | .alloc _ init => captureExpr calls bound init
  | .binary _ a b => captureExpr calls bound a; captureExpr calls bound b
  | .call t args =>
    -- (x).f() 的接收者已在实参中，f 不能捕获外层同名变量。
    -- 解析方法前不从同名普通函数猜测写回权限，特化后再读实际签名。
    unless t.postfixCall do noteCapture bound t
    let modes := if t.postfixCall || bound.contains t.text then [] else calls[t.text]?.getD []
    for a in args, i in [:args.size] do
      if modes[i]? == some .writeback then
        match a with
        | .var x | .field x _ => noteCapture bound x true
        | _ => pure ()
      captureExpr calls bound a
  | .num .. | .real .. | .bool .. | .str .. | .unit => pure ()

-- 每个子块继承入口处可见的名字，块内新增的绑定不影响其他路径。
private partial def captureBlock (calls : Signatures) (entry : List String) (body : Array Stmt) : CaptureM Unit := do
  let mut bound := entry
  for s in body do
    match s with
    | .bind x _ e | .bindMatch _ x _ e =>
      captureExpr calls bound e
      bound := x.text :: bound
    | .unpack _ xs src =>
      noteCapture bound src
      for x in xs do bound := x.text :: bound
    | .assign x e | .write x e | .propagate _ x e =>
      noteCapture bound x true
      captureExpr calls bound e
    | .ret _ e | .discard _ e => captureExpr calls bound e
    | .scope _ block => captureBlock calls bound block
    | .branch _ test yes no =>
      captureExpr calls bound test
      captureBlock calls bound yes
      captureBlock calls bound no
    | .loop _ test block =>
      captureExpr calls bound test
      captureBlock calls bound block
    | .attempt _ init x yes no =>
      captureExpr calls bound init
      captureBlock calls (x.text :: bound) yes
      captureBlock calls bound no
    | .cases _ src arms =>
      noteCapture bound src
      for (_, x, block) in arms do
        captureBlock calls (x.elim bound (fun t => t.text :: bound)) block
    | .jump .. | .seal .. | .openCell .. | .mark .. | .vacant .. | .ports ..
    | .inactive .. | .gather .. | .scatter .. => pure ()

private def captureNames (f : Func) (calls : Signatures := {}) : List (Token × Bool) :=
  let bound := (f.params.toList.drop f.captures).map (·.1.text)
  ((captureBlock calls bound f.body).run #[]).2.toList

-- 只提升定义处能看见的值。全局函数和构造器继续由模块系统解析。
def liftLambda (f : Func) (outer : List (String × Intent)) : Except String (Func × Expr) := do
  let mut params := #[]
  let mut modes := #[]
  let mut args := #[]
  let mut types := #[]
  for (x,written) in captureNames f do
    let some mode := outer.lookup x.text | continue
    if mode == .readOnly then
      throw (x.error "CAPTURE_REF: 匿名函数不能保存 ref 形参")
    let t := {x with text := s!"#capture{args.size}"}
    types := types.push t
    params := params.push (x,Ty.named t.text)
    modes := modes.push (x.text,if written then Intent.writeback else .byValue)
    args := args.push (Expr.var x)
  if args.isEmpty then return (f,.var f.name)
  let fnValue := {f with
    captures := args.size, inferred := types.toList,
    groups := params.toList :: f.groups, intents := modes.toList ++ f.intents}
  return (fnValue,.call f.name args)

-- 声明可以后置。名字解析结束后再看直接调用的 mut 形参。
-- 解析器按内层到外层提升，特化队列则处理外层时才登记内层。
-- 两种顺序都先解析内层写回，再处理捕获它的外层，原函数顺序不变。
def resolveCaptures (m : Module) : Module := Id.run do
  unless m.funcs.any (·.captures > 0) do return m
  let signature := fun (f : Func) => f.params.toList.map fun (x,_) =>
    (f.intents.lookup x.text).getD Intent.byValue
  let mut calls : Signatures := {}
  for f in m.funcs do calls := calls.insert f.name.text (signature f)
  let specialized := m.funcs.any fun f => f.captures > 0 && f.instantiatedAt.isSome
  let mut funcs := m.funcs
  for i in [:funcs.size] do
    let j := if specialized then funcs.size - 1 - i else i
    let f := funcs[j]!
    if f.captures > 0 then
      let uses := captureNames f calls
      let intents := f.intents.zipIdx.map fun ((name,mode),i) =>
        let write := i < f.captures && uses.any (fun (x,w) => w && x.text == name)
        (name,if write then Intent.writeback else mode)
      let f := {f with intents}
      calls := calls.insert f.name.text (signature f)
      funcs := funcs.set! j f
  return {m with funcs}

end Accord.Parse
