import Accord.IR.Lower.Values

/-! 块的资源入口、顺序、分支和出口。只有继续执行的路径参与移交汇合。 -/
namespace Accord
open SHITalgebra
open Owner.Creation (Event)

structure Block where
  code : Code
  falls : Bool
  warnings : Array String
  nextId : Nat
  exitState : CheckedState
  moves : Lower.Moves
  numbers : Std.HashSet Nat

instance : Inhabited Block := ⟨⟨.block [],true,#[],1,.start,[],{}⟩⟩

-- 编译时一起检查本地创建和跨调用接收，type_of 的独立快照不影响外层。
private partial def needsHeapRoot (receives : Stmt → Bool) (stmts : Array Stmt) : Bool :=
  stmts.any fun
    | .seal _ none .. | .attempt .. | .vacant .. => true
    | .bind _ _ (.alloc ..) | .assign _ (.alloc ..) | .ret _ (.alloc ..) => true
    | .bind _ _ (.call _ #[_,.alloc ..]) => true
    | .scope t body => t.text != "#type_of" && needsHeapRoot receives body
    | .loop _ _ body => needsHeapRoot receives body
    | .branch _ _ a b => needsHeapRoot receives a || needsHeapRoot receives b
    | stmt => receives stmt

-- 单独查询只报告本地分配需求，接收资源不要求额外的分配能力。
def usesHeap (stmts : Array Stmt) : Bool := needsHeapRoot (fun _ => false) stmts

namespace Lower

private def receivesHeap (fs : Module) : Stmt → Bool
  | .scatter .. => true
  | .bind _ _ (.call t _) | .discard _ (.call t _) | .assign _ (.call t _) =>
    fs.funcs.any fun f => f.name.text == t.text && f.result.resource
  | _ => false

-- 参数和临时结果都已分配名字。共享堆按声明顺序登记端口，独立堆显式创建根。
private def enterFrame (base : Context) (pos : Token) : Check (Context × Code) := do
  let root := Event.root 0 0 0 .allocator
  let mut c ← base.advance pos root
  if !c.externalHeap then return (c,.block [.push 0, .mem root.instr "heap"])
  let mut ports := #[Op.port root.instr]
  for mode in c.params, i in [:c.params.length] do
    if mode.heap then
      let (next,slot) ← c.receive pos (i+1)
      c := next
      ports := ports.push (.port (.create (i+1) slot 0))
  return (c,.block ports.toList)

-- 复合返回值按列接收。整值赋值 r = f(r) 时，仅恢复同语句刚移出的目标。
private def scatter (fs : Module) (c : Context) (t : Token) (args : Array Expr)
    (fields : List (Token × Ty)) (fill : List Token) : Check (Context × List Op) := do
  let f ← findFn fs t
  let (ops,inputs) ← arguments c t f args (fun arg ty => scalar fs c arg (some ty))
  for x in fill do discard (expectOwned c x)
  let (out,pre,_) ← invoke c t f ops inputs (some fields)
  let mut ctx := out
  let mut code := pre
  for x in fill do
    let some b := ctx.vars.find? (·.token.text == x.text) | throw (x.error "RESULT: 缺少目标")
    if (ctx.moved.lookup b.id).isSome then
      let (next,slot) ← ctx.receive x b.id
      ctx := {next with moved := next.moved.filter (·.1 != b.id)}
      code := code ++ [.vacant b.id slot]
  return (ctx,code)

-- match 的各臂各自接回同一组载荷。这里改变投影，不释放底层对象。
private def matchPorts (base : Context) (xs : List Token) (resume : Bool) :
    Check (Context × List Op) := do
  let mut c := base
  let mut ops := #[]
  for x in xs do
    if resume then
      let some b := c.vars.find? (·.token.text == x.text)
        | throw (x.error "MATCH: 缺少移交字段")
      unless (c.moved.lookup b.id).isSome do throw (x.error "MATCH: 重复接管")
      let (next,slot) ← c.receive x b.id
      c := {next with moved := next.moved.filter (·.1 != b.id)}
      ops := ops.push (.port (.create b.id slot 0))
    else
      let b ← expectOwner c x
      requireMovable c x b.id
      let some (out,[.free id]) := c.state.unwind [b.id]
        | throw (x.error "MATCH: 无法移交载荷")
      c := {c with state := out, moved := (id,x) :: c.moved}
      ops := ops.push (.port (.free id))
  return (c,ops.toList)

-- 同一外层绑定在各条继续路径上的去留必须一致。按编号比较，移交顺序可以不同。
private def joinBranches (c : Context) (t : Token) (a b : Block) : Check Context := do
  if a.falls && b.falls then
    for (left,right) in [(a.moves,b.moves),(b.moves,a.moves)] do
      if let some (id,_) := left.find? (fun (id,_) => (right.lookup id).isNone) then
        throw (t.error s!"SCOPE: 继续执行的分支对 {c.label id} 的移交不一致")
  let live := if a.falls then a else b
  -- 与投影选择同一张代表表。纯值的移交只需传出标记，原有槽位布局保持不变。
  let state := if live.moves.any (fun (id,_) => (c.state.env id).isSome) then live.exitState else c.state
  return {c with state, moved := live.moves ++ c.moved, nextId := b.nextId, numbers := b.numbers}

-- 退出点直接携带清理。没有正常出口的子块不再接入后段。
partial def lowerBlock (fs : Module) (result : Ty) (base : Context) (pos : Token)
    (stmts : Array Stmt) (parents : List ScopeFrame := []) (isLoop := false)
    (pending : Option (Token × Ty × Option Nat) := none) : Check Block := do
  let isRoot := parents.isEmpty
  let frames := ⟨base,isLoop⟩ :: parents
  let mut c := if isRoot then base else {base with scopeStart := base.nextId}
  let mut warnings := #[]
  let mut pieces : Array Code := #[]
  let mut falls := true
  if isRoot && (c.externalHeap || needsHeapRoot (receivesHeap fs) stmts) then
    let (entered,entry) ← enterFrame c pos
    c := entered
    pieces := pieces.push entry
  if let some (t,ty,parent) := pending then
    let (ctx,id) ← c.bind t ty
    let (next,slot) ← ctx.receive t id
    c := next
    let links := parent.toList.map fun a => Op.storage (.child id a)
    pieces := pieces.push (.block (.fresh id slot (c.label id) :: links))
  for stmt in stmts do
    if !falls then throw (pos.error "UNREACHABLE: 跳转后仍有语句")
    let before := c
    let op ← match stmt with
      | .seal dst storage ty fields => do
        let (out,ops) ← sealCell fs c dst storage ty fields
        c := out
        pure (.block ops)
      | .openCell src ty fields => do
        let (out,ops) ← openCell fs c src ty fields
        c := out
        pure (.block ops)
      | .scatter t args fields fill => do
        let (out,ops) ← scatter fs c t args fields fill
        c := out
        pure (.block ops)
      | .gather t fields => do
        let mut keep ← handback c t
        let mut ids := #[]
        for (x,ty) in fields do
          let b ← c.lookup x
          requireTy x ty b.ty
          if ty.resource then
            requireMovable c t b.id
            keep := b.id :: keep
          ids := ids.push (b.id,ty)
        let tail ← exitCode c t frames .returned keep
        falls := false
        pure (.seq (.block [.gather ids.toList,.push 0,.ret]) tail)
      | .unpack t .. | .cases t .. | .bindMatch {site := t, ..} .. =>
        throw (t.error "内部错误：复合语句尚未展开")
      | .mark x take => do
        let b ← c.lookup x
        if take then
          requireMovable c x b.id
          c := {c with moved := (b.id,x) :: c.moved}
        pure (.block [])
      | .vacant x ty => do
        let (bound,id) ← c.bind x ty
        if ty.resource then
          let (next,slot) ← bound.receive x id
          c := next
          pure (.block [.vacant id slot])
        else
          -- 未激活的普通值只随整包搬运，没有可访问的字段。
          c := bound
          pure (.block [.pack 0, .set id])
      | .inactive names => do
        let mut ids := #[]
        let mut checks := #[]
        for x in names do
          let b ← c.lookup x
          let path ← c.viewPath x
          if path.isEmpty then ids := ids.push b.id
          else
            checks := checks ++ #[Op.mem (.read b.id) b.label,
              .storage (.inspect b.id path .absent),.drop]
        unless ids.isEmpty do checks := checks.push (.inactive ids.toList)
        pure (.block checks.toList)
      | .ports xs resume => do
        let (out,ops) ← matchPorts c xs resume
        c := out
        pure (.block ops)
      | .discard t e => do
        let (out,ops) ← discardCall fs c t e
        c := out
        pure (.block ops)
      | .attempt t init x yes no => do
        let (ty,ops,parent) ← tryAllocation fs c t init
        checkLoanOps c t ops
        let a ← lowerBlock fs result c t yes frames false (some (x,ty,parent))
        let b ← lowerBlock fs result {c with nextId := a.nextId, numbers := a.numbers} t no frames
        warnings := warnings ++ a.warnings ++ b.warnings
        c ← joinBranches c t a b
        falls := a.falls || b.falls
        pure (.seq (.block ops) (.branch a.code (.seq (.block [.drop]) b.code)))
      | .bind t ann expr => do
        if pos.text == "#type_of" && t.text == "#query" then
          if let .var x := expr then
            if c.local? x then
              requireTy x (ann.getD .unit) (← c.lookup x).ty
              continue
        let (out,ops,warning) ← lowerBind fs c t ann expr
        c := out
        if let some w := warning then warnings := warnings.push w
        pure (.block ops)
      | .assign t e => do
        let (out,ops,warning) ← lowerAssign fs c t e
        c := out
        if let some w := warning then warnings := warnings.push w
        pure (.block ops)
      | .write t e => pure (.block (← lowerWrite fs c t e))
      | .ret t e => do
        let (out,code) ← lowerReturn fs c t e result frames
        c := out
        falls := false
        pure code
      | .jump t => do
        let dest := if t.text == "break" then Exit.stop else Exit.again
        let tail ← exitCode c t frames dest
        falls := false
        pure tail
      | .scope t body => do
        if t.text == "#type_of" then
          -- 在当前可见绑定的快照上核对表达式，丢弃全部指令和移交。
          let probe ← if (c.state.env 0).isSome then pure c else c.advance t (.root 0 0 0 .allocator)
          let _ ← lowerBlock fs result probe t body frames
          continue
        let b ← lowerBlock fs result c t body frames
        if t.text == "#exit" && b.falls then
          throw (t.error "RESULT: 失败分支必须 return、break 或 continue")
        warnings := warnings ++ b.warnings
        c := {c with state := b.exitState, moved := b.moves ++ c.moved,
                     nextId := b.nextId, numbers := b.numbers}
        falls := b.falls
        pure b.code
      | .branch t e yes no => do
        let test ← condition fs c t e
        checkLoanOps c t test
        let a ← lowerBlock fs result c t yes frames
        let b ← lowerBlock fs result {c with nextId := a.nextId, numbers := a.numbers} t no frames
        if t.text == "#inBounds" && b.falls then
          throw (t.error "BOUNDS: 借用的 else 分支必须 return、break 或 continue")
        warnings := warnings ++ a.warnings ++ b.warnings
        c ← joinBranches c t a b
        falls := a.falls || b.falls
        pure (.seq (.block test) (.branch a.code b.code))
      | .loop t e body => do
        let test ← condition fs c t e
        checkLoanOps c t test
        let b ← lowerBlock fs result c t body frames true
        warnings := warnings ++ b.warnings
        c := {c with nextId := b.nextId, numbers := b.numbers}
        pure (.loop test b.code)
    match stmt, op with
    | .bind t .., .block ops | .assign t .., .block ops | .write t .., .block ops
    | .seal t .., .block ops | .openCell t .., .block ops | .scatter t .., .block ops
    | .discard t .., .block ops => checkLoanOps before t ops
    | _,_ => pure ()
    pieces := pieces.push op
  if pos.text == "#type_of" then
    unless pieces.all (·.allOps (respects base.params base.readOnly)) do
      throw (pos.error "ACCESS: type_of 中的表达式超出形参权限")
    return ⟨.block [],true,#[],base.nextId,base.state,[],base.numbers⟩
  -- 内层块会回到外层继续执行。只有函数体的可达末尾隐含 return ()。
  if isRoot && falls && result == .unit then
    let (out,code) ← lowerReturn fs c pos .unit result frames
    c := out
    pieces := pieces.push code
    falls := false
  let (exitState,moves,tail) ← if falls then closeScopes c pos frames none
    else pure (c.state, [], pieces.back!)
  if !falls then pieces := pieces.pop
  let code := pieces.foldr (fun op rest => .seq op rest) tail
  return ⟨code,falls,warnings,c.nextId,exitState,moves,c.numbers⟩

end Lower

end Accord
