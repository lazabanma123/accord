import Tests.Storage

namespace SHITalgebra.Owner.DeferredTests
open Deferred (Version)

-- 两次构造使用不同的内部所有者名。读的是新载荷，出口才生成两次 F。
def old : Version := ⟨0, .owned 1⟩
def current : Version := ⟨1, .owned 2⟩
def body : List Creation.Event := [.root 1 10 7 .value, .root 2 20 42 .value, .read 2]
def finish (fields : Bundle.Fields) := Deferred.compile {} body old current 1 fields
def observe (fields : Bundle.Fields) := do
  let (next, ops) ← finish fields
  let h ← SHITalgebra.run ops
  return (h.acc, h.data 10, h.epoch 10, h.data 20, h.epoch 20, next.env 9)

example : (finish []).map Prod.snd = some [.create 10 7, .create 20 42,
    .use (.slot 20) .read, .use (.slot 20) .free, .use (.slot 10) .free] := by rfl
example : observe [] = some (42, none, 1, none, 1, none) := by rfl
example : observe [(2,9)] = some (42, none, 1, some 42, 0, some 20) := by rfl
example : observe [(1,9)] = none := by rfl
example : (Deferred.compile {} body old current 0 []).isNone = true := by decide
-- 标签相同也不恢复旧名字。新旧载荷必须是两份责任。
example : (Deferred.compile {} body old {current with tag := 0} 0 [(1,9)]).isNone =
    true := by decide
example : (Deferred.compile {} body old {current with tag := 0} 0 [(2,9)]).isSome =
    true := by decide
example : (Deferred.compile {} body old ⟨1,.owned 1⟩ 1 []).isNone = true := by decide
example : (Deferred.compile {} [.root 1 10 7 .value, .root 2 10 42 .value] old current 1 []).isNone =
    true := by decide

-- 旧值包含分配器，当前值依赖它。可以一起清理，不能只返回子资源。
example : (Deferred.compile {} AggregateTests.seed old current 1 [(2,9)]).isNone = true := by decide
example : (Deferred.compile {} AggregateTests.seed old current 1 []).isSome = true := by decide
-- 旧值为完整资源子树，新值可无载荷。
example : (Deferred.compile {} AggregateTests.seed ⟨0,AggregateTests.packet⟩ ⟨1,.plain⟩ 1 []).map
    Prod.snd = some [.create 10 100, .create 20 42, .use (.slot 20) .free,
      .use (.slot 10) .free] := by rfl
example : (Deferred.compile {} AggregateTests.seed ⟨0,.plain⟩ ⟨1,AggregateTests.packet⟩ 1
    [(1,8),(2,9)]).isSome = true := by decide

-- 存储层对照。共享旧块 [8,13) 时新建载荷，借用结束后才回收旧块。
def stage (base : Nat) := do
  let (a, _) ← ArenaTests.executeArena ArenaTests.old
  let p : Storage.Proposal := ⟨.create 2 42 ⟨base,4,0⟩, a.store.memory⟩
  let mid ← Storage.PinnedTests.inspect a [p]
  let last ← Storage.Protection.check [] mid (.act ⟨.use (.slot 1) .free, mid.memory⟩)
  return (mid.slots, mid.table.refs 7, last.slots, last.table.refs 7)

example : stage 8 = none := by decide
example : stage 12 = none := by decide
example : stage 13 = some ([2,1], some 1, [2], none) := by rfl

end SHITalgebra.Owner.DeferredTests

namespace SHITalgebra.Owner.ReplacementTests
open Replacement

def site : Site := ⟨1,2,3⟩
def env := put Owner.empty 1 (some 10)
def heap : Heap :=
  { data := put (fun _ => none) 10 (some 7)
    refs := put (fun _ => none) 9 (some (10,0)) }
def code := Replacement.emit site {} [] env (project heap) 20 42
def raw := do
  let ops ← code
  let (_, trace) ← lower env ops
  return trace

example : code = some [.create 2 20 42, .move 1 3, .move 2 1, .free 3] := by rfl
example : raw = some [.create 20 42, .use (.slot 10) .free] := by rfl
-- 反例。若每个 move 目标都算作局部名，外层的 1 也会被清理。
example : block env (body site 20 42) =
    some (body site 20 42 ++ [.free 3, .free 1]) := by rfl

def observe (xs : List Nat) := do
  let (e,k) ← rounds site {} [] env heap (alternate 10 20 xs)
  return (e 1, e 2, e 3, k.data 10, k.data 20, k.epoch 10, k.epoch 20, k.lookup (.ref 9))

example : observe [] = some (some 10, none, none, some 7, none, 0, 0, some 10) := by rfl
example : observe [11] = some (some 20, none, none, none, some 11, 1, 0, none) := by rfl
-- 10 已经复用，旧别名 9 仍旧失效。
example : observe [11,22] = some (some 10, none, none, some 22, none, 1, 1, none) := by rfl
example : observe [11,22,33,44,55] = some (some 20, none, none, none, some 55, 3, 2, none) := by rfl

def borrowed (m : Borrow.Mode) := do
  let l ← Borrow.enter {} env m 1 4
  Replacement.emit site l [] env (project heap) 20 42

example : (Borrow.enter {} env .shared 1 4).isSome = true := by decide
example : (Borrow.enter {} env .excl 1 4).isSome = true := by decide
example : (borrowed .shared).isNone = true := by decide
example : (borrowed .excl).isNone = true := by decide
example : (Replacement.emit site {} [10] env (project heap) 20 42).isNone = true := by decide
example : (Replacement.emit site {} [20] env (project heap) 20 42).isNone = true := by decide
example : (Replacement.emit site {} [] env (project heap) 10 42).isNone = true := by decide
example : (Replacement.emit ⟨1,2,2⟩ {} [] env (project heap) 20 42).isNone = true := by decide
example : (Replacement.emit ⟨1,1,3⟩ {} [] env (project heap) 20 42).isNone = true := by decide
example : (Replacement.emit ⟨1,2,1⟩ {} [] env (project heap) 20 42).isNone = true := by decide
example : (Replacement.emit ⟨4,2,3⟩ {} [] env (project heap) 20 42).isNone = true := by decide

end SHITalgebra.Owner.ReplacementTests

namespace SHITalgebra.Owner.ReplaceTreeTests
open ReplaceTree

def emptyCell : Cell := ⟨{}, .variant 0 .plain⟩
-- 字段顺序和创建顺序相反。第二套的依赖还多一层。
def first : Plan := ⟨[⟨1,10,100,.allocator,none⟩, ⟨2,20,7,.value,some 1⟩],
  .variant 1 (.pair (.owned 2) (.owned 1))⟩
def second : Plan := ⟨[⟨3,30,200,.allocator,none⟩, ⟨4,40,80,.allocator,some 3⟩,
  ⟨5,50,42,.value,some 4⟩], .variant 2 (.pair (.owned 3) (.variant 1 (.pair (.owned 4) (.owned 5))))⟩
def clear : Plan := ⟨[], .variant 0 .plain⟩
def runPlans (ps : List Plan) := rounds {} emptyCell ps
def current : Cell := ((runPlans [first]).get (by decide)).1
def step (p : Plan) (g : Guard := {}) := ReplaceTree.compile g current p

example : (step second).map Prod.snd = some [.create 30 200, .create 40 80, .create 50 42,
    .use (.slot 20) .free, .use (.slot 10) .free] := by rfl
example : (runPlans [second, clear]).map Prod.snd = some [.create 30 200, .create 40 80,
    .create 50 42, .use (.slot 50) .free, .use (.slot 40) .free, .use (.slot 30) .free] := by rfl
example : (step {second with value := .pair (.owned 4) (.pair (.owned 3) (.owned 5))}).isSome =
    true := by decide
example : (step {second with value := .variant 1 second.value}).isSome = true := by decide
example : (step clear).isSome = true := by decide
example : (runPlans [clear,clear]).map Prod.snd = some [] := by rfl

-- 只改变新树根的分配来源。旧树的分配器不能出现在新树的祖先链上。
def dependent : Plan := {second with build :=
  [⟨3,30,200,.allocator,some 1⟩, ⟨4,40,80,.allocator,some 3⟩, ⟨5,50,42,.value,some 4⟩]}
example : (Creation.scan current.st (dependent.build.map Init.event)).isSome = true := by decide
example : (step dependent).isNone = true := by decide
example : (step ⟨[⟨3,30,7,.value,some 1⟩], .owned 3⟩).isNone = true := by decide
-- 另一份资源仍依赖着旧树的分配器，即便替换成空变体也要拒绝。
def withOutside := do
  let st ← Creation.scan current.st [.alloc 8 80 9 .value 1]
  ReplaceTree.compile {} {current with st} clear
example : withOutside.isNone = true := by decide

-- 外层分配器可以继续供两个版本分配，不能被当成临时名清掉。
def external := do
  let st ← Creation.scan {} [.root 9 90 100 .allocator]
  let (b, ops) ← rounds {} ⟨st,.plain⟩
    [⟨[⟨1,10,7,.value,some 9⟩], .owned 1⟩, ⟨[⟨2,20,8,.value,some 9⟩], .owned 2⟩]
  let h ← SHITalgebra.run (.create 90 100 :: ops)
  return (b.st.history.links, b.st.env 9, h.data 90, h.epoch 90, h.data 10, h.data 20)
example : external = some ([(20,90)], some 90, some 100, 0, none, some 8) := by rfl

-- 漏字段、重复字段、冒领旧名、覆盖仍活的槽、借用和保护。
example : (step {second with value := .owned 3}).isNone = true := by decide
example : (step ⟨[⟨3,30,7,.value,none⟩], .pair (.owned 3) (.owned 3)⟩).isNone = true := by decide
example : (step ⟨[], .owned 1⟩).isNone = true := by decide
example : (step ⟨[⟨3,20,7,.value,none⟩], .owned 3⟩).isNone = true := by decide
example : (step first).isNone = true := by decide
example : (step second {active := [20]}).isNone = true := by decide
example : (step second {active := [40]}).isNone = true := by decide
example : (step second {loans := Borrow.Loans.extend {} 2 7 .shared}).isNone = true := by decide
example : (step second {loans := Borrow.Loans.extend {} 1 7 .excl}).isNone = true := by decide

def observe (ps : List Plan) := do
  let (b, code) ← runPlans ps
  let h ← SHITalgebra.run code
  return (b.st.history.created, b.st.history.links, h.data 20, h.data 50,
    h.epoch 10, h.epoch 20, h.epoch 30, h.epoch 40, h.epoch 50)
example : observe [first,second,first] = some ([10,20], [(20,10)], some 7, none, 1,1,1,1,1) := by rfl
example : observe [first,second,first,clear] = some ([], [], none, none, 2,2,1,1,1) := by rfl

def cycleCode : List Op := [.create 30 200, .create 40 80, .create 50 42,
  .use (.slot 20) .free, .use (.slot 10) .free, .create 10 100, .create 20 7,
  .use (.slot 50) .free, .use (.slot 40) .free, .use (.slot 30) .free]
def again := (rounds {} current [second, first]).get (by decide)

private theorem restored : again.1 = current := by
  apply (Cell.mk.injEq ..).mpr
  refine ⟨?_, rfl⟩
  apply (Creation.State.mk.injEq ..).mpr
  refine ⟨?_, ?_, rfl⟩
  · funext x
    let base := put (put Owner.empty 1 (some 10)) 2 (some 20)
    change put (put (put (put (put (put (put (put (put (put base 3 (some 30)) 4
      (some 40)) 5 (some 50)) 2 none) 1 none) 1 (some 10)) 2 (some 20)) 5 none) 4 none) 3 none x
      = base x
    simp [put, base, Owner.empty]
    grind
  · apply (Table.mk.injEq ..).mpr
    refine ⟨?_, rfl⟩
    funext s
    let base := put (put (fun _ => false) 10 true) 20 true
    change put (put (put (put (put (put (put (put (put (put base 30 true) 40 true) 50 true)
      20 false) 10 false) 10 true) 20 true) 50 false) 40 false) 30 false s = base s
    simp [put, base]
    grind

theorem alternating (n : Nat) : rounds {} current (List.replicate n [second,first]).flatten =
    some (current, (List.replicate n cycleCode).flatten) := by
  apply repeatable
  exact (show rounds {} current [second,first] = some (again.1,cycleCode) from rfl).trans
    (by rw [restored])

-- 真正从空堆执行。两棵树往返任意轮，最后换回空变体，全堆无活槽。
def program (n : Nat) : List Op :=
  [.create 10 100, .create 20 7] ++ ((List.replicate n cycleCode).flatten ++
    [.use (.slot 20) .free, .use (.slot 10) .free])

theorem alternating_heap (n : Nat) :
    ∃ h, SHITalgebra.run (program n) = some h ∧ NoFuture h ∧ ∀ s, h.data s = none := by
  have wf : NoFuture {} := by intro a s gen found; cases found
  have start : ReplaceTree.compile {} emptyCell first =
      some (current, [.create 10 100, .create 20 7]) := by rfl
  obtain ⟨_, ready, outer, ok, h, init, proj, safe, _⟩ :=
    ReplaceTree.sound Creation.start_ok wf rfl start
  obtain ⟨_, _, valid, k, ran, same, good⟩ :=
    rounds_sound ok ready safe proj (alternating n)
  let last := ((step clear).get (by decide)).1
  have close : ReplaceTree.compile {} current clear =
      some (last, [.use (.slot 20) .free, .use (.slot 10) .free]) := by rfl
  obtain ⟨shape, _, frame, final, heap, done, agrees, clean, _⟩ :=
    ReplaceTree.sound valid good same close
  refine ⟨heap, ?_, clean, ?_⟩
  · unfold SHITalgebra.run program
    rw [execute_append, init]
    change execute Heap.step h (_ ++ _) = _
    rw [execute_append, ran]
    exact done
  · intro s
    cases data : heap.data s with
    | none => rfl
    | some val =>
      have alive : last.st.table.live s = true := by rw [← agrees]; simp [project, data]
      obtain ⟨x, bound⟩ := (final.owns.cover s).mp alive
      have out := congrFun (frame.trans outer) x
      simp [Cell.outside, shape, clear, Aggregate.leaves, bound, emptyCell, Owner.empty] at out

end SHITalgebra.Owner.ReplaceTreeTests

namespace SHITalgebra.Owner.ExportDepsTests
open ExportDeps

-- 私有 Arena 同时供应 input 和 output。错误路径只显式交接 input。
def streams : List Creation.Event := [.alloc 2 20 7 .value 1, .alloc 3 30 8 .value 1]
def body : List Creation.Event := .root 1 10 100 .allocator :: streams
def tree : Aggregate.Value := .pair (.owned 1) (.pair (.owned 2) (.owned 3))
def errInput : Request := {roots := [2], extra := [1], base := 100}
def early (q : Request) := ExportDeps.compile {} body tree q
def headOps : List Op := [.create 10 100, .create 20 7, .create 30 8]
def inspect (q : Request) := do
  let (next, ops) ← early q
  let h ← SHITalgebra.run ops
  return (next.env 101, next.env 102, next.env 103, next.history.links, h.data 30, h.epoch 30)

example : (early errInput).map Prod.snd = some (headOps ++ [.use (.slot 30) .free]) := by rfl
example : inspect errInput = some (some 10, some 20, none, [(20,10)], none, 1) := by rfl
-- 增加可用位置不应多带兄弟。两个子资源共享的父实例仅移交一次。
example : inspect {errInput with extra := [1,3]} = inspect errInput := by rfl
example : inspect {errInput with roots := [2,3]} =
    some (some 10, some 20, some 30, [(30,10),(20,10)], some 8, 0) := by rfl
example : (early {errInput with roots := [2,3]}).map Prod.snd = some headOps := by rfl
example : (early {errInput with roots := []}).map Prod.snd =
    some (headOps ++ Bundle.frees [30,20,10]) := by rfl

-- 调用者读回 input，按返回后的依赖图清理，两个作用域合计三个槽各清理一次。
def consume := do
  let (next, ops) ← early errInput
  let after ← Creation.scan next [.read 102]
  let (_, readOps) ← lower next.env [.read 102]
  let (last, tail) ← Creation.finish after [101,102] []
  let h ← SHITalgebra.run (ops ++ readOps ++ tail)
  return (last.history.created, h.acc, h.epoch 10, h.epoch 20, h.epoch 30, tail)
example : consume = some ([], 7, 1, 1, 1, Bundle.frees [20,10]) := by rfl

-- 同样的 input 由调用者的 Arena 分配，返回表示无需再为 Arena 保留位置。
def outer := do
  let st ← Creation.scan {} [.root 1 10 100 .allocator]
  let (next, ops) ← ExportDeps.compile st streams (.pair (.owned 2) (.owned 3))
    {errInput with extra := []}
  return (next.env 1, next.env 101, next.env 102, next.history.links, ops)
example : outer = some (some 10, none, some 20, [(20,10)],
    [.create 20 7, .create 30 8, .use (.slot 30) .free]) := by rfl

-- 多级分配器、移动改名、逆序字段布局。依赖按槽找回当前所有者。
def nested (extra : List Name) := do
  let (next, _) ← ExportDeps.compile {}
    [.root 1 10 100 .allocator, .alloc 4 40 50 .allocator 1, .alloc 2 20 7 .value 4, .move 1 5]
    (.pair (.owned 2) (.pair (.owned 5) (.owned 4))) {errInput with extra}
  return (next.env 101, next.env 105, next.env 104, next.env 102, next.history.links)
example : nested [4,5] = some (none, some 10, some 40, some 20, [(20,40),(40,10)]) := by rfl
example : nested [4,1] = none := by rfl
example : nested [5] = none := by rfl

-- 不支持隐藏依赖时拒绝。也不能忽略借用、保护或调用者重名。
example : (early {errInput with extra := []}).isNone = true := by decide
example : (early {errInput with roots := [2,2]}).isNone = true := by decide
example : (early {errInput with roots := [7]}).isNone = true := by decide
example : (early {errInput with base := 0}).isNone = true := by decide
example : (early {errInput with active := [10]}).isNone = true := by decide
example : (early {errInput with active := [30]}).isNone = true := by decide
example : (early {errInput with loans := Borrow.Loans.extend {} 1 8 .shared}).isNone =
    true := by decide
example : (early {errInput with loans := Borrow.Loans.extend {} 8 101 .excl}).isNone =
    true := by decide
example : (ExportDeps.compile {} body (.pair (.owned 1) (.owned 2)) errInput).isNone =
    true := by decide

-- 显式结果。只改变返回叶子，构造前缀和清理责任不变。
def explicitResult (roots : List Name) := inspect {errInput with roots, extra := []}
example : explicitResult [2] = none := by rfl
example : explicitResult [2,1] = some (some 10, some 20, none, [(20,10)], none, 1) := by rfl
example : explicitResult [2,3] = none := by rfl
example : explicitResult [2,3,1] =
    some (some 10, some 20, some 30, [(30,10),(20,10)], some 8, 0) := by rfl

end SHITalgebra.Owner.ExportDepsTests

namespace SHITalgebra.Owner.NestedResultTests
open NestedResult

-- 相同的槽 20 和初值 7。私有 Arena 为槽 10，调用者的 Arena 为槽 90。
def entry := Creation.scan {} [.root 9 90 100 .allocator]
def heap : Heap := { data := put (fun _ => none) 90 (some 100) }
def own : Dispatch.Arm := ⟨[.root 1 10 100 .allocator, .alloc 2 20 7 .value 1],
  .pair (.owned 2) (.owned 1)⟩
def ext : Dispatch.Arm := ⟨[.alloc 2 20 7 .value 9], .owned 2⟩
def source : Branches Dispatch.Arm := ⟨own, ext, DispatchTests.rich⟩
def plan (u : Policy) := entry >>= fun st => NestedResult.compile st source u

def keepBoth : Dispatch.Handler := ⟨.pair .bind .bind, [(2,12),(1,11)]⟩
def keepBuf : Dispatch.Handler := ⟨.bind, [(2,12)]⟩
def omitArena : Dispatch.Handler := ⟨.pair .bind .bind, [(2,12)]⟩
def handlers : Branches (Option Dispatch.Handler) := ⟨some keepBoth, some keepBuf, some {}⟩
def keep := Policy.unpack handlers

def cleanup (u : Policy) (tag : Tag) := (plan u).map (fun p => (exits p).get tag)
example : cleanup .ignore (.ok .owned) = some (Bundle.frees [20,10]) := by rfl
example : cleanup .ignore (.ok .external) = some (Bundle.frees [20]) := by rfl
example : cleanup .ignore .err = some (Bundle.frees [30]) := by rfl
example : cleanup keep (.ok .owned) = some [] := by rfl
example : cleanup keep (.ok .external) = some [] := by rfl
example : cleanup keep .err = some (Bundle.frees [30]) := by rfl

-- 任意一臂漏写就无法生成整份代码。显式忽略该臂则允许。
example : (plan (.unpack {handlers with owned := none})).isNone = true := by decide
example : (plan (.unpack {handlers with external := none})).isNone = true := by decide
example : (plan (.unpack {handlers with err := none})).isNone = true := by decide
example : cleanup (.unpack {handlers with owned := some {}}) (.ok .owned) =
    some (Bundle.frees [20,10]) := by rfl
-- 两个字段均可见，但只转交缓冲区。私有父槽没交接，不能静默补入。
example : (plan (.unpack {handlers with owned := some omitArena})).isNone = true := by decide
example : (plan (.unpack {handlers with owned := some ⟨.pair .bind .ignore, [(2,12)]⟩})).isNone =
    true := by decide
example : (plan (.unpack {handlers with external := some keepBoth})).isNone = true := by decide
-- 失败值持有的错误资源也能显式转交。
example : cleanup (.unpack {handlers with err := some DispatchTests.handleError}) .err =
    some [] := by rfl

def observe (u : Policy) (i : Inner) (success : Bool) := do
  let p ← plan u
  let result ← produce p i success heap
  let k ← consume (exits p) result
  let raw := consumePlain (exits p) (producePlain p i success (Untagged.strip heap))
  return (result.1, k.data 10, k.data 20, k.data 90, k.epoch 10, k.epoch 20, k.epoch 30,
    k.epoch 90, raw.data 20, raw.data 90)

example : observe .ignore .owned true =
    some (.ok .owned, none, none, some 100, 1,1,0,0, 0,100) := by rfl
example : observe .ignore .external true =
    some (.ok .external, none, none, some 100, 0,1,0,0, 0,100) := by rfl
example : observe keep .owned true =
    some (.ok .owned, some 100, some 7, some 100, 0,0,0,0, 7,100) := by rfl
example : observe keep .external true =
    some (.ok .external, none, some 7, some 100, 0,0,0,0, 7,100) := by rfl
example : observe keep .owned false =
    some (.err, none, none, some 100, 0,0,1,0, 0,100) := by rfl
example : observe keep .external false = observe keep .owned false := by rfl

-- 负对照。只篡改内层判别，外层仍为 Ok。
def wrong (real fake : Inner) := do
  let p ← plan .ignore
  let (_, built) ← produce p real true heap
  let k ← consume (exits p) (.ok fake, built)
  return (k.data 10, k.data 20)
example : wrong .owned .external = some (some 100, none) := by rfl
example : wrong .external .owned = none := by rfl

-- 检查时按成功臂得到调用者的名字表，执行时只按构造出的标签消费。
-- 两臂通过同一返回名读取槽 20。外层所有者 9 必须继续可用。
def caller (i : Inner) := do
  let st ← entry
  let p ← plan keep
  let a := (arms source i).ok
  let handler ← (keep.path i).get .ok
  let (next, _) ← Aggregate.compile st a.body (.variant 0 a.payload)
    (.variant 0 handler.pat) handler.fields
  let after ← Creation.scan next [.read 12]
  let (_, readOps) ← lower next.env [.read 12]
  let (final, tail) ← Creation.finish after (handler.fields.map Prod.snd) []
  let value ← produce p i true heap
  let k ← consume (exits p) value
  let last ← execute Heap.step k (readOps ++ tail)
  return (next.history.links, tail, last.acc, final.history.created, final.env 9,
    last.data 90, last.epoch 90)

example : caller .owned =
    some ([(20,10)], Bundle.frees [20,10], 7, [90], some 90, some 100, 0) := by rfl
example : caller .external =
    some ([(20,90)], Bundle.frees [20], 7, [90], some 90, some 100, 0) := by rfl

end SHITalgebra.Owner.NestedResultTests

namespace SHITalgebra.Owner.CandidateTests
open Bundle

-- 两条分支给同一个局部名 3 和槽 34 赋值，共用交接 3 → 6。
-- 槽 12、45 已在调用者作用域，出口没有转移它们的所有权。
def path (left : Bool) := do
  let st ← SameTagTests.entry
  let provider := if left then 1 else 2
  Creation.compile st [.alloc 3 34 7 .value provider] [(3,6)]

def inspect (left : Bool) := do
  let (st, code) ← path left
  return (code, st.history.links, st.env 1, st.env 2, st.env 6)

example : inspect true = some ([.create 34 7], [(34,12)], some 12, some 45, some 34) := by rfl
example : inspect false = some ([.create 34 7], [(34,45)], some 12, some 45, some 34) := by rfl
example : (path true).map (fun p => p.1.table) = (path false).map (fun p => p.1.table) := by rfl

-- 反例。单独看来自 12 的路径可以先释放 45，汇合后必须拒绝。
def order (slots : List Slot) := do
  let (a, _) ← path true
  let (b, _) ← path false
  let checkOne := fun links => (execute (release links) a.table (frees slots)).isSome
  return (checkOne a.history.links, checkOne b.history.links,
    checkOne (a.history.links ++ b.history.links))

example : order [45,34,12] = some (true,false,false) := by rfl
example : order [12,34,45] = some (false,true,false) := by rfl
example : order [34] = some (true,true,true) := by rfl
example : order [34,12,45] = some (true,true,true) := by rfl
example : order [34,45,12] = some (true,true,true) := by rfl

end SHITalgebra.Owner.CandidateTests

namespace SHITalgebra.Owner.ProviderTests
open Provider

def cfg : Config := fun p => ⟨if p = 12 then 100 else 200, 16⟩
def initial : Pool := fun p => Arena.start (cfg p)
def req (name : Name) : Request := ⟨3,34,7,name,4,4⟩

def build (name : Name) := do
  let st ← SameTagTests.entry
  let (m,pool,b) ← allocate cfg st initial (req name)
  let (next,ops) ← Creation.finish m [3] [(3,6)]
  return (next,pool,b,ops)

-- 调用者给分配器改名。缓冲区保存的是实例，释放时无需再查旧名。
def observe (name : Name) := do
  let (st,pool,b,ops) ← build name
  let moved ← Creation.scan st [.move name 7]
  let (next,tail) ← Creation.finish moved [6] []
  let last ← checkedRelease pool b
  return (ops, b.provider, b.block.base, moved.env name, moved.env 7, moved.env 3, moved.env 6,
    tail, next.history.links, (last 12).cursor, (last 45).cursor, (release last b).isSome)

example : observe 1 = some ([],12,100,none,some 12,none,some 34,
    Bundle.frees [34],[],4,0,false) := by rfl
example : observe 2 = some ([],45,200,none,some 45,none,some 34,
    Bundle.frees [34],[],0,4,false) := by rfl
example : (build 9).isSome = false := by rfl
example : (SameTagTests.entry >>= fun st =>
    allocate cfg st initial {req 1 with size := 0}).isSome = false := by rfl
example : (SameTagTests.entry >>= fun st =>
    allocate cfg st initial {req 1 with size := 17}).isSome = false := by rfl

def invalid (name other : Name) := do
  let (st,pool,b,_) ← build name
  let p ← st.env other
  return ((release pool {b with provider := p}).isSome,
    (checkedRelease pool {b with block := {b.block with size := 1}}).isSome,
    (Creation.finish st [name] []).isSome, (allocate cfg st pool (req other)).isSome)

example : invalid 1 2 = some (false,false,false,false) := by rfl
example : invalid 2 1 = some (false,false,false,false) := by rfl

-- 三次探测从同一个不可变状态分别出发。中间一项故意让旧句柄绕过块检查。
def reuse (name other : Name) := do
  let (st,pool,b,_) ← build name
  let (mid,_) ← Creation.finish st [6] []
  let out ← release pool b
  let (_,again,fresh) ← allocate cfg mid out (req other)
  return (fresh.provider, fresh.block.base, (checkedRelease again b).isSome,
    (release again b).isSome, (checkedRelease again fresh).isSome)

example : reuse 1 2 = some (45,200,false,false,true) := by rfl
example : reuse 1 1 = some (12,104,false,true,true) := by rfl

end SHITalgebra.Owner.ProviderTests

namespace SHITalgebra.Owner.DynamicTests
open SHITalgebra.Owner.Dynamic

-- 10 起保留给栈，1 和 2 是已在外层的分配器，3 在每轮重复使用。
def batches : List Request := [⟨34,7,1⟩,⟨35,7,2⟩,⟨36,7,1⟩]
def seed : Option Stack := SameTagTests.entry.map fun st => ⟨st,0⟩
def fill (rs : List Request) := seed >>= fun w => growAll 10 w 3 rs

def inspect (rs : List Request) := do
  let w ← fill rs
  let (v,item) ← pop 10 w 6
  let k ← clear 10 v
  return (w.depth,w.state.env 3,item,k.depth,k.state.env 6,
    k.state.history.created,k.state.history.links)

example : inspect [] = some (0,none,none,0,none,[12,45],[]) := by rfl
example : inspect batches = some (3,none,some 36,0,some 36,[12,45,36],[(36,12)]) := by rfl
example : (fill [⟨34,7,1⟩,⟨34,7,2⟩]).isSome = false := by rfl
example : (fill [⟨34,7,9⟩]).isSome = false := by rfl

def checkSources (allowed : List Slot) := do
  let w ← seed
  return batches.all (permitted 10 w.state.env allowed)

example : checkSources [12,45] = some true := by rfl
example : checkSources [12] = some false := by rfl

def misuse := do
  let w ← fill batches
  let (v,_) ← pop 10 w 6
  let u ← push 10 v 6
  return ((push 10 u 6).isSome,(push 10 u 1).isSome,(push 10 u 10).isSome,
    (pop 10 u 2).isSome,(pop 10 u 12).isSome,(pop 10 u 6).isSome)

example : misuse = some (false,false,false,false,false,true) := by rfl

-- 同一节点交给新名字。容器清空后，返回节点仍然需要分配器 12。
def escape := do
  let w ← fill batches
  let (v,_) ← pop 10 w 6
  let k ← clear 10 v
  let alone := Creation.finish k.state [1,6] [(6,7)]
  let (both,_) ← Creation.finish k.state [1,6] [(6,7),(1,8)]
  let (external,_) ← Creation.finish k.state [6] [(6,7)]
  return (alone.isSome,both.env 7,both.env 8,external.env 1,external.env 7,
    external.history.links)

example : escape = some (false,some 36,some 12,some 12,some 36,[(36,12)]) := by rfl

-- 从 Provider 模型分配，经过 push 和 pop，再用取回的名字生成 F。
def route (name : Name) := do
  let (st,pool,b,_) ← ProviderTests.build name
  let u ← push 10 ⟨st,0⟩ 6
  let (v,item) ← pop 10 u 7
  let (last,ops) ← Creation.finish v.state [7] []
  let out ← Provider.checkedRelease pool b
  return (item,v.state.env 6,v.state.env 7,b.provider,ops,last.history.links,
    (out b.provider).store.table.live b.slot)

example : route 1 = some (some 34,none,some 34,12,Bundle.frees [34],[],false) := by rfl
example : route 2 = some (some 34,none,some 34,45,Bundle.frees [34],[],false) := by rfl

end SHITalgebra.Owner.DynamicTests
