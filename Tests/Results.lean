import Tests.Replacement

namespace SHITalgebra.ConstructTests
open Owner Owner.Creation Owner.Construct

-- 第三个结果依赖第二项，第二项依赖第一项。最后一起移出。
def arena : Item := { src := 1, dst := 11, slot := 4, initial := 40, kind := .allocator }
def pool : Item :=
  { src := 2, dst := 12, slot := 5, initial := 50, kind := .allocator, provider := some 1 }
def data : Item := { src := 3, dst := 13, slot := 6, initial := 60, provider := some 2 }
def group := [arena, pool, data]
def accepted (xs : List Item) := (build {} [] xs).isSome

def observe (n : Nat) := do
  let (result, h) ← Construct.run {} group n {}
  let (ok, st) := match result with
    | .ok st => (true, st)
    | .error st => (false, st)
  return (ok, [st.env 11, st.env 12, st.env 13], [h.epoch 4, h.epoch 5, h.epoch 6])

example : accepted [] = true := by rfl
example : accepted [arena] = true := by rfl
example : accepted group = true := by rfl
example : observe 0 = some (false, [none, none, none], [0,0,0]) := by rfl
example : observe 1 = some (false, [none, none, none], [1,0,0]) := by rfl
example : observe 2 = some (false, [none, none, none], [1,1,0]) := by rfl
example : observe 3 = some (true, [some 4, some 5, some 6], [0,0,0]) := by rfl
example : observe 4 = observe 3 := by rfl
example : code (group.take 2) false =
    [.create 4 40, .create 5 50, .use (.slot 5) .free, .use (.slot 4) .free] := by rfl
example : accepted [pool, arena] = false := by rfl
example : accepted [{ arena with kind := .value }, pool] = false := by rfl
example : accepted [arena, { pool with slot := 4 }] = false := by rfl
example : accepted [arena, { pool with src := 1 }] = false := by rfl
example : accepted [arena, { pool with dst := 11 }] = false := by rfl
example : accepted [{ arena with dst := 1 }] = false := by rfl
example : (Construct.run {} [arena, data] 0 {}).isSome = false := by rfl


-- 调用者拥有 arena。错误出口和正常出口都可以继续使用它。
def caller (n : Nat) := do
  let st ← scan {} [arena.event]
  let h ← Heap.step {} (.create 4 40)
  let (result, k) ← Construct.run st [pool, data] n h
  let last := match result with
    | .ok last | .error last => last
  let _ ← Creation.step last (.read 1)
  return (last.history, k.data 4, k.epoch 4, k.epoch 5, k.epoch 6)

example : caller 1 = some (⟨[4], [], [4]⟩, some 40, 0, 1, 0) := by rfl
example : caller 2 = some (⟨[4,5,6], [(6,5),(5,4)], [5,4]⟩, some 40, 0, 0, 0) := by rfl
example : (do
    let st ← scan {} [arena.event]
    build st [] [{pool with dst := 1}]).isSome = false := by rfl
example : (do
    let st ← scan {} [arena.event]
    build st [] [{pool with slot := 4}]).isSome = false := by rfl

-- 通过出口表接第二个作用域，失败没有结果可读，成功可以清理整组。
def cleanup (n : Nat) (locals : List Name) := do
  let (result, k) ← Construct.run {} group n {}
  let last := match result with
    | .ok last | .error last => last
  let (out, ops) ← finish last locals []
  let final ← execute Heap.step k ops
  return (out.history.created, final.epoch 4, final.epoch 5, final.epoch 6)

example : cleanup 2 [] = some ([], 1, 1, 0) := by rfl
example : cleanup 3 [11,12,13] = some ([], 1, 1, 1) := by rfl
example : cleanup 3 [11] = none := by rfl
example : cleanup 3 [12] = none := by rfl
example : cleanup 3 [13] = some ([4,5], 0, 0, 1) := by rfl


end SHITalgebra.ConstructTests

namespace SHITalgebra.UnwindTests
open Owner Owner.Creation Owner.Construct ConstructTests

def leaf : Item := { src := 7, dst := 17, slot := 8, initial := 80, provider := some 2 }
def layers : Unwind.Stack := [[arena], [pool], [data, leaf]]
def two : Unwind.Stack := [[arena], [pool, data, leaf]]
def executeGroup (xs : Unwind.Stack) (n : Nat) := do
  let (result, k) ← Unwind.run {} xs n {}
  let (ok, last) := match result with
    | .ok st => (true, st)
    | .error st => (false, st)
  return (ok, last.history.created, [k.epoch 4, k.epoch 5, k.epoch 6, k.epoch 8])

example : executeGroup [] 0 = some (true, [], [0,0,0,0]) := by rfl
example : executeGroup [[], []] 0 = some (true, [], [0,0,0,0]) := by rfl
example : executeGroup layers 0 = some (false, [], [0,0,0,0]) := by rfl
example : executeGroup layers 1 = some (false, [], [1,0,0,0]) := by rfl
example : executeGroup layers 2 = some (false, [], [1,1,0,0]) := by rfl
example : executeGroup layers 3 = some (false, [], [1,1,1,0]) := by rfl
example : executeGroup layers 4 = some (true, [4,5,6,8], [0,0,0,0]) := by rfl
example : executeGroup two 3 = executeGroup layers 3 := by rfl
example : executeGroup [[], [arena], [], [pool, data], [leaf]] 3 =
    executeGroup layers 3 := by rfl
example : Unwind.trace (Unwind.completed layers 3) =
    [.create 4 40, .create 5 50, .create 6 60,
     .use (.slot 6) .free, .use (.slot 5) .free, .use (.slot 4) .free] := by rfl

-- 静态错误与已检查程序的 Err 出口分开。
example : (Unwind.check {} [[arena], [{pool with slot := 4}]]).isSome = false := by rfl
example : (Unwind.check {} [[arena], [{pool with src := 1}]]).isSome = false := by rfl
example : (Unwind.check {} [[arena], [data]]).isSome = false := by rfl
example : (Unwind.check {} [[arena], [pool], [{leaf with provider := some 12}]]).isSome =
    false := by rfl
example : (Unwind.run {} [[arena], [pool], [{data with dst := 11}]] 0 {}).isSome =
    false := by rfl

-- 调用者保有 Arena 和引用。内层返回时先清理 data，外层只清理 pool。
def callerExit (n : Nat) := do
  let st ← scan {} [arena.event]
  let h ← Heap.step {} (.create 4 40)
  let h ← h.step (.use (.slot 4) (.bind 9))
  let (result, k) ← Unwind.run { st with table := project h } [[pool], [data, leaf]] n h
  let last := match result with
    | .ok st | .error st => st
  let _ ← Creation.step last (.read 1)
  let read ← k.step (.use (.ref 9) .read)
  return (last.history.created, last.history.links, read.acc, [k.epoch 4, k.epoch 5, k.epoch 6])

example : callerExit 2 = some ([4], [], 40, [0,1,1]) := by rfl
example : callerExit 3 = some ([4,5,6,8], [(8,5),(6,5),(5,4)], 40, [0,0,0]) := by rfl

-- 先释放一个已有别名的实例。构造失败后再用同一槽位，旧引用仍然失效。
def reused := do
  let h ← SHITalgebra.run [.create 6 1, .use (.slot 6) (.bind 9), .use (.slot 6) .free]
  let (.error last, k) ← Unwind.run {} layers 3 h | none
  let _ ← Creation.step last (.root 21 6 99 .value)
  let fresh ← k.step (.create 6 99)
  return (fresh.data 6, fresh.epoch 6, (fresh.step (.use (.ref 9) .read)).isSome,
    (k.step (.use (.slot 5) .free)).isSome)

example : reused = some (some 99, 2, false, false) := by rfl

end SHITalgebra.UnwindTests

namespace SHITalgebra.AdoptTests
open Owner Owner.Construct Owner.Creation ConstructTests

-- 每次成功后，局部名 1 可复用。第二、三次调用使用已交给调用者的分配器。
def child : Item := { pool with src := 1, provider := some 11 }
def first : Item := { data with src := 1, provider := some 12 }
def last : Item := { UnwindTests.leaf with provider := some 12 }
def chain : Adopt.Calls := [[[arena]], [[child]], [[first], [last]]]

def observe (calls : Adopt.Calls) (n : Nat) := do
  let (result, k) ← Adopt.run {} calls n {}
  let (ok, st) := match result with
    | .ok st => (true, st)
    | .error st => (false, st)
  return (ok, st.history.created, [k.epoch 4, k.epoch 5, k.epoch 6, k.epoch 8])

example : observe [] 0 = some (true, [], [0,0,0,0]) := by rfl
example : observe chain 0 = some (false, [], [0,0,0,0]) := by rfl
example : observe chain 1 = some (false, [], [1,0,0,0]) := by rfl
example : observe chain 2 = some (false, [], [1,1,0,0]) := by rfl
example : observe chain 3 = some (false, [], [1,1,1,0]) := by rfl
example : observe chain 4 = some (true, [4,5,6,8], [0,0,0,0]) := by rfl
example : observe [[], [[arena]], [[]], [[child]], [[first,last]]] 3 =
    observe chain 3 := by rfl

-- 已返回的一组含有父子分配器，随后一次调用在最内层失败。
def pair : Adopt.Calls := [[[arena], [pool]], [[first], [last]]]
example : observe pair 3 = some (false, [], [1,1,1,0]) := by rfl
example : observe pair 4 = some (true, [4,5,6,8], [0,0,0,0]) := by rfl

def afterMove (locals : List Name) := do
  let st ← Adopt.commit {} [[[arena], [pool]]]
  let (out, ops) ← finish st locals []
  return (st.env 1, st.env 2, st.env 11, st.env 12, out.history.created, ops)

example : afterMove [11,12] =
    some (none, none, some 4, some 5, [], [.use (.slot 5) .free, .use (.slot 4) .free]) := by rfl
example : afterMove [1,2] = some (none, none, some 4, some 5, [4,5], []) := by rfl
example : afterMove [11] = none := by rfl

-- 引用旧名、覆盖新名、复用活槽都被拒绝，不能靠提前失败绕过检查。
example : observe [[[arena]], [[pool]]] 0 = none := by rfl
example : observe [[[arena]], [[{child with dst := 11}]]] 1 = none := by rfl
example : observe [[[arena]], [[{child with slot := 4}]]] 2 = none := by rfl
example : observe [[[arena]], [[{child with src := 11}]]] 1 = none := by rfl

-- 最外层调用者保留 arena。错误出口再次释放 pool 会被拒绝。
def external (n : Nat) := do
  let st ← scan {} [arena.event]
  let h ← Heap.step {} (.create 4 40)
  let (result, k) ← Adopt.run st [[[pool]], [[{first with src := 3}], [last]]] n h
  let back := match result with
    | .ok s | .error s => s
  let _ ← Creation.step back (.read 1)
  return (back.history.created, back.history.links, k.data 4, k.epoch 4, k.epoch 5, k.epoch 6)

example : external 2 = some ([4], [], some 40, 0, 1, 1) := by rfl
example : external 3 = some ([4,5,6,8], [(8,5),(6,5),(5,4)], some 40, 0, 0, 0) := by rfl

def retry := do
  let (.error back, k) ← Adopt.run {} chain 3 {} | none
  let (.ok st, fresh) ← Adopt.run back chain 4 k | none
  let (out, ops) ← finish st [11,12,13,17] []
  let final ← execute Heap.step fresh ops
  return (st.env 1, st.env 12, out.history.created, [final.epoch 4, final.epoch 5,
    final.epoch 6, final.epoch 8], (k.step (.use (.slot 5) .free)).isSome)

example : retry = some (none, some 5, [], [2,2,2,1], false) := by rfl

end SHITalgebra.AdoptTests

namespace SHITalgebra.RetryTests
open Owner Owner.Creation Owner.Retry ConstructTests AdoptTests

-- 外部槽 9 属于调用者。当前函数提前接手了 Arena 和 Pool。
-- 给 Pool 绑定引用 1，给调用者绑定引用 2，另留一个指向旧实例的失效引用。
def entry := do
  let outside ← scan {} [.root 30 9 10 .value]
  let state ← Adopt.commit outside [[[arena]], [[child]]]
  let h ← SHITalgebra.run [.create 9 10, .use (.slot 9) (.bind 2),
    .create 4 40, .create 5 50, .use (.slot 5) (.bind 1),
    .create 6 3, .use (.slot 6) (.bind 3), .use (.slot 6) .free]
  return ({state with table := project h}, h)

def block : Retry.Block where
  calls := [[[first], [last]]]
  locals := [11,12]
  after := [.read 13, .write 30 77]

def route (b : Retry.Block) (n : Nat) (more : List Nat) := do
  let (st, h) ← entry
  let plan ← Retry.prepare st b
  let result ← drive b.calls plan h n more
  return match result with
    | .ok k => (true, plan.continued, k)
    | .error k => (false, plan.returned, k)

def observe (n : Nat) (more : List Nat) := do
  let (ok, st, k) ← route block n more
  return (ok, st.history.created, k.data 9, k.acc, [k.epoch 4, k.epoch 5, k.epoch 6, k.epoch 8])

-- 首次尝试成功时不尝试后续输入。匹配 Err 时，只有离开函数才清理父资源。
#guard observe 2 [] = some (true, [9,4,5,6,8], some 77, 60, [0,0,1,0])
#guard observe 2 [1,0] = observe 2 []
#guard observe 0 [] = some (false, [9], some 10, 0, [1,1,1,0])
#guard observe 1 [] = some (false, [9], some 10, 0, [1,1,2,0])
#guard observe 1 [2] = some (true, [9,4,5,6,8], some 77, 60, [0,0,2,0])
#guard observe 1 [0,1,2,1] = some (true, [9,4,5,6,8], some 77, 60, [0,0,3,0])
#guard observe 1 [0,1] = some (false, [9], some 10, 0, [1,1,3,0])

def refs (more : List Nat) := do
  let (_, st, k) ← route block 1 more
  return (st.env 11, st.env 12, st.env 13, k.lookup (.ref 1), k.lookup (.ref 2),
    k.lookup (.ref 3), st.table.refs 1, st.table.refs 3)
#guard refs [] == some (none,none,none,none,some 9,none,none,none)
#guard refs [2] == some (some 4,some 5,some 6,some 5,some 9,none,some 5,none)

-- 两个分支都要检查。实际选择 Err 也不能隐藏成功路径对未绑定名字的读取。
#guard (route {block with after := [.read 1]} 1 []).isSome = false
#guard (route {block with locals := [11]} 2 []).isSome = false
#guard (route {block with calls := [[[first], [{last with slot := 5}]]]} 0 []).isSome =
    false

def closeAgain (more : List Nat) := do
  let (_, st, k) ← route block 1 more
  let (out, ops) ← finish st [11,12,13,17] []
  let final ← execute Heap.step k ops
  return (out.history.created, ops, final.epoch 4, final.epoch 5, final.epoch 6, final.epoch 8)
#guard closeAgain [] = some ([9], [], 1,1,2,0)
#guard closeAgain [2] = some ([9], Bundle.frees [8,6,5,4], 1,1,3,1)

-- 伪造一张把空槽当作当前引用目标的入口表。NoFuture 单独不足以排除此例。
def ghost : Heap := { refs := fun _ => some (4,0) }
example : NoFuture ghost := by
  intro a s g found
  simp [ghost] at found
  simp [ghost, found.2]

example : ¬ LiveRefs (project ghost) := by
  intro ok
  have bad := ok 1 4 rfl
  cases bad

def ghostExit := do
  let st : State := { table := project ghost }
  let (.error back, _) ← Adopt.run st [[[arena,pool]]] 1 ghost | none
  return (st.table.refs 1, back.table.refs 1)

#guard ghostExit = some (some 4, none)

end SHITalgebra.RetryTests

namespace SHITalgebra.ResultExitTests
open Owner Owner.ResultExit Owner.Creation

-- 11 和 12 是局部 Arena 和 Pool，30 是外部标记。两个出口复用相同的返回名。
def success : Branch :=
  { body := [.write 30 77], fields := [(13,40),(12,41),(11,42)] }

def detail : Branch :=
  { body := [.alloc 18 7 403 .value 12, .root 19 10 99 .value],
    fields := [(18,40),(12,41),(11,42)] }

def block : ResultExit.Block :=
  { calls := RetryTests.block.calls, locals := [11,12], arms := ⟨success, detail⟩ }

def route (b : ResultExit.Block) (n : Nat) (more : List Nat) := do
  let (st, h) ← RetryTests.entry
  let plan ← ResultExit.prepare st b
  let run ← Retry.drive b.calls plan h n more
  return match run with
    | .ok k => (true, plan.continued, k)
    | .error k => (false, plan.returned, k)

def observe (n : Nat) (more : List Nat) := do
  let (ok, st, k) ← route block n more
  let s ← st.env 40
  return (ok, s, k.data s, k.data 9, st.history.created,
    [k.epoch 6, k.epoch 7, k.epoch 8, k.epoch 10])

-- 成功分支清理多出来的缓冲区，错误分支清理临时工作区。重试不构造中途错误值。
#guard observe 2 [] == some (true, 6, some 60, some 77, [9,4,5,6], [1,0,1,0])
#guard observe 0 [] == some (false, 7, some 403, some 10, [9,4,5,7], [1,0,0,1])
#guard observe 1 [] == some (false, 7, some 403, some 10, [9,4,5,7], [2,0,0,1])
#guard observe 1 [1,2] == some (true, 6, some 60, some 77, [9,4,5,6], [3,0,1,0])
#guard observe 1 [1,0] == some (false, 7, some 403, some 10, [9,4,5,7], [3,0,0,1])

def names (n : Nat) := do
  let (_, st, _) ← route block n []
  return ([11,12,13,17,18,19,40,41,42].map st.env, st.history.links)
#guard names 1 == some ([none,none,none,none,none,none,some 7,some 5,some 4], [(7,5),(5,4)])
#guard names 2 == some ([none,none,none,none,none,none,some 6,some 5,some 4], [(6,5),(5,4)])

-- 两臂均须通过。缺直接依赖、缺祖先、引用另一臂的名字、目标重名、覆盖外部名都拒绝。
def accepts (left right : Branch) := (route {block with arms := ⟨left,right⟩} 2 []).isSome
#guard !(accepts success {detail with fields := [(18,40),(11,42)]})
#guard !(accepts success {detail with fields := [(18,40),(12,41)]})
#guard !(accepts success {detail with fields := [(13,40)]})
#guard !(accepts success {detail with fields := [(18,40),(12,40),(11,42)]})
#guard !(accepts success {detail with fields := [(18,30),(12,41),(11,42)]})
#guard !(accepts {success with fields := [(13,40)]} detail)

-- 独立错误载荷可以复用失败时释放的槽位，原始世代的别名不能复活。
def independent := do
  let arm : Branch := {body := [.root 18 6 404 .value], fields := [(18,40)]}
  let (false, st, k) ← route {block with arms := ⟨success,arm⟩} 1 [] | none
  return (st.history.created, st.env 40, k.data 6, k.epoch 6, k.lookup (.ref 3), k.epoch 4, k.epoch 5)
#guard independent == some ([9,6], some 6, some 404, 2, none, 1, 1)

-- 调用者对两臂使用完全相同的清理代码，子资源先于父资源。
def consume (n : Nat) (locals : List Name) := do
  let (_, st, k) ← route block n []
  let (out, ops) ← finish st locals []
  let final ← execute Heap.step k ops
  return (out.history.created, ops, final.epoch 4, final.epoch 5, final.epoch 6, final.epoch 7)
#guard consume 1 [40,41,42] = some ([9], Bundle.frees [7,5,4], 1,1,2,1)
#guard consume 2 [40,41,42] = some ([9], Bundle.frees [6,5,4], 1,1,2,0)
#guard (consume 1 [42]).isNone
#guard (consume 2 [41]).isNone


-- 如果 Arena 由调用者保有，只交接局部 Pool 和错误缓冲区。
def external := do
  let err := {detail with fields := [(18,40),(12,41)]}
  let ok := {success with fields := [(13,40),(12,41)]}
  let (false, st, k) ← route {block with locals := [12], arms := ⟨ok,err⟩} 1 [] | none
  let (out, ops) ← finish st [40,41] []
  let final ← execute Heap.step k ops
  return (out.env 11, out.history.created, final.data 4, final.epoch 4, final.epoch 5, final.epoch 7)
#guard external == some (some 4, [9,4], some 40, 0, 1, 1)

-- 也可直接交接已备好的错误详情，成功时则和其他局部资源一起清理。
def reserved (n : Nat) := do
  let (st, h) ← RetryTests.entry
  let ready ← Creation.step st (.root 18 7 500 .value)
  let start ← Heap.step h (.create 7 500)
  let err : Branch := {fields := [(18,40)]}
  let b := {block with locals := [11,12,18], arms := ⟨success,err⟩}
  let plan ← ResultExit.prepare ready b
  let res ← Retry.drive b.calls plan start n []
  return match res with
    | .ok k => (plan.continued.env 40, k.data 7, k.epoch 7)
    | .error k => (plan.returned.env 40, k.data 7, k.epoch 7)
#guard reserved 1 == some (some 7, some 500, 0)
#guard reserved 2 == some (some 6, none, 1)

end SHITalgebra.ResultExitTests

namespace SHITalgebra.FallbackTests
open Owner Owner.Creation Owner.Fallback

-- 详情先申请工作区，再申请消息和临时数据。只有消息需要交给调用者。
def scratch : Construct.Item :=
  {src := 2, dst := 19, slot := 10, initial := 100, kind := .allocator, provider := some 12}
def msg : Construct.Item :=
  {src := 3, dst := 18, slot := 7, initial := 403, provider := some 12}
def extra : Construct.Item :=
  {src := 4, dst := 20, slot := 11, initial := 110, provider := some 19}
def block : Fallback.Block :=
  {calls := RetryTests.block.calls, locals := [11,12], success := ResultExitTests.success,
   details := [[[scratch]], [[msg],[extra]]], fields := [(18,40),(12,41),(11,42)]}

def route (b : Fallback.Block) (n : Nat) (more : List Nat) (d : Nat) := do
  let (st,h) ← RetryTests.entry
  let p ← Fallback.prepare st b
  let (tag,k) ← Fallback.run b p h n more d
  return (tag,p.state tag,k)

def observe (n : Nat) (more : List Nat) (d : Nat) := do
  let (tag,last,k) ← route block n more d
  return (tag,last.env 40,k.data 9,last.history.created,
    [k.epoch 4,k.epoch 5,k.epoch 6,k.epoch 10,k.epoch 7,k.epoch 11])

#guard observe 1 [] 0 == some (.outOfMemory,none,some 10,[9],[1,1,2,0,0,0])
#guard observe 1 [] 1 == some (.outOfMemory,none,some 10,[9],[1,1,2,1,0,0])
#guard observe 1 [] 2 == some (.outOfMemory,none,some 10,[9],[1,1,2,1,1,0])
#guard observe 1 [] 3 == some (.detail,some 7,some 10,[9,4,5,7],[0,0,2,1,0,1])
#guard observe 1 [1,0] 2 == some (.outOfMemory,none,some 10,[9],[1,1,3,1,1,0])
#guard observe 1 [1,2] 0 == some (.ok,some 6,some 77,[9,4,5,6],[0,0,3,0,0,0])

-- 旧别名不复活，外部引用可继续使用，无载荷出口不交给调用者任何清理义务。
def afterFailure := do
  let (.outOfMemory,st,k) ← route block 1 [1] 2 | none
  let (_,ops) ← finish st [40,41,42] []
  return (ops, [1,2,3].map (fun a => k.lookup (.ref a)), st.env 30, k.epoch 9,
    [4,5,6,7,10].all (fun s => (Heap.step k (.use (.slot s) .free)).isNone))
#guard afterFailure = some ([], [none,some 9,none],some 9,0,true)

def external := do
  let ok := {block.success with fields := [(13,40),(12,41)]}
  let b := {block with locals := [12], success := ok, fields := [(18,40),(12,41)]}
  let (.outOfMemory,st,k) ← route b 1 [] 2 | none
  return (st.env 11, st.history.created, k.data 4, k.epoch 4, k.epoch 5, k.epoch 7)
#guard external == some (some 4,[9,4],some 40,0,1,1)

-- 即使主操作必定成功，也必须检查详情分支。漏带父分配器、覆盖外部活槽都拒绝。
def accepted (b : Fallback.Block) := (RetryTests.entry.bind fun entry =>
  Fallback.prepare entry.1 b).isSome
#guard !(accepted {block with fields := [(18,40),(12,41)]})
#guard !(accepted {block with details := [[[{msg with slot := 9}]]]})


end SHITalgebra.FallbackTests

namespace SHITalgebra.Owner.HandleTests
open Handles ProviderTests

def add (s via : Nat) : Handles.Action := .grow {req via with slot := s}
def plain (xs : List Handles.Action) := do
  let st ← SameTagTests.entry
  Handles.run Provider.release cfg 10 (Handles.start cfg st) xs

-- 两个实例交替分配。34 被移出，35 留在栈底，36 与压回的 34 一起清理。
def mixed : List Handles.Action :=
  [add 34 1, .takeTop 6, add 35 2, add 36 1, .pushBack 6, .trim 1]

def inspect (xs : List Handles.Action) := do
  let w ← plain xs
  return (w.stack.depth, w.stack.state.env 6, w.stack.state.history.links,
    [34,35,36].map (fun s => (w.saved s).map (fun (b : Provider.Buffer) => b.block.base)),
    (w.pool 12).cursor,(w.pool 45).cursor)

#guard inspect mixed == some (1,none,[(35,45)],[none,some 200,none],8,4)
#guard inspect (mixed ++ [.trim 0,.trim 0]) == some (0,none,[],[none,none,none],8,4)
#guard inspect [add 34 1,.takeTop 6,add 35 2,.trim 0] ==
  some (0,some 34,[(34,12)],[some 100,none,none],4,4)
#guard inspect (mixed ++ [add 34 2,.trim 2]) ==
  some (2,none,[(34,45),(35,45)],[some 204,some 200,none],8,8)

-- 同一槽依次由 12、45、12 提供。旧块、第三次申请的块有相同槽号和来源。
def reuse (via : Nat) := do
  let w ← plain [add 34 1]
  let old ← w.saved 34
  let v ← Handles.run Provider.release cfg 10 w
    [.trim 0,add 34 2,add 35 1,.trim 0,add 34 via,.takeTop 6,.pushBack 6]
  let fresh ← v.saved 34
  let bad := {v with saved := put v.saved 34 (some old)}
  let done ← trim Provider.release 10 v 0
  return (old.block.base,fresh.block.base,
    (trim Provider.release 10 bad 0).isSome,(trim Provider.checkedRelease 10 bad 0).isSome,
    (trim Provider.checkedRelease 10 v 0).isSome,(Provider.release done.pool fresh).isSome)

#guard reuse 1 == some (100,108,true,false,true,false)
#guard reuse 2 == some (100,204,false,false,true,false)
#guard (plain [add 34 1,.takeTop 6,add 34 2]).isNone
#guard (plain [add 34 1,.takeTop 6,.pushBack 6,.pushBack 6]).isNone
#guard (plain [add 34 1,.trim 2]).isNone
#guard (plain [.takeTop 6]).isNone
#guard (plain [.pushBack 1]).isNone
#guard (plain [add 34 1,add 35 1,add 36 1,add 37 1,.trim 0,add 34 1]).isNone
#guard (plain [.grow {req 1 with size := 0}]).isNone

end SHITalgebra.Owner.HandleTests

namespace SHITalgebra.Owner.ResizeTests
open Resize ProviderTests

-- 34 和 35 是已经拥有的元素，36 是旧存储。每个 Arena 的容量为 16。
def request (s p size : Nat) : Provider.Request :=
  {req p with slot := s, size := size, align := 1}

def entry : Option Vec := do
  let w ← HandleTests.plain [HandleTests.add 34 1, HandleTests.add 35 2, HandleTests.add 36 1]
  return ⟨w,[34,35],36,4⟩

def report (rs : List Provider.Request) := do
  let v ← entry
  let (tag,u) ← rounds cfg 10 v rs
  let w := u.frame
  let b ← w.saved u.storage
  return (tag,u.cells,u.storage,u.capacity,b.provider,b.block.base,
    (w.pool 12).cursor,(w.pool 45).cursor,[10,11,12,13].map w.stack.state.env,
    [34,35,36,37].map (fun s => (w.saved s).isSome))

-- 两个移动之间，源端已撤销 34 的所有权。空、部分和完整的前缀均可观察。
#guard advance 0 ⟨[],[34,35]⟩ == ⟨[],[34,35]⟩
#guard advance 1 ⟨[],[34,35]⟩ == ⟨[34],[35]⟩
#guard advance 2 ⟨[],[34,35]⟩ == ⟨[34,35],[]⟩
#guard advance 0 ⟨[],[]⟩ == ⟨[],[]⟩

def first := request 37 2 6
def second := request 36 1 8
def short := request 36 1 9

#guard report [first] == some (.ok,[34,35],37,6,45,204,8,10,
  [some 34,some 35,some 37,none],[true,true,false,true])
-- 精确填满 Arena，复用旧槽，基址从 104 变为 108。
#guard report [first,second] == some (.ok,[34,35],36,8,12,108,16,10,
  [some 34,some 35,some 36,none],[true,true,true,false])
#guard report [request 37 1 9] == some (.outOfMemory,[34,35],36,4,12,104,8,4,
  [some 34,some 35,some 36,none],[true,true,true,false])
-- 第二次不足，保留已提交的 37。后续本可成功的请求不能执行。
#guard report [first,short,second] == some (.outOfMemory,[34,35],37,6,45,204,8,10,
  [some 34,some 35,some 37,none],[true,true,false,true])
-- 同一 Arena 扩容和对齐填充导致的容量不足。
#guard report [request 37 1 8] == some (.ok,[34,35],37,8,12,108,16,4,
  [some 34,some 35,some 37,none],[true,true,false,true])
#guard report [{first with align := 16, size := 9}] == some (.outOfMemory,[34,35],36,4,12,104,8,4,
  [some 34,some 35,some 36,none],[true,true,true,false])

-- 请求非法，即使容量也不够，仍须拒绝，不能伪装成 OOM。
#guard (report [request 36 1 9]).isNone
#guard (report [request 34 2 9]).isNone
#guard (report [request 37 2 4]).isNone
#guard (report [{first with align := 0}]).isNone
#guard (report [{first with name := 1}]).isNone
#guard (report [{first with via := 10}]).isNone
#guard (report [{first with via := 7}]).isNone

-- 错误返回后仍可清理整个 Vec，两个元素与最近一次成功申请的存储一起退出。
def closeAfterError := do
  let v ← entry
  let (.outOfMemory,u) ← rounds cfg 10 v [first,short] | none
  let last ← Handles.trim Provider.checkedRelease 10 u.frame 0
  return (last.stack.state.history.created,last.stack.state.history.links,
    [34,35,36,37].all (fun s => (last.saved s).isNone))

#guard closeAfterError == some ([12,45],[],true)

end SHITalgebra.Owner.ResizeTests

namespace SHITalgebra.Owner.ResizeViewTests
open ResizeView ResizeTests ProviderTests

-- 初始化长度 2，容量 4。根名 12，视图名 20 和 21 属于词法视图上下文。
def borrow (body : Code) : Code := .share 12 20 0 1 body
def readOne : Code := borrow (.read 20 0)
def nested (body : Code) : Code := borrow (.share 20 21 0 1 body)
def splitAll (body : Code) : Code := .split 12 [(some 20,2)] body

def observe (c : Code) := do
  let v ← ResizeTests.entry
  let old ← v.frame.saved v.storage
  let (tag,u) ← ResizeView.run cfg 10 v c
  let b ← u.frame.saved u.storage
  return (tag,u.cells,u.storage,b.block.base,(Provider.checkedRelease u.frame.pool old).isSome)

-- 只借用第一格、最后一次使用已过、甚至未读，都要等到作用域结束。
#guard (observe (borrow (.seq (.read 20 0) (.grow first)))).isNone
#guard (observe (borrow (.grow first))).isNone
#guard (observe (nested (.seq (.grow first) (.read 21 0)))).isNone
#guard (observe (.share 12 20 0 0 (.grow first))).isNone
#guard (observe (splitAll (.grow first))).isNone
#guard (observe (splitAll (.share 20 21 0 1 (.grow first)))).isNone
#guard (observe (borrow (.seq (.share 20 21 0 1 (.read 21 0)) (.grow first)))).isNone
#guard observe (nested (.read 21 0)) == some (.ok,[34,35],36,104,true)

-- 结束借用后恢复独占。容量不足仍走原有错误出口，借用冲突不能伪装成 OOM。
def tooBig : Code := .grow (request 37 1 9)
#guard (observe (borrow tooBig)).isNone
#guard observe (.seq readOne tooBig) == some (.outOfMemory,[34,35],36,104,true)
#guard observe (.seq readOne (.grow first)) == some (.ok,[34,35],37,204,false)
#guard observe (.seq (splitAll (.read 20 1)) (.grow first)) == some (.ok,[34,35],37,204,false)

-- 槽 36 重新分配，旧视图仍不可读。显式重新借用同名视图可以读新块。
def reuse : Code := .seq readOne (.seq (.grow first) (.grow second))
#guard (observe (.seq reuse (.read 20 0))).isNone
#guard observe (.seq reuse readOne) == some (.ok,[34,35],36,108,false)
#guard (observe (.seq reuse (.read 12 2))).isNone
#guard (observe (.share 12 20 0 3 (.read 20 0))).isNone
#guard (observe (borrow (.read 20 1))).isNone
#guard (observe (borrow (.share 12 20 1 2 (.read 20 0)))).isNone

end SHITalgebra.Owner.ResizeViewTests

namespace SHITalgebra.Owner.SiblingTests
open Sibling ProviderTests ResizeTests

-- A 的所有者名 4、5、6 对应两个元素和缓冲区。B 使用 10、11、12。
-- 两个存储块来自同一 Arena 12，四个元素来自 Arena 45。
def entry : Option Resize.Vec := do
  let w ← HandleTests.plain [
    .grow (request 30 2 1), .takeTop 4, .grow (request 31 2 1), .takeTop 5,
    .grow (request 32 1 4), .takeTop 6,
    .grow (request 34 2 1), .grow (request 35 2 1), .grow (request 36 1 4)]
  return ⟨w,[34,35],36,4⟩

def viewA : View := ⟨4,2,1,20⟩
def expand : ResizeView.Code := .grow (request 37 1 6)
def migrate : ResizeView.Code := .grow (request 36 2 8)
def oom : ResizeView.Code := .grow (request 37 1 9)

def report (a : View) (c : ResizeView.Code) := do
  let v ← entry
  let (tag,u,l) ← Sibling.run cfg 10 v a c
  let b ← u.frame.saved u.storage
  let arena := u.frame.pool l.buffer.provider
  let old := l.buffer
  let same := u.frame.saved old.slot == some old &&
    arena.store.table.live old.slot && arena.store.block old.slot == old.block &&
    arena.store.memory (l.address a) == some old.block.backing &&
    u.frame.stack.state.env a.cell == some l.element
  return (tag,l.address a,l.element,same,b.provider,b.slot,b.block.base,arena.cursor)

#guard report viewA expand == some (.ok,101,31,true,12,37,108,14)
#guard report {viewA with index := 0} expand == some (.ok,100,30,true,12,37,108,14)
#guard report viewA (.seq expand migrate) == some (.ok,101,31,true,45,36,204,14)
#guard report viewA oom == some (.outOfMemory,101,31,true,12,36,104,8)
#guard report viewA (.seq expand (.grow (request 36 1 8))) ==
  some (.outOfMemory,101,31,true,12,37,108,14)
#guard report viewA (.seq (.share 12 21 0 1 (.read 21 0)) expand) ==
  some (.ok,101,31,true,12,37,108,14)

-- B 的借用仍然有效。不能在 B 的共享块内扩容，也不能占用 A 的槽或临时名字。
#guard (report viewA (.share 12 21 0 1 expand)).isNone
#guard (report viewA (.grow (request 32 1 6))).isNone
#guard (report viewA (.grow (request 31 1 6))).isNone
#guard (report viewA (.grow {(request 37 1 6) with name := 6})).isNone
#guard (report {viewA with first := 10} expand).isNone
#guard (report {viewA with index := 2} expand).isNone
#guard (report {viewA with aliasName := 6} expand).isNone

-- 故意破坏所有者唯一性，模拟两个不同名字解析为 B 的同一存储槽。
-- 即使外层名字、句柄和依赖边都能查到，也必须在扩容前拒绝。
def collision := do
  let v ← entry
  let st := v.frame.stack.state
  let dup := {st with env := put st.env 6 (some v.storage)}
  let w := {v.frame with stack := {v.frame.stack with state := dup}}
  return (Sibling.borrow 10 {v with frame := w} viewA).isNone
#guard collision == some true


end SHITalgebra.Owner.SiblingTests

namespace SHITalgebra.ContractTests
open Contract

-- 单看出口会接受先失效再恢复的程序。证明每一步时，第一步就失败。
def alive (n : Nat) := n = 0
def write (n : Nat) : Step Nat := fun _ => some n

example : Preserves (Contract.run [write 1,write 0]) alive alive alive :=
  fun _ _ _ => ⟨0,rfl,rfl,rfl⟩

example : ¬ Chain alive alive [write 1,write 0] alive := by
  intro cert
  obtain ⟨_,pass,eq⟩ := cert.at_prefix (xs := [write 1]) ⟨[write 0],rfl⟩
    (s := 0) rfl rfl
  cases pass
  exact Nat.noConfusion eq

-- 两个操作各自在入口可用，第一步占用后，第二步的空槽要求不再满足。
def vacant (n : Nat) := n = 0
def take : Step Nat := fun n => if n = 0 then some 1 else none
def anySlot (_ : Nat) := True

example : Preserves take anySlot vacant (fun n => n = 1) := by
  rintro _ (rfl : _ = 0) _
  exact ⟨1,rfl,rfl,trivial⟩

example : ¬ Preserves (Contract.seq take take) anySlot vacant anySlot := by
  intro contract
  obtain ⟨_,bad,_⟩ := contract 0 rfl trivial
  cases bad

example : Preserves (Contract.seq take (write 0)) anySlot vacant vacant := by
  apply Contract.compose (M := fun n => n = 1) (Q := fun n => 0 < n)
  · rintro _ (rfl : _ = 0) _
    exact ⟨1,rfl,rfl,trivial⟩
  · exact fun _ _ _ => ⟨0,rfl,rfl,trivial⟩
  · rintro _ rfl _
    decide

def arenaReport (ops : List (Step Arena.State)) := do
  let a ← Arena.alloc ArenaTests.cfg (Arena.start ArenaTests.cfg) 1 11 5 8
  let b ← Contract.run ops a
  let old := a.store.block 1
  let cur := b.store.block 1
  return (b.store.table.live 1,cur.base,cur.backing,old.check b.store.memory)

def other := allocate ArenaTests.cfg 2 22 8 8
def reuse := allocate ArenaTests.cfg 1 88 5 8
def clear := Contract.reset ArenaTests.cfg
example : arenaReport [other] = some (true,8,0,true) := by rfl
example : arenaReport [other,other] = none := by rfl
example : arenaReport [clear] = some (false,8,0,false) := by rfl
example : arenaReport [clear,reuse] = some (true,8,1,false) := by rfl

open Owner Owner.ResizeTests

def observe (rs : List Provider.Request) := do
  let v ← SiblingTests.entry
  let a := SiblingTests.viewA
  let l ← Sibling.borrow 10 v a
  let (tag,u) ← Contract.run (requests ProviderTests.cfg 10 rs) (.ok,v)
  let arena := u.frame.pool l.buffer.provider
  return (tag,u.storage,u.capacity,arena.cursor,arena.store.memory (l.address a),
    u.frame.stack.state.env a.cell)

def first := request 37 1 6
def second := request 36 2 8
def short := request 36 1 8
def conflict := request 32 1 10

#guard observe [] == some (.ok,36,4,8,some 0,some 31)
#guard observe [first] == some (.ok,37,6,14,some 0,some 31)
#guard observe [first,second] == some (.ok,36,8,14,some 0,some 31)
#guard (observe [first,conflict]).isNone
#guard (observe [first,first]).isNone
#guard observe [first,short] == some (.outOfMemory,37,6,14,some 0,some 31)
#guard observe [first,short,conflict] == observe [first,short]
#guard observe [first,short,second] == observe [first,short]

end SHITalgebra.ContractTests
