import SHITalgebra.Derived.Models

namespace SHITalgebra.Owner.BundleTests
open Bundle

-- 外层 SystemAlloc、私有 Arena、samples 和临时 scratch。名字与槽号刻意不同。
def seed : List Instr :=
  [.create 0 90 1, .create 1 12 2, .create 2 34 440, .create 3 56 0]
def links : Links := [(34, 12), (56, 12), (12, 90)]
def clip : Fields := [(1, 10), (2, 20)]

def accepts (locals : List Name) (fields : Fields) (deps := links) : Bool :=
  (do
    let (env, t) ← evalWith Table.step empty {} seed
    handoff deps env t locals fields).isSome

-- 只返回 samples 时，Arena 的归属决定是否安全。
example : accepts [3, 2, 1] clip = true := by decide
example : accepts [3, 2, 1] [(2, 20)] = false := by decide
example : accepts [3, 2] [(2, 20)] = true := by decide
example : accepts [3, 2, 1, 0] clip = false := by decide
example : accepts [3, 2, 1] [(1, 10)] = true := by decide
example : accepts [3, 2, 1] clip ((34, 77) :: links) = false := by decide

-- 旧检查器会接受先销毁父再销毁子，最终所有槽也都为空。
example : check (seed ++ [.free 1, .free 2, .free 3, .free 0]) = true := by decide
example : accepts [1, 2, 3, 0] [] = false := by decide
example : accepts [2, 1, 3, 0] [] = false := by decide
example : accepts [2, 3, 1, 0] [] = true := by decide
example : accepts (bindings seed) [] = false := by decide
example : accepts (bindings seed).reverse [] = true := by decide

-- Arena 在 samples 后改名。逆转名字表会先销毁 Arena，按实际创建次序则安全。
def renamed (order : List Name) : Bool :=
  (do
    let (env, t) ← evalWith Table.step empty {} (seed ++ [Instr.move 1 8])
    handoff links env t order []).isSome

example : renamed (bindings (seed ++ [.move 1 8])).reverse = false := by decide
example : renamed [3, 2, 8, 0] = true := by decide

-- 返回 clip 和保留外层 SystemAlloc 后只清理 scratch。该子序列满足逆序定理。
example {t u : Table} (start : Valid links t) (ran : Fragment t (frees [56]) u) :
    execute (release links) t (frees [56]) = some u ↔ Valid links u := by
  apply reverse_creation_iff (created := [90, 12, 34, 56]) _ _ start ran
  · simp [links]
  · exact List.Sublist.cons_cons _ (List.nil_sublist _)

-- 不能复制字段、覆盖同一个目标、占用已有名字或把结果放在待清理的作用域。
example : accepts [3, 2, 1] [(1, 10), (2, 20), (2, 21)] = false := by decide
example : accepts [3, 2, 1] [(1, 10), (2, 10)] = false := by decide
example : accepts [3, 2, 1] [(1, 0), (2, 20)] = false := by decide
example : accepts [3, 2, 1, 20] clip = false := by decide

-- 调用者再次移动整个结果，读出 samples，最后按字段、私有 Arena、外层分配器清理。
def observe (order : List Name) := do
  let (env, h) ← run seed
  let (caller, first) ← handoff links env (project h) [3, 2, 1] clip
  let k ← execute Heap.step h first
  let (next, second) ← handoff links caller (project k) [10, 20] [(20, 22), (10, 11)]
  let m ← execute Heap.step k second
  let (_, read) ← evalWith Heap.step next m [.read 22]
  let (_, frees) ← handoff links next (project read) order []
  let final ← execute Heap.step read frees
  return (first, second, read.acc, frees, final.epoch 34, final.epoch 12,
    final.epoch 90, final.epoch 56)

example : observe [22, 11, 0] =
    some ([.use (.slot 56) .free], [], 440,
      [.use (.slot 34) .free, .use (.slot 12) .free, .use (.slot 90) .free],
      1, 1, 1, 1) := by rfl
example : (observe [11, 22, 0]).isNone = true := by decide
example : (observe [0, 22, 11]).isNone = true := by decide

def created : List Slot := [90, 12, 34, 56]

-- 上层只提供局部名和结果，检查器依据槽位创建记录生成 free。
def generated (locals : List Name) (fields : Fields) (history := created) := do
  let (e, t) ← evalWith Table.step empty {} (seed ++ [Instr.move 1 8])
  let (_, ops) ← generate links e t history locals fields
  return ops

example : generated [8, 1, 3, 2] [] = some
    [.use (.slot 56) .free, .use (.slot 34) .free, .use (.slot 12) .free] := by rfl
example : generated [2, 3, 1, 8] [] = generated [8, 1, 3, 2] [] := by rfl
example : generated [8, 2, 3] [(2, 20)] = none := by rfl
example : generated [2, 3] [(2, 20)] = some [.use (.slot 56) .free] := by rfl
example : generated [8, 2, 3] [(2, 20), (8, 10)] = some [.use (.slot 56) .free] := by rfl
example : generated [8, 2, 3] [] [90, 34, 12, 56] = none := by rfl
example : generated [8, 2, 3] [] [90, 12, 34] = none := by rfl
example : generated [8, 2, 3] [] [90, 12, 34, 56, 56] = none := by rfl
example : generated [8, 1, 2, 3] [(8, 1)] = none := by rfl

-- 交接私有分配器和样本，调用者直接读 20，再由生成器清理，不传入清理顺序。
def automatic := do
  let (e, h) ← run seed
  let (caller, first) ← generate links e (project h) created [1, 2, 3] clip
  let k ← execute Heap.step h first
  let (_, read) ← evalWith Heap.step caller k [.read 20]
  let (_, last) ← generate links caller (project read) created [0, 10, 20] []
  let done ← execute Heap.step read last
  return (first, read.acc, last, done.epoch 34, done.epoch 12, done.epoch 90, done.epoch 56)

example : automatic = some ([.use (.slot 56) .free], 440,
    [.use (.slot 34) .free, .use (.slot 12) .free, .use (.slot 90) .free],
    1, 1, 1, 1) := by rfl

end SHITalgebra.Owner.BundleTests

namespace SHITalgebra.Owner.CreationTests
open Creation

-- 系统分配器由最外层预置。库在样本创建后给 Arena 改名，临时缓冲依赖新名字。
def system : List Event := [.root 0 90 1 .allocator]
def clip : List Event :=
  [.alloc 1 12 2 .allocator 100, .alloc 2 34 0 .value 1, .move 1 8,
   .alloc 3 56 5 .value 8, .write 2 440]

def outer := compile {} system [(0, 100)]
def build (fields : Bundle.Fields) := do
  let (st, _) ← outer
  compile st clip fields

def returned := build [(8, 10), (2, 20)]
def history := do
  let (st, _) ← outer
  let before ← scan st clip
  let (after, _) ← returned
  return (before.history, after.history)

example : history = some
    (⟨[90, 12, 34, 56], [(56, 12), (34, 12), (12, 90)], [12, 90]⟩,
     ⟨[90, 12, 34], [(34, 12), (12, 90)], [12, 90]⟩) := by rfl
example : (build [(2, 20)]).isNone = true := by decide
example : (build [(8, 10)]).isSome = true := by decide
example : (build []).isSome = true := by decide

-- 调用者和库之间只传检查状态与结果字段。执行各段实际生成的指令。
def playback := do
  let (sys, start) ← outer
  let (lib, make) ← compile sys clip [(8, 10), (2, 20)]
  let (last, play) ← compile lib [.read 20, .move 100 4, .move 10 5, .move 20 6] []
  let h ← SHITalgebra.run (start ++ make ++ play)
  return (last.history, h.acc, h.epoch 90, h.epoch 12, h.epoch 34, h.epoch 56)

example : playback = some ({}, 440, 1, 1, 1, 1) := by rfl
example : (returned.map fun (st, _) => (st.env 1, st.env 8, st.env 10, st.env 20)) =
    some (none, none, some 12, some 34) := by rfl

-- 旧名字 1 重新绑定到另一个 Arena，34 的原始依赖仍然是 12。
def renamed : List Event :=
  [.root 1 12 0 .allocator, .alloc 2 34 0 .value 1, .move 1 8,
   .root 1 45 0 .allocator, .alloc 3 56 0 .value 1]
example : (scan {} renamed).map (·.history.links) = some [(56, 45), (34, 12)] := by rfl
example : (compile {} renamed [(1, 10), (2, 20)]).isNone = true := by decide
example : (compile {} renamed [(8, 10), (2, 20)]).isSome = true := by decide
example : (compile {} renamed []).map Prod.snd = some
    ([.create 12 0, .create 34 0, .create 45 0, .create 56 0] ++
      Bundle.frees [56, 45, 34, 12]) := by rfl

-- 来源必须是当前已绑定的分配器。值、尚未绑定的名字和已移走的名字均不可用。
example : (scan {} [.alloc 1 12 0 .value 1]).isNone = true := by decide
example : (scan {} [.root 0 90 1 .value, .alloc 1 12 0 .value 0]).isNone = true := by decide
example : (scan {} [.root 0 90 1 .allocator, .move 0 4, .alloc 1 12 0 .value 0]).isNone =
    true := by decide
example : (scan {} [.root 0 90 1 .allocator, .alloc 1 90 0 .value 0]).isNone = true := by decide
example : (scan {} [.root 0 90 1 .allocator, .alloc 0 12 0 .value 0]).isNone = true := by decide
example : (scan {} [.root 0 90 1 .allocator, .move 0 4, .read 0]).isNone = true := by decide
example : (scan {} [.root 0 90 1 .allocator, .move 0 4, .write 0 0]).isNone = true := by decide

-- 跨两个已结束的块复用同一槽。新实例换了父槽，也失去了旧实例的分配资格。
def reused := do
  let (sys, first) ← outer
  let (st, old) ← compile sys [.alloc 1 12 1 .allocator 100, .alloc 2 34 2 .allocator 1] []
  let (now, fresh) ← compile st [.alloc 7 34 88 .value 100] [(7, 70)]
  let h ← SHITalgebra.run (first ++ old ++ fresh)
  return (now, h)

example : reused.map (fun (now, h) => (now.history, h.data 34, h.epoch 34)) =
    some (⟨[90, 34], [(34, 90)], [90]⟩, some 88, 1) := by rfl
example : (reused.bind fun (now, _) => scan now [.alloc 8 56 1 .value 70]).isNone =
    true := by decide
example : (reused.bind fun (now, _) => scan now [.read 70]).isSome = true := by decide

end SHITalgebra.Owner.CreationTests

namespace SHITalgebra.Owner.SharedScopeTests
open Creation SharedScope

-- 两个外层 Arena 分别在槽 12 和 45。两臂都将槽 34 交给名字 20。
def roots : List Event := [.root 1 12 1 .allocator, .root 2 45 2 .allocator]

def arms (b : Bool) : Arm :=
  if b then ⟨[.alloc 3 34 440 .value 1], [(3, 20)]⟩
  else ⟨[.alloc 4 34 880 .value 2], [(4, 20)]⟩

def prepare (tail : List Access) (branches := arms) : Option Plan := do
  let entry ← scan {} roots
  SharedScope.join entry branches [1, 2, 20] tail

def edit : List Access := [.read 20, .write 20 660, .read 20]
def scopeNames : List Name := [1, 2, 20]

def observe (tail : List Access) (b : Bool) := do
  let plan ← prepare tail
  let paths ← plan.close scopeNames []
  let (_, start) ← lower empty (roots.map Event.instr)
  let h ← SHITalgebra.run (start ++ (paths b).2)
  return ((plan.branch b).1.history.links, h.acc, h.epoch 34, h.epoch 12, h.epoch 45)

example : (prepare edit).map (·.shared) = some
    [.use (.slot 34) .read, .use (.slot 34) (.write 660), .use (.slot 34) .read] := by rfl
example : observe [.read 20] true = some ([(34, 12)], 440, 1, 1, 1) := by rfl
example : observe [.read 20] false = some ([(34, 45)], 880, 1, 1, 1) := by rfl
example : observe edit true = some ([(34, 12)], 660, 1, 1, 1) := by rfl
example : observe edit false = some ([(34, 45)], 660, 1, 1, 1) := by rfl

-- 只带走 A 与 x。单看真分支会放行，另一臂的真实来源要求同时带走 B。
def exitChecks := do
  let plan ← prepare edit
  let fields := [(1, 10), (20, 30)]
  return ((plan.exitArm scopeNames fields true).isSome,
    (plan.exitArm scopeNames fields false).isSome, (plan.close scopeNames fields).isSome)

example : exitChecks = some (true, false, false) := by rfl
example : (prepare edit >>= fun p => p.close scopeNames [(2, 11), (20, 30)]).isNone =
    true := by decide
example : (prepare edit >>= fun p => p.close scopeNames [(1, 10), (2, 11), (20, 30)]).isSome =
    true := by decide
example : (prepare edit >>= fun p => p.close [20] [(20, 30)]).isSome = true := by decide
example : (prepare edit >>= fun p => p.close [1] []).isNone = true := by decide

-- 一臂的局部分配器先退出，不能把这条臂隐藏在视图背后。即使不读 x 也须拒绝。
def changeRight (right : Arm) (b : Bool) := if b then arms true else right
def escapes : Arm := ⟨[.root 5 77 0 .allocator, .alloc 3 34 7 .value 5], [(3, 20)]⟩
example : (prepare [] (changeRight escapes)).isNone = true := by decide

-- 普通访问必须在两臂都有同名同槽的普通值。不能经公共段改写分配器。
example : (prepare [.write 1 0]).isNone = true := by decide
example : (prepare [.read 3]).isNone = true := by decide
example : (prepare edit (changeRight ⟨[], []⟩)).isNone = true := by decide
example : (prepare edit (changeRight ⟨[.alloc 4 35 880 .value 2], [(4, 20)]⟩)).isNone =
    true := by decide
example : (prepare edit (changeRight ⟨[.alloc 4 34 880 .allocator 2], [(4, 20)]⟩)).isNone =
    true := by decide
example : (prepare [] (changeRight ⟨[], []⟩)).isSome = true := by decide

-- 多个入口连续取交集。只有第三个入口把 21 放在不同槽位。
def common := [[(20, 34), (21, 55)], [(20, 34), (21, 56)]].foldl meet
  [(20, 34), (21, 55), (22, 88)]
example : common = [(20, 34)] := by rfl
example : emit common [.read 21] = none := by rfl
example : emit common [.read 20] = some [.use (.slot 34) .read] := by rfl

-- 带走完整结果后，下一段仍能区分父资源，不能把两个真实来源合成一条假边。
def exported (b : Bool) := do
  let plan ← prepare edit
  let paths ← plan.close scopeNames [(1, 10), (2, 11), (20, 30)]
  let out := (paths b).1
  return (out.history.links, (finish out [10] []).isSome)
example : exported true = some ([(34, 12)], false) := by rfl
example : exported false = some ([(34, 45)], true) := by rfl

end SHITalgebra.Owner.SharedScopeTests

namespace SHITalgebra.Owner.CommonExitTests
open Creation SharedScope SharedScopeTests

def compact (branches := arms) (locals := scopeNames) := do
  let entry ← scan {} roots
  CommonExit.prepare entry branches scopeNames locals

def summary := (compact arms).map (·.summary)

example : summary = some ⟨[(20, 34)], [34, 45, 12]⟩ := by rfl
example : (summary >>= fun s => s.emitTail edit) = some
    ([.use (.slot 34) .read, .use (.slot 34) (.write 660), .use (.slot 34) .read] ++
      Bundle.frees [34, 45, 12]) := by rfl

def playback (body : List Access) (b : Bool) := do
  let p ← compact arms
  let tail ← p.summary.emitTail body
  let (_, start) ← lower empty (roots.map Event.instr)
  let h ← SHITalgebra.run (start ++ p.branch b ++ tail)
  return (h.acc, h.epoch 34, h.epoch 45, h.epoch 12)

example : playback [.read 20] true = some (440, 1, 1, 1) := by rfl
example : playback [.read 20] false = some (880, 1, 1, 1) := by rfl
example : playback edit true = some (660, 1, 1, 1) := by rfl
example : playback edit false = some (660, 1, 1, 1) := by rfl
example : (summary >>= fun s => s.emitTail [.write 1 0]) = none := by rfl
example : (summary >>= fun s => s.emitTail [.read 4]) = none := by rfl

-- 只释放 x 在两臂都合法，两个外层 Arena 仍存活，不能忘掉它们。
example : (prepare edit >>= fun p => p.close [20] []).isSome = true := by decide
example : (compact arms [20]).isNone = true := by decide
example : (compact arms [1]).isNone = true := by decide
example : (compact (changeRight escapes)).isNone = true := by decide

-- 即使清理顺序相同，也不能把只在一臂是普通值的名字留给公共读写。
def differentKind := compact (changeRight ⟨[.alloc 4 34 880 .allocator 2], [(4, 20)]⟩)
example : differentKind.map (·.summary) = some ⟨[], [34, 45, 12]⟩ := by rfl
example : (differentKind >>= fun p => p.summary.emitTail edit) = none := by rfl

-- 两条路径的分配依赖分别是 x → B → A 和 x → A → B。两者都能清空。
def opposed (b : Bool) : Arm :=
  let providers : List Event := if b then
      [.root 1 12 1 .allocator, .alloc 2 45 2 .allocator 1]
    else [.root 2 45 2 .allocator, .alloc 1 12 1 .allocator 2]
  ⟨providers ++ [.alloc 3 34 440 .value (if b then 2 else 1)], [(1, 10), (2, 11), (3, 20)]⟩

def names : List Name := [10, 11, 20]
def order (b : Bool) := do
  let (st, _) ← (opposed b).run {}
  let s ← CommonExit.preview st names names
  return s.order

example : order true = some [34, 45, 12] := by rfl
example : order false = some [34, 12, 45] := by rfl
example : (SharedScope.join {} opposed names edit >>= fun p => p.close names []).isSome =
    true := by decide
example : (CommonExit.prepare {} opposed names names).isNone = true := by decide

end SHITalgebra.Owner.CommonExitTests

namespace SHITalgebra.Owner.ResidueTests
open Creation SharedScope

-- 用分配器槽的普通载荷模拟两个不同的 cursor，写入不改变任何现存分配的有效性。
def roots : List Event := [.root 1 12 0 .allocator, .root 2 45 0 .allocator]

def arms (b : Bool) : Arm :=
  let p := if b then 1 else 2
  ⟨[.write p 100, .alloc 3 34 7 .value p], [(3, 20)]⟩

def plan := do
  let entry ← scan {} roots
  SharedScope.join entry arms [20] [.read 20]

def joined := plan >>= fun p => Residue.close p [20] [] [1, 2] []
def snapshot := joined.map (·.remaining)

example : snapshot = some ⟨[(1, 12), (2, 45)], [], ⟨[12, 45], [], [45, 12]⟩⟩ := by rfl
example : (snapshot >>= fun s => scan s.restore [.read 20]).isNone = true := by decide
example : (snapshot >>= fun s => scan s.restore [.alloc 4 34 88 .value 20]).isNone =
    true := by decide

-- 只用公共快照编译一次后续块。y 复用 x 的槽，交给外层名字 70。
def nextBlock := do
  let s ← snapshot
  compile s.restore [.alloc 4 34 88 .value 1, .read 4] [(4, 70)]

example : nextBlock.map (fun (st, _) => (st.history.links, st.env 20, st.env 70)) =
    some ([(34, 12)], none, some 34) := by rfl
example : (nextBlock >>= fun (st, _) => finish st [1] []).isNone = true := by decide
example : (nextBlock >>= fun (st, _) => finish st [2] []).isSome = true := by decide

def playback (b : Bool) := do
  let j ← joined
  let (st, later) ← nextBlock
  let (_, start) ← lower empty (roots.map Event.instr)
  let h ← SHITalgebra.run (start ++ j.branch b)
  let k ← execute Heap.step h later
  let (_, frees) ← finish st [1, 2, 70] []
  let last ← execute Heap.step k frees
  return (h.data 12, h.data 45, h.data 34, h.epoch 34, k.acc,
          last.epoch 34, last.epoch 12, last.epoch 45)

example : playback true = some (some 100, some 0, none, 1, 88, 2, 1, 1) := by rfl
example : playback false = some (some 0, some 100, none, 1, 88, 2, 1, 1) := by rfl

-- 两臂同样漏报 B 也拒绝。把 x 留下时，名字与活槽相同，真实父边仍然不同。
example : (plan >>= fun p => Residue.close p [20] [] [1] []).isNone = true := by decide
example : (plan >>= fun p => p.close [20] [(20, 30)]).isSome = true := by decide
example : (plan >>= fun p => Residue.close p [20] [(20, 30)] [1, 2, 30] []).isNone =
    true := by decide
example : (plan >>= fun p => Residue.close p [1] [] [2, 20] []).isNone = true := by decide

-- 两臂对同一分配来源交接同一名字时，允许带出子资源，父边保留。
def sharedParent := do
  let entry ← scan {} roots
  let p ← SharedScope.join entry (fun _ => arms true) [20] [.read 20]
  Residue.close p [20] [(20, 30)] [1, 2, 30] []
example : sharedParent.map (fun j => (j.remaining.restore.env 30, j.remaining.history.links)) =
    some (some 34, [(34, 12)]) := by rfl
example : (sharedParent >>= fun j => finish j.remaining.restore [1] []).isNone =
    true := by decide

-- 反向依赖无法提前共用清理顺序，但两臂各自清完后可以合并。
def afterOpposed := do
  let p ← SharedScope.join {} CommonExitTests.opposed CommonExitTests.names SharedScopeTests.edit
  Residue.close p CommonExitTests.names [] [] []
example : afterOpposed.map (·.remaining) = some ⟨[], [], {}⟩ := by rfl

-- 两臂的活槽与历史相同，所有者名或有效别名不同仍然不能合并。
def compare (renamed differentRef : Bool) := do
  let a ← scan {} roots
  let b ← scan a (if renamed then [.move 1 5] else [])
  let l : State := {a with table.refs := put a.table.refs 9 (some 12)}
  let r : State := {b with table.refs := put b.table.refs 9 (some (if differentRef then 45 else 12))}
  Residue.combine (fun cond => (if cond then l else r, [])) [1, 2, 5] [9]

example : (compare true false).isNone = true := by decide
example : (compare false true).isNone = true := by decide
example : (compare false false).map (fun j => j.remaining.restore.table.refs 9) =
    some (some 12) := by rfl

end SHITalgebra.Owner.ResidueTests

namespace SHITalgebra.StorageTests
open Storage

def a : Block := ⟨0, 32, 7⟩
def b : Block := ⟨16, 32, 7⟩
def c : Block := ⟨32, 16, 8⟩
def vacant : Memory := fun _ => none
def first := grant vacant a
def arena := grant first b
def start : Proposal := ⟨.create 1 11 a, first⟩
def overlap : Proposal := ⟨.create 2 22 b, arena⟩
def freeA (m : Memory) : Proposal := ⟨.use (.slot 1) .free, m⟩
def accepts (xs : List Proposal) := (Storage.run {} xs).isSome

example : grantBytes vacant 16 7 0 16 = none := by rfl
example : [15, 16, 17, 18].map (grantBytes vacant 16 7 2) =
    [none, some 7, some 7, none] := by rfl

-- 中间缺一个字节，或同一地址属于另一存储实例，均不可用。
example : a.check first = true := by decide
example : a.check (put first 15 none) = false := by decide
example : a.check (put first 31 (some 8)) = false := by decide
example : a.check (put first 32 (some 8)) = true := by decide
example : accepts [⟨.create 1 11 a, put first 15 none⟩] = false := by decide

-- 内存重叠只用于考察存储有效性。逻辑退出、只撤销独占部分和整段撤销。
def overlapResults :=
  [arena, revoke arena ⟨0, 16, 7⟩, revoke arena a].map fun after =>
    accepts [start, overlap, freeA after]
example : overlapResults = [true, true, false] := by decide
example : accepts [start, overlap, freeA arena, ⟨.use (.slot 1) .read, arena⟩] =
    false := by decide
example : accepts [start, overlap, freeA arena, ⟨.use (.slot 2) .read, arena⟩] =
    true := by decide
example : accepts [start, overlap, freeA (revoke arena a), ⟨.internal, arena⟩] =
    false := by decide

-- 只检查 IR 会放行。新的约束在释放处就发现另一活槽的前半段失效。
example : SHITalgebra.check (erase [start, overlap, freeA (revoke arena a)]) = true := by decide

-- 假设扩容后旧块搬到了 64，原绑定仍指向 0。即使新块 c 自身完整也要拒绝。
def moved := grant (grant vacant ⟨64, 32, 7⟩) c
example : c.check moved = true := by decide
example : accepts [start, ⟨.create 2 22 c, moved⟩] = false := by decide
example : accepts [start, ⟨.create 2 22 c, grant first c⟩, freeA (grant vacant c)] =
    true := by decide
example : accepts [start, ⟨.internal, put first 9 none⟩] = false := by decide
example : accepts [start, ⟨.internal, grant first c⟩] = true := by decide
example : accepts [start, ⟨.use (.slot 1) (.write 42), put first 9 none⟩] = false := by decide

-- 释放以后可以复用同一地址和同一逻辑槽，旧别名仍然失效。
def replacement : Block := ⟨0, 32, 9⟩
def fresh := grant vacant replacement
def reuse : List Proposal :=
  [start, ⟨.use (.slot 1) (.bind 5), first⟩, freeA vacant,
   ⟨.create 1 99 replacement, fresh⟩, ⟨.use (.slot 1) .read, fresh⟩]
example : accepts reuse = true := by decide
example : accepts (reuse ++ [⟨.use (.ref 5) .read, fresh⟩]) = false := by decide
def observed := (SHITalgebra.run (erase reuse)).map fun h =>
  (h.acc, h.epoch 1, h.lookup (.ref 5))
example : observed = some (99, 1, none) := by rfl

end SHITalgebra.StorageTests

namespace SHITalgebra.ArenaTests
open Arena

-- 可用地址 [3, 24)。第一次需要 5 字节填充，第二次需要 3 字节。
def cfg : Config := ⟨3, 21⟩
def pair : List Event := [.alloc 1 11 5 8, .alloc 2 22 8 8]
def executeArena (es : List Event) := Arena.run cfg (start cfg) es
def layout := (executeArena pair).map fun (a, _) =>
  (a.store.block 1, a.store.block 2, a.cursor)

example : layout = some (⟨8, 5, 0⟩, ⟨16, 8, 0⟩, 21) := by rfl
example : (executeArena [.alloc 1 11 17 8]).isNone = true := by decide
example : (executeArena [.alloc 1 11 16 8]).isSome = true := by decide
example : (executeArena [.alloc 1 11 1 0]).isNone = true := by decide
example : (executeArena [.alloc 1 11 1 1, .alloc 1 22 1 1]).isNone = true := by decide
example : (executeArena [.alloc 1 11 1 5]).map (fun (a, _) => (a.store.block 1).base) =
    some 5 := by rfl
example : (executeArena [.alloc 1 0 0 8]).map (fun (a, _) => (a.cursor, a.store.slots)) =
    some (5, [1]) := by rfl

def freeOne := pair ++ [.use (.slot 1) .free]
example : (executeArena freeOne).map (fun (a, _) =>
    (a.cursor, a.store.memory 8, a.store.slots)) = some (21, some 0, [2]) := by rfl
example : (executeArena (freeOne ++ [.alloc 3 0 1 1])).isNone = true := by decide
example : (executeArena (freeOne ++ [.use (.slot 1) .free])).isNone = true := by decide
example : (executeArena (freeOne ++ [.use (.slot 2) .read])).isSome = true := by decide

def old : List Event := [.alloc 1 11 5 8, .use (.slot 1) (.bind 7)]
def reused := old ++ [.reset, .alloc 1 88 5 8]
def readOld : Event := .use (.ref 7) .read
def observe (es : List Event) := do
  let (a, trace) ← executeArena es
  let h ← SHITalgebra.run (Storage.erase trace)
  return (a.cursor, a.generation, a.store.slots, h.acc, h.epoch 1, h.epoch 2, h.lookup (.ref 7))

example : observe (old ++ [readOld]) = some (10, 0, [1], 11, 0, 0, some 1) := by rfl
example : observe (old ++ [.reset]) = some (0, 1, [], 0, 1, 0, none) := by rfl
example : (executeArena reused).map (fun (a, _) => a.store.block 1) = some ⟨8, 5, 1⟩ := by rfl
example : (executeArena (reused ++ [readOld])).isNone = true := by decide
example : (executeArena (reused ++ [.use (.ref 7) (.write 3)])).isNone = true := by decide
example : observe (reused ++ [.use (.slot 1) .read]) =
    some (10, 1, [1], 88, 1, 0, none) := by rfl
example : observe (reused ++ [.use (.slot 1) (.bind 7), readOld]) =
    some (10, 1, [1], 88, 1, 0, some 1) := by rfl

-- 两个活块都释放一次。已单独释放的块跳过。空 Reset 也不重复释放。
example : observe (pair ++ [.reset]) = some (0, 1, [], 0, 1, 1, none) := by rfl
example : observe (freeOne ++ [.reset, .reset]) = some (0, 2, [], 0, 1, 1, none) := by rfl
example : observe [.reset, .reset] = some (0, 2, [], 0, 0, 0, none) := by rfl

def replay (es : List Event) := do
  let (a, trace) ← executeArena es
  let checked ← Storage.run (start cfg).store trace
  return (checked.slots, a.generation, checked.memory 3, checked.memory 23, checked.memory 24)

example : replay (pair ++ [.reset]) = some ([], 1, some 1, some 1, none) := by rfl
example : replay reused = some ([1], 1, some 1, some 1, none) := by rfl
example : replay (freeOne ++ [.reset] ++ pair) =
    some ([2, 1], 1, some 1, some 1, none) := by rfl

end SHITalgebra.ArenaTests

namespace SHITalgebra.ArenaLoopTests
open Arena Arena.Loop ArenaTests

-- 用同一别名写回并读出。末尾 Reset 由包装层追加。
def work : List Event := old ++ [.use (.ref 7) (.write 42), readOld]
def body := work ++ [.reset]
def compiled := checkRound cfg body

example : compiled = some [.create 1 11, .use (.slot 1) (.bind 7),
    .use (.ref 7) (.write 42), .use (.ref 7) .read, .use (.slot 1) .free] := by rfl
example : checkRound cfg [] = some [] := by rfl
example : checkRound cfg [.reset] = some [] := by rfl
example : checkRound cfg (pair ++ [.reset]) = some
    [.create 1 11, .create 2 22, .use (.slot 2) .free, .use (.slot 1) .free] := by rfl
example : checkRound cfg (freeOne ++ [.reset, .reset]) = some
    [.create 1 11, .create 2 22, .use (.slot 1) .free, .use (.slot 2) .free] := by rfl

-- 空清单不足以保证下一轮有容量。反过来，零游标也可能遗漏零长度活槽。
def drifts : List Event := [.alloc 1 0 16 8, .use (.slot 1) .free]
example : (executeArena drifts).map (fun (a, _) => (a.store.slots, a.cursor)) =
    some ([], 21) := by rfl
example : (executeArena (drifts ++ drifts)).isNone = true := by decide
example : checkRound cfg drifts = none := by rfl
example : checkRound cfg [.alloc 1 0 0 1] = none := by rfl
example : checkRound cfg (drifts ++ [.reset]) = some
    [.create 1 0, .use (.slot 1) .free] := by rfl
example : checkRound cfg [.alloc 1 1 17 8, .reset] = none := by rfl
example : checkRound cfg (reused ++ [readOld, .reset]) = none := by rfl
example : checkRound cfg (body ++ [readOld]) = none := by rfl

-- 对照真实 Arena 轨迹、带世代的参考堆和不带世代的执行。
def compare (n : Nat) := do
  let ops ← compiled
  let (a, tr) ← executeArena (rounds body n)
  let h ← SHITalgebra.run (Storage.erase tr)
  let plain := Untagged.iterate ops {} n
  return (a.cursor, a.generation, a.store.slots, h.epoch 1, h.lookup (.ref 7), h.acc, plain.acc)

example : compare 0 = some (0, 0, [], 0, none, 0, 0) := by rfl
example : compare 1 = some (0, 1, [], 1, none, 42, 42) := by rfl
example : compare 5 = some (0, 5, [], 5, none, 42, 42) := by rfl

-- Reset 期间只执行第一条 F，槽 2 已释放，槽 1 仍活着。
def duringReset := do
  let ops ← checkRound cfg (ArenaTests.pair ++ [Event.reset])
  let h ← SHITalgebra.run (ops.take 3)
  let plain := (ops.take 3).foldl Untagged.step {}
  return (h.data 1, h.data 2, plain.data 1, plain.data 2)

example : duringReset = some (some 11, none, 11, 0) := by rfl

-- 直接运行未检查的代码，旧引用可读到新值。安全性必须来自检查。
def stale : List Op := [.create 1 11, .use (.slot 1) (.bind 7), .use (.slot 1) .free,
  .create 1 88, .use (.ref 7) .read]
example : (SHITalgebra.run stale).isNone = true := by decide
example : (stale.foldl Untagged.step {}).acc = 88 := by rfl
example : (checkRound cfg (reused ++ [.use (.slot 1) (.bind 7), readOld, .reset])).isSome =
    true := by decide

end SHITalgebra.ArenaLoopTests

namespace SHITalgebra.Owner.AggregateTests
open Aggregate

-- 名字 1 指向槽 10，名字 2 指向槽 20。两者的数值均不承担资源身份。
def seed : List Creation.Event := [.root 1 10 100 .allocator, .alloc 2 20 42 .value 1]
def packet : Value := .pair (.owned 1) (.variant 0 (.owned 2))
def keepChild : Pattern := .pair .ignore (.variant 0 .bind)
def both : Pattern := .pair .bind (.variant 0 .bind)

def observe (body : List Creation.Event) (v : Value) (pat : Pattern) (fields : Bundle.Fields) := do
  let (out, ops) ← Aggregate.compile {} body v pat fields
  let k ← SHITalgebra.run ops
  return (k.data 10, k.data 20, k.epoch 10, k.epoch 20, out.env 11, out.env 22, k.acc)

-- 没有任何显式访问。空载荷没有清理义务，带资源的错误载荷也要清理。
example : (Aggregate.compile {} [] (.variant 1 .plain) .ignore []).map Prod.snd = some [] := by rfl
example : (Aggregate.compile {} [.root 1 10 7 .value] (.owned 1) .ignore []).map Prod.snd =
    some [.create 10 7, .use (.slot 10) .free] := by rfl
example : observe seed packet .ignore [] = some (none, none, 1, 1, none, none, 0) := by rfl
example : observe seed packet both [] = some (none, none, 1, 1, none, none, 0) := by rfl
example : observe seed (.variant 1 packet) (.variant 1 .ignore) [] =
    some (none, none, 1, 1, none, none, 0) := by rfl
example : observe seed packet (.pair .ignore (.variant 1 .bind)) [] = none := by rfl
example : observe seed packet .bind [] = none := by rfl

-- 逆创建序由真实分配事件决定。交换字段顺序不改变释放顺序。
def order (v : Value) := (Aggregate.compile {} seed v .ignore []).map Prod.snd
example : order packet = some [.create 10 100, .create 20 42,
    .use (.slot 20) .free, .use (.slot 10) .free] := by rfl
example : order (.pair (.variant 0 (.owned 2)) (.owned 1)) = order packet := by rfl
example : observe (seed ++ [.read 2]) packet keepChild [] =
    some (none, none, 1, 1, none, none, 42) := by rfl

-- 构造遗漏、重复、无主和已移出的字段都不能借通配符蒙混过关。
example : order (.owned 2) = none := by rfl
example : order (.pair packet (.owned 2)) = none := by rfl
example : order (.pair packet (.owned 7)) = none := by rfl
example : observe (seed ++ [.move 1 8]) packet .ignore [] = none := by rfl
example : observe (seed ++ [.move 1 8]) (.pair (.owned 8) (.owned 2)) .ignore [] =
    some (none, none, 1, 1, none, none, 0) := by rfl

-- 不能单独返回依赖私有 Arena 的子块，也不能伪造匿名字段的返回绑定。
example : observe seed packet keepChild [(2,22)] = none := by rfl
example : observe seed packet keepChild [(1,11),(2,22)] = none := by rfl
example : observe seed packet both [(1,11),(2,22)] =
    some (some 100, some 42, 0, 0, some 10, some 20, 0) := by rfl
example : observe seed packet (.pair .bind .ignore) [(1,11)] =
    some (some 100, none, 0, 1, some 10, none, 0) := by rfl
-- 同形但槽 20 不依赖槽 10，此时只返回子块合法。
example : observe [.root 1 10 100 .allocator, .root 2 20 42 .value] packet keepChild [(2,22)] =
    some (none, some 42, 1, 0, none, some 20, 0) := by rfl
example : observe [.root 1 10 100 .allocator, .alloc 3 30 0 .allocator 1, .alloc 2 20 42 .value 3]
    (.pair (.owned 1) (.pair (.owned 3) (.owned 2))) (.pair .ignore (.pair .bind .bind))
    [(3,11),(2,22)] = none := by rfl

-- 从调用者传进来的 Arena 留在外层。调用者通过新名字读取子块，最后按依赖清理。
def borrowedArena := do
  let (st, init) ← Creation.compile {} [.root 1 10 0 .allocator] [(1,9)]
  let (next, code) ← Aggregate.compile st [.alloc 2 20 42 .value 9] (.owned 2) .bind [(2,22)]
  let (after, read) ← Creation.compile next [.read 22] []
  let (_, tail) ← Creation.finish after [9,22] []
  let k ← SHITalgebra.run (init ++ code ++ read ++ tail)
  return (next.env 9, next.env 22, k.acc, k.epoch 20, k.epoch 10)
example : borrowedArena = some (some 10, some 20, 42, 1, 1) := by rfl

end SHITalgebra.Owner.AggregateTests

namespace SHITalgebra.Owner.DispatchTests
open Dispatch

-- 成功值持有私有 Arena 和缓冲区。错误既可为空，也可携带自己的资源。
def good : Arm := ⟨AggregateTests.seed, .pair (.owned 1) (.owned 2)⟩
def plain : Arm := ⟨[], .plain⟩
def rich : Arm := ⟨[.root 3 30 91 .value], .owned 3⟩
def request (err : Arm) (policy : Use) := Dispatch.compile {} ⟨good, err⟩ policy
def handle : Handler := ⟨.pair .bind .bind, [(1,11),(2,22)]⟩
def handleError : Handler := ⟨.bind, [(3,33)]⟩
def single : Use := .unpack ⟨some handle, none⟩
def explicitIgnore : Use := .unpack ⟨some handle, some {}⟩
def both : Use := .unpack ⟨some handle, some handleError⟩

-- 请求结果时，另一臂缺失、形状错误或试图传出依赖匿名父槽的子槽，全部拒绝。
example : (request plain single).isSome = false := by rfl
example : (request rich (.unpack ⟨none, some handleError⟩)).isSome = false := by rfl
example : (request plain both).isSome = false := by rfl
example : (request rich (.unpack ⟨some ⟨.pair .ignore .bind, [(2,22)]⟩, some {}⟩)).isSome =
    false := by rfl
-- 整体不用仍检查两个构造器。错误臂遗漏了活资源，不能生成出口。
example : (request {rich with payload := .plain} .ignore).isSome = false := by rfl
example : (Dispatch.compile {} ⟨{good with payload := .plain}, rich⟩ .ignore).isSome =
    false := by rfl

def observe (err : Arm) (policy : Use) (condition : Bool) := do
  let code ← request err policy
  let value ← produce code condition {}
  let k ← consume code value
  let raw := consumePlain code (producePlain code condition {})
  return (value.1, k.epoch 10, k.epoch 20, k.epoch 30, k.data 20, k.data 30,
    raw.data 20, raw.data 30)

example : observe plain .ignore false = some (.err, 0, 0, 0, none, none, 0, 0) := by rfl
example : observe rich .ignore true = some (.ok, 1, 1, 0, none, none, 0, 0) := by rfl
example : observe rich .ignore false = some (.err, 0, 0, 1, none, none, 0, 0) := by rfl
example : observe rich explicitIgnore false = some (.err, 0, 0, 1, none, none, 0, 0) := by rfl
example : observe rich both true = some (.ok, 0, 0, 0, some 42, none, 42, 0) := by rfl
example : observe rich both false = some (.err, 0, 0, 0, none, some 91, 0, 91) := by rfl

-- 复用同一个槽号和载荷，区别只来自枚举标签。成功时交接，失败时清理。
def sameSlot (condition : Bool) := do
  let code ← Dispatch.compile {} ⟨rich, rich⟩ (.unpack ⟨some handleError, some {}⟩)
  let value ← produce code condition {}
  let k ← consume code value
  return (value.1, value.2.data 30, k.data 30, k.epoch 30)
example : sameSlot true = some (.ok, some 91, some 91, 0) := by rfl
example : sameSlot false = some (.err, some 91, none, 1) := by rfl

-- 负对照：人为交换标签会选错清理程序。参考堆拒绝不存在的槽，空清理则会漏掉资源。
def wrongTag (err : Arm) := do
  let code ← request err .ignore
  let (_, h) ← produce code true {}
  let k ← consume code (.err, h)
  return k.data 20
example : wrongTag rich = none := by rfl
example : wrongTag plain = some (some 42) := by rfl

end SHITalgebra.Owner.DispatchTests

namespace SHITalgebra.Owner.SameTagTests
open SameTag

def left : Dispatch.Arm := ⟨[.alloc 3 34 440 .value 1], .owned 3⟩
def right : Dispatch.Arm := ⟨[.alloc 4 34 880 .value 2], .owned 4⟩
def source : Source := ⟨left, right, DispatchTests.rich⟩
def entry := Creation.scan {} SharedScopeTests.roots
def plan (src : Source) := entry >>= fun st => prepare st src

-- 来源和局部名不同。消费端只看到一个逻辑释放槽。
example : (plan source).map (·.order) = some [34] := by rfl
def observe (b condition : Bool) := do
  let p ← plan source
  let (_, start) ← lower empty (SharedScopeTests.roots.map Creation.Event.instr)
  let h ← SHITalgebra.run start
  let value ← Dispatch.produce (p.path b) condition h
  let k ← SameTag.consume p.exits value
  let stripped := SameTag.consumePlain p.exits
    (Dispatch.producePlain (p.path b) condition (Untagged.strip h))
  return (value.1, value.2.data 34, k.epoch 34, k.epoch 30, k.data 12, k.data 45,
    k.epoch 12, k.epoch 45, stripped.data 34, stripped.data 30)

example : observe true true = some (.ok, some 440, 1, 0, some 1, some 2, 0, 0, 0, 0) := by rfl
example : observe false true = some (.ok, some 880, 1, 0, some 1, some 2, 0, 0, 0, 0) := by rfl
example : observe true false = some (.err, none, 0, 1, some 1, some 2, 0, 0, 0, 0) := by rfl
example : observe false false = observe true false := by rfl

-- 生成相同的 F 不能推出可硬编码同一个分配器。
def links (arm : Dispatch.Arm) := do
  let st ← entry
  let mid ← Creation.scan st arm.body
  return mid.history.links
example : links left = some [(34,12)] := by rfl
example : links right = some [(34,45)] := by rfl
example : ¬ ∃ provider, Routes [(34,12)] [34] provider ∧ Routes [(34,45)] [34] provider :=
  provider_conflict (s := 34) (a := 12) (b := 45) (by simp) (by simp) (by simp) (by decide)

-- 即使都能清空，同一对槽的相反依赖也禁止共用出口。
def ab : Dispatch.Arm := ⟨[.root 7 71 1 .allocator, .alloc 8 81 2 .allocator 7],
    .pair (.owned 7) (.owned 8)⟩
def ba : Dispatch.Arm := ⟨[.root 8 81 2 .allocator, .alloc 7 71 1 .allocator 8],
    .pair (.owned 7) (.owned 8)⟩
example : (plan ⟨ab, ab, DispatchTests.plain⟩).map (·.order) = some [81,71] := by rfl
example : (plan ⟨ba, ba, DispatchTests.plain⟩).map (·.order) = some [71,81] := by rfl
example : (plan ⟨ab, ba, DispatchTests.plain⟩).isSome = false := by rfl
example : (plan {source with right := ⟨[.alloc 4 35 880 .value 2], .owned 4⟩}).isSome =
    false := by rfl
example : (plan {source with right := {right with payload := .plain}}).isSome = false := by rfl
example : (plan {source with failure := {DispatchTests.rich with payload := .plain}}).isSome =
    false := by rfl
example : CommonExit.mergeFrees [.use (.slot 34) .read] [.use (.slot 34) .read] = none := by rfl
example : CommonExit.mergeFrees [] [] = some [] := by rfl

end SHITalgebra.Owner.SameTagTests
