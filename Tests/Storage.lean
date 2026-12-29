import Tests.Creation

namespace SHITalgebra.Storage.PartitionTests
open Partition

def whole : Block := ⟨3, 8, 17⟩
def seed : State := { memory := grant (fun _ => none) whole }
def first := issue whole seed 1 70 (left whole 4)
def second := first.bind fun st => issue whole st 2 80 (right whole 4)
def reverseOrder := do
  let st ← issue whole seed 2 80 (right whole 4)
  issue whole st 1 70 (left whole 4)

example : second.isSome = true := by decide
example : reverseOrder.isSome = true := by decide
example : (first.map fun st => (available st whole, available st (right whole 4))) =
    some (false, true) := by decide
example : (first.bind fun st => issue whole st 2 80 ⟨6, 5, 17⟩).isSome = false := by decide
example : (first.bind fun st => issue whole st 1 80 (right whole 4)).isSome = false := by decide
example : (issue whole seed 2 80 ⟨3, 9, 17⟩).isSome = false := by decide
example : (issue whole seed 2 80 ⟨3, 4, 18⟩).isSome = false := by decide
example : (issue whole seed 2 80 ⟨12, 0, 17⟩).isSome = false := by decide
example : (issue whole seed 2 80 ⟨11, 0, 17⟩).isSome = true := by decide

-- 归还左半段可重用这个洞，右半段仍活着，整段申请仍会失败。
def hole := second.bind fun st => step st ⟨.use (.slot 1) .free, st.memory⟩
example : (hole.bind fun st => issue whole st 3 90 (left whole 4)).isSome = true := by decide
example : (hole.bind fun st => issue whole st 3 90 whole).isSome = false := by decide

-- 只写游标不会清除任何引用。通用 F 后立即在同一存储上重建同槽。
def reuse (len : Nat) (cleanup : Bool) := do
  let st ← issue whole seed 1 7 (left whole len)
  let held ← step st ⟨.use (.slot 1) (.bind 9), st.memory⟩
  let mid ← if cleanup then run held (releases held) else some held
  let again := issue whole mid 1 99 (left whole len)
  return (available mid whole, mid.table.live 1,
    (mid.table.step (.use (.ref 9) .read)).isSome, again.isSome,
    (again.bind fun last => last.table.step (.use (.ref 9) .read)).isSome)

example : reuse 4 false = some (false, true, true, false, false) := by decide
example : reuse 4 true = some (true, false, false, true, false) := by decide
example : reuse 0 false = some (true, true, true, false, false) := by decide
example : reuse 0 true = some (true, false, false, true, false) := by decide

-- 地址 3 开始，按 8 对齐后的 [8,11) 留出 5 字节。通用规则也允许回填。
def alignedGap := do
  let c : Arena.Config := ⟨3, 8⟩
  let a := Arena.start c
  let b ← Arena.alloc c a 1 70 3 8
  let st ← issue (Arena.region c a) a.store 1 70 (b.store.block 1)
  let final ← issue (Arena.region c a) st 2 80 ⟨3, 5, 0⟩
  return ((final.block 1).base, (final.block 2).base, final.slots)

example : alignedGap = some (8, 3, [2, 1]) := by decide

end SHITalgebra.Storage.PartitionTests

namespace SHITalgebra.Storage.PositiveTests
open Partition PartitionTests

-- 相同的非空父区间，按每个新建子块自己的字节数判断。
def request (size : Nat) : Proposal :=
  ⟨.create 1 7 (left whole size), seed.memory⟩

example : whole.size = 8 ∧ (step seed (request 0)).isSome = true ∧
    positiveRequest (request 0) = false := by decide
example : positiveRequest (request 1) = true := by decide
example : positiveRequest (request 9) = true ∧ (step seed (request 9)).isSome = false := by decide
example : positiveRequest ⟨.use (.slot 1) .free, seed.memory⟩ = true := by decide
example : [request 1, request 0].all positiveRequest = false := by decide

-- 仅在两端观察。申请后不能回收整段，F 后又可用。
def sample := do
  let used ← step seed (request 1)
  let done ← run used (releases used)
  return (available used whole, used.slots, available done whole, done.slots)

example : sample = some (false, [1], true, []) := by decide

end SHITalgebra.Storage.PositiveTests

namespace SHITalgebra.Owner.SplitTests
open Split

-- 基址刻意不取零。子视图用相对下标，实际事件用绝对地址。
def root := single 1 ⟨100, 8, 17⟩
def mid : Pieces := middle 8 2 6 2
def both : Pieces := [(some 2, 4), (some 3, 4)]
def accepts (pieces : Pieces) (body : Code) : Bool :=
  (compile root (.split 1 pieces body)).isSome

example : (enter root 1 mid).map (fun e => (e 1, e 2)) =
    some (.suspended, .active ⟨102, 4, 17⟩) := by decide
example : [100,101,102,105,106,107].map (fun a => route 100 a mid) =
    [none, none, some 2, some 2, none, none] := by decide
example : accepts mid (.access 2 3 .read) = true := by decide
example : accepts mid (.access 2 4 .read) = false := by decide
example : accepts mid (.access 1 0 .read) = false := by decide
example : accepts mid (.access 1 7 (.write 9)) = false := by decide
example : accepts mid (.split 1 both (.access 3 0 .read)) = false := by decide
example : accepts both (.seq (.access 2 3 (.write 3)) (.access 3 0 (.write 4))) = true := by decide
example : accepts both (.access 2 4 (.write 4)) = false := by decide

-- 缺口必须显式留给匿名段。空视图允许存在，无可读写的下标。
example : accepts [(some 2,7)] (.access 2 0 .read) = false := by decide
example : accepts [(some 2,5),(some 3,4)] (.access 2 0 .read) = false := by decide
example : accepts [(some 2,4),(some 2,4)] (.access 2 0 .read) = false := by decide
example : accepts [(some 1,8)] (.access 1 0 .read) = false := by decide
example : (enter root 1 (middle 8 6 2 2)).isSome = false := by decide
example : (enter root 1 (middle 8 2 9 2)).isSome = false := by decide
example : (enter root 1 (middle 8 8 8 2)).map (· 2) = some (.active ⟨108,0,17⟩) := by decide
example : accepts (middle 8 3 3 2) (.access 2 0 .read) = false := by decide
example : accepts (middle 8 3 3 2) (.access 1 0 .read) = false := by decide

-- 只暂停被拆分的路径，另一臂可以继续写。逐层恢复后按原相对下标读取。
def inner : Pieces := middle 4 1 3 4
def nestedWrites : Code :=
  .seq (.split 1 both <|
    .seq (.split 2 inner <|
      .seq (.access 4 1 (.write 42)) (.access 3 0 (.write 88)))
      (.access 2 2 .read))
    (.access 1 4 .read)

example : compile root nestedWrites = some
    [⟨102, .write 42⟩, ⟨104, .write 88⟩, ⟨102, .read⟩, ⟨104, .read⟩] := by decide
example : (Split.run root nestedWrites).map (fun b => (b.data 102, b.data 104, b.acc)) =
    some (42, 88, 88) := by decide
example : accepts both (.split 2 inner (.access 1 7 .read)) = false := by decide
example : accepts both (.split 2 inner (.access 2 0 .read)) = false := by decide
example : accepts both (.split 2 (middle 4 1 3 1) (.access 1 0 .read)) = false := by decide
example : accepts both (.split 2 (middle 4 1 3 3) (.access 3 0 .read)) = false := by decide
example : accepts both (.seq (.split 2 inner (.access 4 0 .read)) (.access 4 0 .read)) =
    false := by decide
example : (compile root (.seq nestedWrites (.access 2 0 .read))).isSome = false := by decide
example : (compile root (.seq nestedWrites nestedWrites)).isSome = true := by decide

def middleWrites : Code :=
  .seq (.split 1 mid <| .split 2 inner (.access 4 1 (.write 77))) (.access 1 4 .read)

example : (Split.run root middleWrites {data := fun _ => 7}).map
    (fun b => (b.data 100, b.data 104, b.data 107, b.acc)) = some (7,77,7,77) := by decide

end SHITalgebra.Owner.SplitTests

namespace SHITalgebra.Owner.SharedViewTests
open SharedView

def root := start 1 ⟨100, 8, 17⟩
def overlap (body : Code) : Code := .share 1 2 0 6 (.share 1 3 2 8 body)
def reads := overlap (.seq (.access 2 3 .read) (.seq (.access 3 1 .read) (.access 1 3 .read)))
def allowed (body : Code) := (SharedView.compile root body).isSome

-- 部分重叠、完全重叠和从子视图继续借出。三个名字都指向绝对地址 103。
example : SharedView.compile root reads = some [⟨103, .read⟩, ⟨103, .read⟩, ⟨103, .read⟩] :=
  by decide
example : allowed (.share 1 2 0 8 (.share 1 3 0 8 (.access 2 7 .read))) = true := by decide
example : SharedView.compile root (.share 1 2 2 6 (.share 2 3 1 3 (.access 3 1 .read))) =
    some [⟨104, .read⟩] := by decide
example : allowed (.share 1 2 2 6 (.share 2 3 1 5 (.access 3 0 .read))) = false := by decide
example : allowed (.share 1 2 3 2 (.access 1 0 .read)) = false := by decide
example : allowed (.share 1 2 0 9 (.access 1 0 .read)) = false := by decide
example : allowed (overlap (.access 2 6 .read)) = false := by decide
example : allowed (overlap (.access 3 6 .read)) = false := by decide
example : allowed (overlap (.access 3 1 (.write 1))) = false := by decide
example : allowed (overlap (.access 2 0 (.write 1))) = false := by decide
example : allowed (.share 1 2 2 6 (.access 1 7 (.write 1))) = false := by decide
example : allowed (.share 1 2 2 6 (.access 1 7 .read)) = true := by decide
example : allowed (.share 1 2 8 8 (.access 1 0 .read)) = true := by decide
example : allowed (.share 1 2 8 8 (.access 2 0 .read)) = false := by decide
example : allowed (.share 1 2 8 8 (.access 1 0 (.write 1))) = false := by decide
example : allowed (.share 1 1 0 8 (.access 1 0 .read)) = false := by decide
example : allowed (overlap (.share 2 3 0 1 (.access 3 0 .read))) = false := by decide

-- 子层退出只恢复父层已有权限。不能从只读名重新拆出独占段。
example : allowed (.share 1 2 0 8 (.seq (.share 2 3 1 4 (.access 3 0 .read))
    (.access 1 0 (.write 8)))) = false := by decide
example : allowed (.share 1 2 0 8 (.split 1 [(some 3,8)] (.access 3 0 .read))) = false := by decide
example : allowed (.share 1 2 0 8 (.split 2 [(some 3,8)] (.access 3 0 .read))) = false := by decide
example : allowed (.seq reads (.access 2 0 .read)) = false := by decide
example : allowed (.seq reads (.access 1 0 (.write 8))) = true := by decide
example : allowed (.seq reads reads) = true := by decide

-- 左半段共享时，右半段仍可独占拆分。冻结的根和已借出的名字不能被占用。
def mixed (body : Code) : Code :=
  .split 1 SplitTests.both (.share 2 4 1 3 body)

def siblings := mixed <| .seq (.access 4 0 .read) <|
  .seq (.split 3 [(some 5,4)] (.access 5 0 (.write 99))) (.access 2 1 .read)

example : (SharedView.run root siblings {data := fun _ => 7}).map
    (fun b => (b.data 101, b.data 104, b.acc)) = some (7,99,7) := by decide
example : allowed (mixed (.share 1 5 1 2 (.access 5 0 .read))) = false := by decide
example : allowed (mixed (.split 3 [(some 4,4)] (.access 4 0 .read))) = false := by decide
example : allowed (mixed (.share 3 1 0 1 (.access 1 0 .read))) = false := by decide
example : allowed (mixed (.access 2 3 (.write 0))) = false := by decide

end SHITalgebra.Owner.SharedViewTests

namespace SHITalgebra.Owner.ViewRowsTests

private def events := ViewRows.compile (ViewRows.start 1 ⟨100,8,17⟩)
private def halves : Split.Pieces := [(some 2,4),(some 3,4)]

-- 相同的字节访问，直接共享会冻结整个来源，先拆分则可写右段。
example : events (.share 1 4 0 4 (.access 1 6 (.write 9))) = none := by rfl
example : events (.split 1 halves (.share 2 4 0 4
    (.seq (.access 4 3 .read) (.access 3 2 (.write 9))))) =
    some [⟨103,.read⟩,⟨106,.write 9⟩] := by rfl
example : events (.split 1 halves (.share 2 4 0 4 (.access 4 4 .read))) = none := by rfl
example : events (.share 1 2 4 4 (.access 1 6 (.write 9))) = none := by rfl

-- 重叠读者可以访问同一字节。转借按相对下标定位，不能扩大范围。
example : events (.share 1 2 0 6 (.share 1 3 2 8
    (.seq (.access 2 3 .read) (.access 3 1 .read)))) =
    some [⟨103,.read⟩,⟨103,.read⟩] := by rfl
example : events (.share 1 2 2 6 (.share 2 3 1 4 (.access 3 0 .read))) =
    some [⟨103,.read⟩] := by rfl
example : events (.share 1 2 2 6 (.share 2 3 1 5 .skip)) = none := by rfl
example : events (.share 1 2 0 4 (.access 2 0 (.write 9))) = none := by rfl

-- 暂停的父名既不可读也不可重新绑定。另一段继续拆分不影响已有读者。
example : events (.split 1 halves (.access 1 0 .read)) = none := by rfl
example : events (.split 1 halves (.share 2 1 0 4 .skip)) = none := by rfl
example : events (.seq (.split 1 halves (.share 2 4 0 4
    (.split 3 [(some 5,2),(none,2)] (.seq (.access 4 3 .read) (.access 5 0 (.write 9))))))
    (.access 1 3 (.write 7))) =
    some [⟨103,.read⟩,⟨104,.write 9⟩,⟨103,.write 7⟩] := by rfl

end SHITalgebra.Owner.ViewRowsTests

namespace SHITalgebra.Owner.OwnedPartsTests
open OwnedParts

private def root : Parts := put (fun _ => none) 1 (some ⟨8,⟨100,8,17⟩⟩)
private theorem root_all : Covers [1] root := by
  intro x p h
  simp [root, put] at h
  simp [h.1]

private def divided := (cut root 1 2 3 4).get (by rfl)
private theorem divided_all : Covers [2,3,1] divided :=
  root_all.cut (x := 1) (k := 4) rfl
private def one := (dropPart divided 2).get (by rfl)
private theorem one_all : Covers [2,3,1] one := divided_all.drop (x := 2) rfl
private def done := (dropPart one 3).get (by rfl)
private theorem done_all : Covers [2,3,1] done := one_all.drop (x := 3) rfl
private def alloc : Table := {live := fun s => s == 8}

-- 拆分消耗原名，分界字节只交给右段。两个正长度的 Own 才能独立退出。
example : divided 1 = none := by rfl
example : byteEnv divided 103 2 = some 8 := by rfl
example : byteEnv divided 104 2 = none := by rfl
example : byteEnv divided 104 3 = some 8 := by rfl
example : cut root 1 2 3 0 = none := by rfl
example : cut root 1 2 3 8 = none := by rfl
example : cut root 1 2 2 4 = none := by rfl
example : cut root 1 1 3 4 = none := by rfl
example : merge divided 2 3 1 = some root := cut_merge (k := 4) rfl
example : merge divided 3 2 1 = none := by rfl

-- 左段退出后，读右段仍可解析。严禁重复退出、补回已死段或提前回收整块。
example : one 2 = none := by rfl
example : resolve (byteEnv one 106) (.read 3) =
    some (byteEnv one 106, [.use (.slot 8) .read]) := by rfl
example : dropPart one 2 = none := by rfl
example : merge one 2 3 1 = none := by rfl
example : release divided_all alloc 8 = none := by rfl
example : release one_all alloc 8 = none := by rfl
example : (release done_all alloc 8).isSome = true := by rfl
example : (release done_all alloc 8).bind (fun t => release done_all t 8) = none := by rfl

-- 相邻且 backing 相同仍可能来自两次分配。仅改变右段来源。
private def adjacent (s : Slot) : Parts :=
  put divided 3 (some ⟨s,⟨104,4,17⟩⟩)
example : (merge (adjacent 8) 2 3 1).isSome = true := by rfl
example : merge (adjacent 9) 2 3 1 = none := by rfl

-- 右段继续拆分。合并相邻的两段不要求它们曾在同一次 cut 中产生。
private def thirds := (cut divided 3 4 5 2).get (by rfl)
example : merge thirds 2 5 1 = none := by rfl
example : ((merge thirds 2 4 1).bind fun e => e 1) = some ⟨8,⟨100,6,17⟩⟩ := by rfl

end SHITalgebra.Owner.OwnedPartsTests

namespace SHITalgebra.TaskRowsTests
open TaskLoans TaskRows

private def a := Source.localSlot 1
private def b := Source.localSlot 2
private def both : Links := [(10,a),(10,b),(20,a)]
private def clear (xs : Links) (s : Source) := Owner.SharedRows.free (rows xs) (key s)

example : holders both a = [10,20] := by rfl
example : holders both b = [10] := by rfl
example : holders (retire both 10) a = [20] := by rfl
example : holders (retire both 10) b = [] := by rfl
example : clear (retire both 10) a = false := by rfl
example : clear (retire both 10) b = true := by rfl
example : clear (retire (retire both 10) 20) a = true := by rfl
example : clear (retire (transfer both 10 30) 10) b = false := by rfl
example : clear (retire (transfer both 10 30) 30) b = true := by rfl
example : clear [(10,.inherited 1)] a = true := by rfl
example : clear [(10,.inherited 1)] (.inherited 1) = false := by rfl
example : clear (retire [(10,a),(10,a)] 10) a = true := by rfl

-- 只有当前冻结状态相同。丢掉句柄与来源的对应关系，就无法处理下一次等待。
private def direct : Links := [(10,a),(20,b)]
private def swapped : Links := [(20,a),(10,b)]
example : rows direct = rows swapped := by rfl
example : clear (retire direct 10) a = true := by rfl
example : clear (retire swapped 10) a = false := by rfl

end SHITalgebra.TaskRowsTests

namespace SHITalgebra.Owner.ViewLifetimeTests
open ViewLifetime

-- 两个独立所有者，1 的固定存储为 [100,108)，2 用于检查交接是否真实保留。
def env : Env := put (put empty 1 (some 10)) 2 (some 20)
def heap : Heap := {data := put (put (fun _ => none) 10 (some 7)) 20 (some 9)}
def store : Storage.State :=
  { table := project heap, slots := [10,20]
    block := fun s => if s = 10 then ⟨100,8,17⟩ else ⟨200,4,18⟩
    memory := Storage.grant (Storage.grant (fun _ => none) ⟨100,8,17⟩) ⟨200,4,18⟩ }

theorem owns : OwnOK env store.table := by
  constructor
  · intro s
    change (heap.data s).isSome = true ↔ _
    simp only [heap, env, put, empty]
    by_cases a : s = 10
    · exact ⟨fun _ => ⟨1, by simp [a]⟩, fun _ => by simp [a]⟩
    by_cases b : s = 20
    · exact ⟨fun _ => ⟨2, by simp [b]⟩, fun _ => by simp [b]⟩
    simp [a, b]
    grind
  · intro x y s
    simp only [env, put, empty]
    grind

theorem valid : Storage.Valid store := by
  intro s live
  obtain ⟨x, hx⟩ := (owns.cover s).mp live
  have choices : s = 10 ∨ s = 20 := by simp only [env, put, empty] at hx; grind
  rcases choices with rfl | rfl <;> exact (Storage.Block.check_iff _ _).mp (by decide)

def accept (c : Code) := (prepare store env 1 c).isSome
def read (x : Name) : Code := .access x 0 .read
def shared (body : Code) := Code.share 1 3 0 4 body
def middle (body : Code) := Code.split 1 (Split.middle 8 2 6 3) body

-- 只看出口会误放的两条路径。对照确认相同的所有者操作单独执行均合法。
def roundTrip : Code := .seq (.owner (.move 1 4)) (.owner (.move 4 1))
def replace : Code := .seq (.owner (.free 1)) (.owner (.create 1 10 7))
example : (evalWith Heap.step env heap [.move 1 4, .move 4 1]).isSome = true := by decide
example : (evalWith Heap.step env heap [.free 1, .create 1 10 7]).isSome = true := by decide
example : accept (shared (.seq (read 3) (.seq roundTrip (read 3)))) = false := by decide
example : accept (middle (.seq (read 3) (.seq replace (read 3)))) = false := by decide
example : accept (shared (read 1)) = true := by decide
example : accept (middle (read 1)) = false := by decide
example : accept (shared (.owner (.free 1))) = false := by decide
example : accept (middle (.owner (.move 1 4))) = false := by decide
example : accept (middle (.owner (.read 1))) = false := by decide
example : accept (shared (.owner (.write 1 88))) = false := by decide
example : accept (shared (.owner (.move 2 3))) = false := by decide
example : accept (shared (.owner (.free 3))) = false := by decide
example : accept (middle (.owner (.create 3 40 9))) = false := by decide
example : accept (middle (.owner (.create 4 10 9))) = false := by decide
example : accept (.share 1 2 0 8 (read 2)) = false := by decide
example : accept (.split 1 [(some 2,8)] (read 2)) = false := by decide
example : accept (.share 1 3 8 8 (.owner (.move 1 4))) = false := by decide
example : accept (.split 1 [(none,8)] (.owner (.free 1))) = false := by decide
example : accept (middle (.share 3 4 1 3 (.owner (.free 1)))) = false := by decide
example : accept (shared (.share 3 4 1 3 (.owner (.move 1 5)))) = false := by decide
example : (prepare store env 5 (shared (read 3))).isSome = false := by decide
example : (prepare {store with table := {}} env 1 (shared (read 3))).isSome = false := by decide

-- 读写与交接交错。共享退出后恢复子段的写权，释放另一资源不影响根。
def mixed := middle <| .seq (.access 3 1 (.write 42)) <|
  .seq (.share 3 4 1 3 <| .seq (read 4) <| .seq (.owner (.move 2 5)) (read 4)) <|
  .seq (.owner (.free 5)) (.access 3 1 (.write 88))

def result := do
  let trace ← prepare store env 1 mixed
  let last ← play ⟨env, heap, {}⟩ trace
  let (after, k) ← evalWith Heap.step last.env last.heap [.move 1 3, .free 3]
  return (last.data.acc, last.data.data 103, last.env 1, last.heap.epoch 10,
    last.heap.epoch 20, after 3, k.epoch 10)

example : accept mixed = true := by decide
example : result = some (42,88,some 10,0,1,none,1) := by rfl
example : accept (shared (.seq (.owner (.move 2 5)) (read 1))) = true := by decide
example : accept (shared (.seq (.owner (.move 2 5)) (.owner (.free 2)))) = false := by decide
example : accept (shared (.seq (.owner (.move 2 5)) (.share 3 5 0 1 (read 5)))) =
    false := by decide

end SHITalgebra.Owner.ViewLifetimeTests

namespace SHITalgebra.Storage.PinnedTests
open ArenaTests

-- old 由 Arena 真正分配槽 1 和别名 7。子块为 [8,13)，共享 [9,11)。
def env := put Owner.empty 10 (some 1)
def view : Owner.ViewLifetime.Code :=
  .share 10 11 1 3 (.seq (.access 11 0 .read) (.access 11 1 .read))

def between (ps : List Proposal) : List Pinned.Event :=
  [.inr ⟨9, .read⟩] ++ ps.map Sum.inl ++ [.inr ⟨10, .read⟩]

def inspect (a : Arena.State) (ps : List Proposal) := do
  let events ← Owner.ViewLifetime.prepare a.store env 10 view
  let es := between ps
  guard (Pinned.accesses es = Owner.ViewLifetime.bytes events)
  Pinned.check a.store env 10 (Owner.ViewLifetime.views view) es

def scenario (actions : List Arena.Event) := do
  let (a, _) ← executeArena old
  let (_, trace) ← Arena.run cfg a actions
  let out ← inspect a trace
  return (out.slots, out.memory 9, out.table.refs 7)

-- 新分配正好用完剩余容量。随后释放兄弟块仍保留原借用。
def allocate := Arena.Event.alloc 2 22 8 8
example : scenario [allocate] = some ([2,1], some 0, some 1) := by rfl
example : scenario [allocate, .use (.slot 2) .free] = some ([1], some 0, some 1) := by rfl
example : (scenario [.reset]).isNone = true := by decide
example : (scenario [allocate, .reset]).isNone = true := by decide
example : (scenario [.use (.ref 7) .free]).isNone = true := by decide
example : (scenario [.reset, .alloc 1 88 5 8]).isNone = true := by decide

-- 对照原始存储检查。直接释放后立即在原槽、原地址、原底层实例重建，
-- 仅凭出口存活及地址相等无法识别借用已经中断。
def compare (make : Arena.State → List Proposal) := do
  let (a, _) ← executeArena old
  let ps := make a
  return ((Storage.run a.store ps).isSome, (inspect a ps).isSome)

def replace (a : Arena.State) : List Proposal :=
  [⟨.use (.ref 7) .free, a.store.memory⟩, ⟨.create 1 88 (a.store.block 1), a.store.memory⟩]
example : compare replace = some (true, false) := by decide
example : compare Arena.releases = some (true, false) := by decide
example : compare (Arena.resetTrace cfg) = some (true, false) := by decide
example : compare (fun a => [⟨.create 2 11 ⟨12, 1, 0⟩, a.store.memory⟩]) =
    some (true, false) := by decide
example : compare (fun a => [⟨.use (.ref 7) (.write 99), a.store.memory⟩]) =
    some (true, false) := by decide

-- 即使视图只读 9 和 10，也要保护整个活槽。13 是第一个可撤销的字节。
def revokeByte (i : Nat) := compare fun a => [⟨.internal, revoke a.store.memory ⟨i,1,0⟩⟩]
example : revokeByte 12 = some (false, false) := by decide
example : revokeByte 13 = some (true, true) := by decide
example : compare (fun a => [⟨.internal, grant a.store.memory ⟨9,1,1⟩⟩]) =
    some (false, false) := by decide

-- 直接从父操作检查入口测试视图投影，调换顺序、越权写和漏掉访问都拒绝。
def accepts (es : List Pinned.Event) := (executeArena old).any fun (a, _) =>
  (Pinned.check a.store env 10 (Owner.ViewLifetime.views view) es).isSome
example : accepts (between []) = true := by decide
example : accepts [.inr ⟨10,.read⟩, .inr ⟨9,.read⟩] = false := by decide
example : accepts [.inr ⟨9,.write 1⟩, .inr ⟨10,.read⟩] = false := by decide
example : accepts [.inr ⟨9,.read⟩] = false := by decide

-- 空子视图没有字节事件。整块借用结束前仍不能重置，结束后立即可以。
def emptyView := do
  let (a, _) ← executeArena old
  let body := Owner.SharedView.Code.share 10 11 5 5 .skip
  let trace := Arena.resetTrace cfg a
  let exit ← Pinned.check a.store env 10 body []
  return ((Pinned.check a.store env 10 body (trace.map Sum.inl)).isSome,
    (Storage.run exit trace).isSome)
example : emptyView = some (false, true) := by decide

end SHITalgebra.Storage.PinnedTests

namespace SHITalgebra.Storage.ProtectionTests
open ArenaTests
open Protection (Code batch)

-- 两个活槽为 [8,13) 与 [16,20)，别名 7、8 分别指向槽 1、2。
def pairWithRefs := executeArena (old ++ [.alloc 2 22 4 8, .use (.slot 2) (.bind 8)])

def release (a : Arena.State) (src : Place) : Code :=
  .act ⟨.use src .free, a.store.memory⟩

def third (a : Arena.State) := Code.act (Arena.request cfg a 3 33 4 4)

def observe (make : Arena.State → Code) := do
  let (a, initial) ← pairWithRefs
  let program := make a
  let out ← Protection.check [] a.store program
  -- 从空堆重放同一段擦除结果，独立观察旧别名是否还可用。
  let heap ← SHITalgebra.run (Storage.erase (initial ++ Protection.erase program))
  return (out.slots, heap.lookup (.ref 7), heap.lookup (.ref 8), heap.data 3)

def nested (a : Arena.State) : Code :=
  .scope 1 (.seq (.scope 2 (third a)) (release a (.ref 8)))

example : observe nested = some ([3,1], some 1, none, some 33) := by rfl
example : observe (fun a => .seq (nested a) (release a (.ref 7))) =
    some ([3], none, none, some 33) := by rfl
example : observe (fun a => .scope 2 (.scope 1 (third a))) =
    some ([3,2,1], some 1, some 2, some 33) := by rfl

-- 在内层结束前释放任一槽均失败。内层结束后仍不能释放外层槽。
def during (src : Place) := observe fun a => .scope 1 (.scope 2 (release a src))
example : (during (.slot 1)).isNone = true := by decide
example : (during (.ref 8)).isNone = true := by decide
example : (observe fun a => .scope 1 (.seq (.scope 2 .skip) (release a (.ref 7)))).isNone =
    true := by decide

-- 不能把重复借出当成一次全局插入和删除。
def twice (a : Arena.State) : Code := .scope 1 (.seq (.scope 1 .skip) (release a (.ref 7)))
example : (observe twice).isNone = true := by decide
example : observe (fun a => .seq (.scope 1 (.scope 1 .skip)) (release a (.ref 7))) =
    some ([2], none, some 2, none) := by rfl
example : (observe fun _ => .scope 3 .skip).isNone = true := by decide
example : (observe fun a => .seq (nested a) (.scope 2 .skip)).isNone = true := by decide

-- 空入口仍检查内部的借用，不能只检查入口列表。重置可以放到两层都退出之后。
def drain (a : Arena.State) := batch (Arena.resetTrace cfg a)
example : (observe fun a => .scope 1 (.scope 2 (drain a))).isNone = true := by decide
example : (observe fun a => .scope 1 (.seq (.scope 2 .skip) (drain a))).isNone = true := by decide
example : observe (fun a => .seq (.scope 1 (.scope 2 .skip)) (drain a)) =
    some ([], none, none, none) := by rfl
example : (observe fun a => .scope 2 (.scope 1 (batch (PinnedTests.replace a)))).isNone =
    true := by decide

-- 逐字节撤销。两个块之间的空隙可以改变，但每一块的边界都要守住。
def revokeAt (addr : Nat) := (observe fun a =>
  .scope 1 (.scope 2 (.act ⟨.internal, revoke a.store.memory ⟨addr,1,0⟩⟩))).isSome
example : [12,13,15,16,19,20].map revokeAt = [false,true,true,false,false,true] := by decide

end SHITalgebra.Storage.ProtectionTests

namespace SHITalgebra.Storage.IndependentTests
open Independent (Request)

def env := put (put Owner.empty 1 (some 1)) 2 (some 2)
def write (x : Owner.Name) (i v : Nat) : Request := ⟨x, .access x i (.write v)⟩

-- 入口由普通存储检查构造。即使只使用两个块各自的首字节，也要拒绝根区间重叠。
def boundary (base : Nat) := do
  let region : Block := ⟨base, 16, 7⟩
  let st ← Storage.run {} [StorageTests.start, ⟨.create 2 22 region, grant StorageTests.first region⟩]
  return (checkAll st, (Independent.check st env [write 1 0 3, write 2 0 7] .skip).isSome)

example : boundary 0 = some (true, false) := by decide
example : boundary 16 = some (true, false) := by decide
example : boundary 31 = some (true, false) := by decide
example : boundary 32 = some (true, true) := by decide
example : boundary 33 = some (true, true) := by decide

-- 从空表进入检查，不能先制造重叠再释放以伪装成合法出口。
def builds (ps : List Proposal) :=
  (Independent.check {} Owner.empty [] (Protection.batch ps)).isSome
example : builds [StorageTests.start, StorageTests.overlap] = false := by decide
example : builds [StorageTests.start, StorageTests.overlap, StorageTests.freeA StorageTests.arena] =
    false := by decide
example : builds [StorageTests.start, StorageTests.freeA StorageTests.first, StorageTests.start] =
    true := by decide

-- 两个相邻根 [100,108) 和 [108,116) 取自同一实例。
def adjacent :=
  let m := grant StorageTests.vacant ⟨100,16,17⟩
  Storage.run {memory := m} [⟨.create 1 0 ⟨100,8,17⟩,m⟩, ⟨.create 2 0 ⟨108,8,17⟩,m⟩]

def observe (requests : List Request) (bindings : Owner.Env := env) : Option (List (List Nat)) := do
  let st ← adjacent
  let (groups, _) ← Independent.check st bindings requests .skip
  return groups.map fun (g : Independent.Group) => g.events.map Owner.Split.Event.addr

def readers : Request := ⟨1, Owner.SharedViewTests.reads⟩
def siblings : Request := ⟨1, Owner.SharedViewTests.siblings⟩
def frozen : Request := ⟨1, Owner.SharedViewTests.overlap (.access 1 3 (.write 8))⟩

example : observe [readers, write 2 0 5] = some [[103,103,103],[108]] := by decide
example : observe [siblings, write 2 0 5] = some [[101,104,101],[108]] := by decide
example : observe [write 1 7 8, write 2 0 5] = some [[107],[108]] := by decide
example : observe [write 1 8 8, write 2 0 5] = none := by decide
example : observe [frozen, write 2 0 5] = none := by decide
-- 两个名字解析到同一槽，也不能借两份根环境绕过冻结。
example : observe [readers, write 1 3 5] = none := by decide
example : observe [readers, write 2 3 5] (put env 2 (some 1)) = none := by decide
example : observe [write 3 0 5] = none := by decide
example : observe [⟨3,.skip⟩] (put env 3 (some 3)) = none := by decide

-- 两个真实 Arena 根分别共享读和独占写。第三块可以分配，任一根都不能被释放。
def mixed (body : Arena.State → Protection.Code) := do
  let (a, _) ← ProtectionTests.pairWithRefs
  let r : Request := ⟨1,.share 1 9 1 3 (.access 9 0 .read)⟩
  let (groups, out) ← Independent.check a.store env [r, write 2 3 55] (body a)
  let bytes := (groups.flatMap Independent.Group.events).foldl Owner.Split.apply {}
  return (out.slots, bytes.data 19)

example : mixed ProtectionTests.third = some ([3,2,1],55) := by rfl
example : mixed (fun a => ProtectionTests.release a (.ref 7)) = none := by decide
example : mixed (fun a => ProtectionTests.release a (.ref 8)) = none := by decide
example : mixed ProtectionTests.drain = none := by decide

end SHITalgebra.Storage.IndependentTests
