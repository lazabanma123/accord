import SHITalgebra.Derived.Models

namespace SHITalgebra.Tests

-- 从空表出发能通过，不足以保证可任意串接。
def alloc : List Op := [.create 0 10]
example : check alloc = true := by decide
example : check (alloc ++ alloc) = false := by decide

theorem prefix_not_closed :
    ¬ (∀ a b, check a = true → check b = true → check (a ++ b) = true) := by
  intro composeAny
  have accepted := composeAny alloc alloc (by decide) (by decide)
  exact (by decide : check (alloc ++ alloc) ≠ true) accepted

-- A 留下槽位，B 经别名写回、从原名读出，最后释放。
def useAndFree : List Op :=
  [.use (.slot 0) (.bind 1), .use (.ref 1) (.write 42),
   .use (.slot 0) .read, .use (.ref 1) .free]

example : check useAndFree = false := by decide
example : (run (alloc ++ useAndFree)).map Heap.acc = some 42 := by decide
example : check (alloc ++ useAndFree) = true := by decide

-- 两个名字经间接绑定指向同一个实例，释放后同一槽位再次创建。
def recycle : List Op :=
  [.create 0 10, .use (.slot 0) (.bind 1), .use (.ref 1) (.bind 2),
   .use (.ref 2) .free, .create 0 20]

example : check (recycle ++ [.use (.ref 1) .read]) = false := by decide
example : check (recycle ++ [.use (.ref 2) .free]) = false := by decide
example : check (recycle ++ [.use (.ref 1) (.write 3)]) = false := by decide
example : (run (recycle ++ [.use (.ref 1) .read])).isSome = false := by decide
example : (run (recycle ++ [.use (.slot 0) .read])).map Heap.acc = some 20 := by decide
example : check (recycle ++ [.use (.slot 0) (.bind 1), .use (.ref 1) .read]) = true := by decide

-- 撤销必须精确，只释放槽 0 不应破坏槽 1 的别名。
example : check [.create 0 10, .create 1 20, .use (.slot 1) (.bind 0),
                 .use (.slot 0) .free, .use (.ref 0) .read, .use (.ref 0) .free] = true := by decide

def cycle (s : Slot) : List Op := [.create s 10, .use (.slot s) .free]

theorem cycle_closed (s : Slot) : Closed (cycle s) := by
  simp [Closed, Fragment, cycle, execute, Table.step, Table.lookup, Table.applyAt, put]
  funext i
  by_cases eq : i = s <;> simp [put, eq]

example (s : Slot) : Closed (cycle s ++ cycle s) :=
  closed_append (cycle_closed s) (cycle_closed s)

example (s : Slot) (n : Nat) :
    ∃ last, run (List.replicate n (cycle s)).flatten = some last ∧ ∀ r, last.data r = none :=
  closed_sound (repeat_fragment (cycle_closed s) n)

end SHITalgebra.Tests

namespace SHITalgebra.Owner.Tests

-- 两次相邻 Move。中转名必须先空闲，终点可以是刚刚腾空的源名。
private def relayEntry : Env := put (put empty 1 (some 8)) 4 (some 9)
example : lower relayEntry [.move 1 2, .move 2 1] = some (relayEntry, []) := by
  exact round_trip (s := 8) rfl rfl
example : (lower relayEntry [.move 1 2, .move 2 3]).map
    (fun (e, ops) => (e 1, e 2, e 3, e 4, ops)) = some (none, none, some 8, some 9, []) := by rfl
example : lower relayEntry [.move 1 2, .move 2 2] = none := by rfl
example : lower relayEntry [.move 1 2, .move 2 4] = none := by rfl
example : lower relayEntry [.move 1 4, .move 4 3] = none := by rfl
example : lower relayEntry [.move 3 2, .move 2 3] = none := by rfl
example : lower relayEntry [.move 1 1] = none := by rfl

-- 用不同编号区分名字和槽位。Move 的底层代码为空，释放必须经新名字解析。
def moved : List Instr := [.create 1 9 7, .move 1 2]

example : (lower empty (moved ++ [.read 2, .free 2])).map Prod.snd =
    some [.create 9 7, .use (.slot 9) .read, .use (.slot 9) .free] := by rfl
example : check (moved ++ [.read 2, .free 2]) = true := by decide
example : (run (moved ++ [.read 2, .free 2])).map (fun (_, h) => (h.acc, h.data 9, h.epoch 9))
    = some (7, none, 1) := by decide
example : (run moved).map (fun (e, h) => (e 1, e 2, h.data 9, h.epoch 9))
    = some (none, some 9, some 7, 0) := by decide

-- 反例分别执行，不能让首个失败遮住后续操作。
def rejected (code : List Instr) : Bool := !check code && (run code).isNone

example : rejected (moved ++ [.read 1]) = true := by decide
example : rejected (moved ++ [.write 1 3]) = true := by decide
example : rejected (moved ++ [.free 1]) = true := by decide
example : rejected (moved ++ [.move 1 3]) = true := by decide
example : rejected (moved ++ [.move 2 2]) = true := by decide

-- Move 后，名字 1 空闲，槽 9 仍由名字 2 持有。区分名字冲突与槽位冲突。
example : (lower empty (moved ++ [.create 2 8 5])).isNone = true := by rfl
example : (lower empty (moved ++ [.create 1 9 5])).isSome = true := by rfl
example : check (moved ++ [.create 1 8 5]) = true := by rfl
example : rejected (moved ++ [.create 2 8 5]) = true := by decide
example : rejected (moved ++ [.create 1 9 5]) = true := by decide
example : rejected (moved ++ [.create 1 8 5, .move 2 1]) = true := by decide

-- 旧名字可以重新用于空槽，不能影响已转移的值和其他名字。
def reused : List Instr := moved ++ [.create 1 8 5, .move 2 3, .write 1 11, .read 3]
example : check (reused ++ [.free 1, .free 3]) = true := by decide
example : (run reused).map (fun (e, h) => (e 1, e 2, e 3, h.data 8, h.acc)) =
    some (some 8, none, some 9, some 11, 7) := by decide

-- 对照实验只改移交后的所有者表。保留旧名时，槽位检查能否单独拦住它？
private def afterMove (keepOld : Bool) (tail : List Instr) : Option (Nat × Nat) := do
  let (env, h) ← run moved
  let names := if keepOld then put env 1 (env 2) else env
  let _ ← evalWith Table.step names (project h) tail
  let (_, last) ← evalWith Heap.step names h tail
  return (last.acc, last.epoch 9)

private def recycleSlot (reader : Name) : List Instr :=
  [.free 2, .create 3 9 42, .read reader, .free 3]

example : afterMove false (recycleSlot 3) = some (42, 2) := by rfl
example : rejected (moved ++ recycleSlot 1) = true := by decide
example : afterMove false (recycleSlot 1) = none := by rfl
example : afterMove true [.free 2, .read 1] = none := by rfl
example : afterMove true (recycleSlot 1) = some (42, 2) := by rfl

-- 交换始终保持 OwnOK，但只有目标原先为空，交换才会撤销源名。
example (env : Env) (x y : Name) : transfer env x y x = none ↔ env y = none := by
  simp [transfer, swap]

-- 两次对换共用名字 4。名字 1、2、3 的槽号由 7、8、9 变成 8、9、7。
private def threeOwners : List Instr := [.create 1 7 10, .create 2 8 20, .create 3 9 30]
private def exchanges : List Instr :=
  [.move 1 4, .move 2 1, .move 4 2, .move 2 4, .move 3 2, .move 4 3]

example : (lower empty (threeOwners ++ exchanges)).map (fun (e, ops) =>
    (e 1, e 2, e 3, e 4, ops)) =
    some (some 8, some 9, some 7, none, [.create 7 10, .create 8 20, .create 9 30]) := by rfl
example : (run (threeOwners ++ exchanges ++ [.read 3, .free 1, .free 2, .free 3])).map
    (fun (_, h) => (h.acc, h.epoch 7, h.epoch 8, h.epoch 9)) = some (10, 1, 1, 1) := by rfl
example : rejected (threeOwners ++ [.move 1 2]) = true := by decide
example : rejected (threeOwners ++ [.create 4 10 40] ++ exchanges) = true := by decide

end SHITalgebra.Owner.Tests

namespace SHITalgebra.Owner.ScopeTests

-- x = 1 是局部名，y = 2 是外层名。移动后 x 被重新绑定到另一个槽。
def body : List Instr := [.create 1 9 7, .move 1 2, .create 1 8 5]
def block := withCleanup empty body [1]

example : withCleanup empty [] [1] = some [] := by rfl
example : withCleanup empty Tests.moved [1] = some Tests.moved := by rfl
example : block = some (body ++ [.free 1]) := by rfl
example : withCleanup empty body [1, 1] = block := by rfl
example : (block.bind run).map (fun (e, h) =>
    (e 1, e 2, h.data 8, h.epoch 8, h.data 9, h.epoch 9)) =
    some (none, some 9, none, 1, some 7, 0) := by rfl
example : block.map (fun code => check (code ++ [.read 2])) = some true := by decide
example : (block.bind fun code => run (code ++ [.read 2])).map (fun (_, h) => h.acc) =
    some 7 := by decide
example : block.map (fun code => Tests.rejected (code ++ [.read 1])) = some true := by decide
example : block.map (fun code => Tests.rejected (code ++ [.free 1])) = some true := by decide

-- 两种错误实现。按创建记录释放会破坏 y，永久跳过移出过的 x 则留下槽 8。
example : Tests.rejected (body ++ [.free 1, .free 2, .read 2]) = true := by decide
example : (run (body ++ [.read 2])).map (fun (_, h) => (h.acc, h.data 8)) =
    some (7, some 5) := by decide

-- 内层清理后外层仍可写 y，最后由外层清理。两个世代分别只推进一次。
def outer := block.bind fun code => withCleanup empty (code ++ [.write 2 11, .read 2]) [2]
example : outer.map check = some true := by decide
example : (outer.bind run).map (fun (_, h) =>
    (h.acc, h.data 8, h.data 9, h.epoch 8, h.epoch 9)) = some (11, none, none, 1, 1) := by decide

-- 移入局部名由内层清理。显式释放过的局部名跳过，其他局部名各自清理。
example : withCleanup empty Tests.moved [2] = some (Tests.moved ++ [.free 2]) := by rfl
example : withCleanup empty (body ++ [.free 1]) [1, 2] =
    some (body ++ [.free 1, .free 2]) := by rfl
example : withCleanup empty body [2, 1] = some (body ++ [.free 2, .free 1]) := by rfl

-- 清理不能掩盖块体本身的非法访问或槽位冲突。
example : (withCleanup empty (Tests.moved ++ [.read 1]) [1]).isNone = true := by decide
example : (withCleanup empty (Tests.moved ++ [.create 1 9 5]) [1]).map Tests.rejected =
    some true := by decide

end SHITalgebra.Owner.ScopeTests

namespace SHITalgebra.Owner.BindingTests

-- 不手填局部名单。无返回值时，move 的目标也必须被清理。
example : bindings [.create 1 9 7, .read 1, .write 1 8, .move 1 2, .free 2] = [1, 2] := by rfl
example : block empty Tests.moved = some (Tests.moved ++ [.free 2]) := by rfl
example : (block empty Tests.moved).map (fun code => Tests.rejected (code ++ [.read 2])) =
    some true := by decide
example : (block empty ScopeTests.body |>.bind run).map
    (fun (_, h) => (h.data 8, h.data 9, h.epoch 8, h.epoch 9)) =
    some (none, none, 1, 1) := by decide
example : block (put empty 1 (some 9)) [.write 1 10] = some [.write 1 10] := by rfl

-- 外层名字只在交接时引入，块内不能提前读，也不能用已释放的源或局部名接收。
example : (yieldTo empty [.read 4, .create 1 9 7] 1 4).isNone = true := by decide
example : (yieldTo empty [.create 1 9 7, .free 1] 1 4).isNone = true := by decide
example : (yieldTo empty Tests.moved 2 1).isNone = true := by decide
example : (yieldTo (put empty 4 (some 8)) [.free 4, .create 1 9 7] 1 4).isNone = true := by decide
example : (yieldTo empty [.create 1 9 7, .create 2 9 8] 1 4).map Tests.rejected =
    some true := by decide

-- 两臂产生不同值。只有第一臂创建临时资源，也只有这一臂推进槽 8 的世代。
def arms (b : Bool) : Option (List Instr) :=
  if b then yieldTo empty [.create 3 8 5, .create 1 9 10] 1 4
  else yieldTo empty [.create 2 9 20] 2 4

example : arms true = some [.create 3 8 5, .create 1 9 10, .move 1 4, .free 3] := by rfl
example : arms false = some [.create 2 9 20, .move 2 4] := by rfl

def resultEnv := put empty 4 (some 9)
def resultTable : Table := { live := fun s => s == 9 }

theorem same_exit : Joins empty {} arms resultEnv resultTable := by
  intro b
  cases b <;>
    simp [arms, yieldTo, bindings, withCleanup, lower, resolve, cleanup, evalWith,
      execute, Table.step, Table.lookup, Table.applyAt, empty, put, transfer, swap,
      resultEnv, resultTable] <;>
    constructor <;> funext z <;> simp [put, transfer, swap, empty] <;> grind

def observe (b : Bool) := (arms b).bind fun code => run (code ++ [.read 4, .free 4])
example (b : Bool) : ∃ k, observe b = some (empty, k) := by
  have tail : evalWith Table.step resultEnv resultTable [.read 4, .free 4] =
      some (empty, {}) := by
    simp [evalWith, resultEnv, resultTable, lower, resolve, execute, Table.step, Table.lookup,
      Table.applyAt, put]
    constructor <;> funext z <;> simp [put, empty] <;> grind
  obtain ⟨code, k, gen, ran, _⟩ := join_sound (h := {}) (by intro a r g found; cases found)
    empty_ok same_exit tail b
  exact ⟨k, by rw [observe, gen]; exact ran⟩

example : (observe true).map (fun (_, h) => (h.acc, h.epoch 8, h.data 9)) =
    some (10, 1, none) := by decide
example : (observe false).map (fun (_, h) => (h.acc, h.epoch 8, h.data 9)) =
    some (20, 0, none) := by decide

-- 一臂没有产出结果，另一臂成功也不能使整条分支合法。
example : ¬ ∃ e t, Joins empty {} (fun b => if b then arms true else yieldTo empty [] 1 4) e t := by
  rintro ⟨e, t, both⟩
  have missing := both false
  change none = some (e, t) at missing
  contradiction

-- 仅有活槽相同不够。两臂把同一个槽交给不同名字，无法共用同一入口。
def mismatched (b : Bool) := yieldTo empty [.create 1 9 7] 1 (if b then 4 else 5)
example : ¬ ∃ e t, Joins empty {} mismatched e t := by
  rintro ⟨e, t, both⟩
  have eq := (both true).trans (both false).symm
  have clash := congrArg (fun p => p.map fun (m, _) => m 4) eq
  change some (some 9) = some none at clash
  contradiction

end SHITalgebra.Owner.BindingTests

namespace SHITalgebra.Owner.JoinTests

-- 对两臂分别检查。局部名 1、2、3 已清理，比较时两边都只剩结果名 4。
def changes (b : Bool) := do
  let code ← BindingTests.arms b
  let out ← Frame.start.advance code
  return delta empty out.env code

example : changes true = some [4] := by decide
example : changes false = some [4] := by decide
example : (Frame.start.join? BindingTests.mismatched).isNone = true := by decide
example : (Frame.start.join? (fun b => if b then some [] else none)).isNone = true := by decide
example : (Frame.start.join? (fun b => if b then some [] else some [.read 4])).isNone = true := by decide
example : (Frame.start.join? (fun _ => some [.create 1 9 7, .create 2 9 7])).isNone = true := by decide

-- 在可执行汇合得到的公共状态上继续检查，不能再使用失效的块内名字。
def joined := Frame.start.join? BindingTests.arms
example : (joined.bind fun f => f.advance [.read 4, .free 4]).isSome = true := by decide
example : (joined.bind fun f => f.advance [.read 1]).isNone = true := by decide

-- 一边不动，另一边消费入口绑定。交换两臂也必须拒绝。
def differs (b : Bool) := some (if b then [.free 4] else [] : List Instr)
example : (joined.bind fun f => f.join? differs).isNone = true := by decide
example : (joined.bind fun f => f.join? (fun b => differs (!b))).isNone = true := by decide
example : (joined.bind fun f => f.join? (fun b =>
    some (if b then [.write 4 8] else [.read 4]))).isSome = true := by decide

-- 两边都有名字 1 和 2，活槽也相同，但对应关系相反。
def swapped (b : Bool) := some (if b then
    [.create 1 8 7, .create 2 9 5] else [.create 1 9 5, .create 2 8 7] : List Instr)
example : (Frame.start.join? swapped).isNone = true := by decide
example : (joined.bind fun f => f.join? (fun b =>
    some (if b then [.move 4 7] else []))).isNone = true := by decide
example : (joined.bind fun f => f.join? (fun b =>
    some (if b then [.move 4 7, .move 7 4] else []))).isSome = true := by decide

-- 保留一个现存的底层别名。释放重建会恢复所有者环境和 live，但撤销别名 6。
def aliased : Frame [6] where
  env := put empty 4 (some 9)
  table := { live := fun r => r == 9, refs := put (fun _ => none) 6 (some 9) }
  owns := by
    constructor
    · intro s
      by_cases eq : s = 9
      · exact iff_of_true (by simp [eq]) ⟨4, by simp [put, eq]⟩
      · simp [put, empty, eq, Ne.symm eq]
    · intro x y r hx hy
      simp [put, empty] at hx hy
      grind
  covers := by intro p absent; simp [put, show p ≠ 6 by simpa using absent]

def replace (b : Bool) := some (if b then [.free 4, .create 4 9 42] else [] : List Instr)
example : (joined.bind fun f => f.join? replace).isSome = true := by decide
example : (aliased.join? replace).isNone = true := by decide
example : (aliased.join? (fun _ => replace true)).map (fun f => f.table.refs 6) = some none := by decide
example : (aliased.join? (fun _ => replace false)).map (fun f => f.table.refs 6) =
    some (some 9) := by decide

end SHITalgebra.Owner.JoinTests

namespace SHITalgebra.Owner.AliasExitTests
open JoinTests

-- 入口名字 4 和别名 6 指向槽 9。经另一名字释放仍会撤销同一个别名。
private def rebuild : List Instr := [.free 4, .create 4 9 42]
private def moved : List Instr := [.move 4 5, .free 5, .create 4 9 42]
private def temp : List Instr := [.create 5 8 1, .free 5]

-- 左臂释放槽 9 一次，右臂释放两次并使用局部槽 8。两个出口都撤销了 6。
example : (aliased.join? (fun b => some (if b then moved else temp ++ rebuild ++ rebuild))).map
    (fun out => (out.env 4, out.env 5, out.table.refs 6)) = some (some 9, none, none) := by decide

-- 两臂都执行一次 F，恢复相同的所有者映射，但只有一臂撤销了 6。
example : (aliased.join? (fun b => some (if b then moved else temp))).isNone = true := by decide

-- 回边与空路径比较。换名再移回可以，移走后释放重建不行。
example : (aliased.loop? (temp ++ [.move 4 5, .move 5 4])).isSome = true := by decide
example : (aliased.loop? moved).isNone = true := by decide
-- 若在进入循环前已经撤销 6，同一段回边可以通过。
example : ((aliased.advance rebuild).bind (fun f => f.loop? moved)).isSome = true := by decide

end SHITalgebra.Owner.AliasExitTests

namespace SHITalgebra.Owner.AliasMeetTests
open JoinTests AliasMeet

-- 原严格汇合拒绝的分支。只在一臂释放重建槽 9，名字 4 和活槽相同。
private def common (ops : List Op) := do
  let l ← aliased.advance (← replace true)
  let r ← aliased.advance (← replace false)
  execute Table.step (meet l.table r.table) ops

example : (common [.use (.slot 9) .read]).isSome = true := by decide
example : (common [.use (.ref 6) .read]).isSome = false := by decide
example : (common [.use (.slot 9) (.bind 6), .use (.ref 6) .read]).isSome = true := by decide

-- 任意底层 Op 可以改绑。两边都能读同名别名，但没有一致的目标。
private def side (s : Slot) : Table :=
  { live := fun r => r == 8 || r == 9
    refs := put (fun _ => none) 6 (some s) }

private def read6 (t : Table) := (t.step (.use (.ref 6) .read)).isSome
example : read6 (side 8) = true ∧ read6 (side 9) = true ∧
    read6 (meet (side 8) (side 9)) = false := by decide

-- 只看别名名字，任取右侧的绑定会误放行。释放槽 8 后，只有右侧的 6 能读。
private def later (t : Table) :=
  (execute Table.step t [.use (.slot 8) .free, .use (.ref 6) .read]).isSome
example : later (side 8) = false ∧ later (side 9) = true := by decide

-- 活槽不同不能直接沿用左表。
example : ((meet (side 8) {}).step (.use (.slot 8) .read)).isSome = true ∧
    (Table.step {} (.use (.slot 8) .read)).isSome = false := by decide

end SHITalgebra.Owner.AliasMeetTests

namespace SHITalgebra.Owner.LoopTests

-- 条件读外层名字 4。块体写入外层值，临时槽 8 每轮使用后自动清理。
def seed : List Instr := [.create 4 9 7]
def test : List Instr := [.read 4]
def work : List Instr := [.create 1 8 5, .write 4 11]
def body : List Instr := work ++ [.free 1]
def finish : List Instr := [.free 4]
def entry := Frame.start.advance seed
def checked := do
  let f ← entry
  let code ← block f.env work
  f.checkWhile test code

example : block BindingTests.resultEnv work = some body := by rfl
example : (Frame.start.checkWhile [] []).isSome = true := by decide
example : (Frame.start.checkWhile test []).isNone = true := by decide
example : (entry.bind fun f => f.checkWhile test work).isNone = true := by decide
example : (checked.bind fun g => g.advance finish).isSome = true := by decide
example : (checked.bind fun g => g.advance [.read 1]).isNone = true := by decide

-- 零轮仍读一次。多轮的末次条件读到 11，世代随迭代推进。
def observe (n : Nat) :=
  (run (seed ++ unroll test body n ++ finish)).map fun (_, h) =>
    (h.acc, h.data 8, h.epoch 8, h.data 9, h.epoch 9)

example : observe 0 = some (7, none, 0, none, 1) := by decide
example : observe 1 = some (11, none, 1, none, 1) := by decide
example : observe 5 = some (11, none, 5, none, 1) := by decide

-- 首轮能运行，下一次读 4 就失败。把移动目标作为局部名清理也无法恢复 4。
def loses : List Instr := [.read 4, .move 4 5, .free 5]
example : check (seed ++ loses) = true := by decide
example : Tests.rejected (seed ++ loses ++ loses) = true := by decide
example : (entry.bind fun f => f.checkWhile [] loses).isNone = true := by decide
example : (entry.bind fun f => f.checkWhile test [.free 4]).isNone = true := by decide

-- 条件创建，块体消费。回边必须比较再次执行条件后的状态。
example : ((Frame.start.checkWhile seed finish).bind fun f => f.advance test).isSome = true := by decide
example : (Frame.start.checkWhile seed []).isNone = true := by decide
example : (run (unroll seed finish 3 ++ test)).map (fun (_, h) => (h.acc, h.epoch 9)) =
    some (7, 3) := by decide

-- 恢复名字和活槽仍可能丢失旧别名。
example : (entry.bind fun f => f.checkWhile test (finish ++ seed)).isSome = true := by decide
example : (JoinTests.aliased.checkWhile test (finish ++ seed)).isNone = true := by decide

end SHITalgebra.Owner.LoopTests

namespace SHITalgebra.Owner.JumpTests
open Jump

-- 条件读外层 4，循环体和分支分别创建局部名 1、2。后段只能访问仍在作用域内的 1。
def sample (action : Flow) : Loop where
  test := [.read 4]
  before := [.create 1 8 5]
  arms b := ⟨[.create 2 7 6, .write 4 11], if b then action else .breakLoop⟩
  after := [.read 1, .write 4 99]

def checked (p : Loop) := LoopTests.entry.bind fun f => f.checkJumps p
def jumps := sample .continueLoop
def falls := sample .fallthrough

-- continue 和正常走完都会回到条件，但只有后者执行后段。break 跳过条件。
example : edge jumps BindingTests.resultEnv true =
    some [.create 1 8 5, .create 2 7 6, .write 4 11, .free 2, .free 1, .read 4] := by rfl
example : edge jumps BindingTests.resultEnv false =
    some [.create 1 8 5, .create 2 7 6, .write 4 11, .free 2, .free 1] := by rfl
example : edge falls BindingTests.resultEnv true =
    some [.create 1 8 5, .create 2 7 6, .write 4 11, .free 2, .read 1, .write 4 99,
      .free 1, .read 4] := by rfl

def observe (p : Loop) (choices : List Bool) := do
  let head ← checked p
  let path ← trace p head.env choices
  let (_, h) ← run (LoopTests.seed ++ p.test ++ path)
  return (h.acc, h.data 9, h.data 8, h.data 7, h.epoch 8, h.epoch 7)

example : observe jumps [] = some (7, some 7, none, none, 0, 0) := by rfl
example : observe jumps [false] = some (7, some 11, none, none, 1, 1) := by rfl
example : observe jumps [true] = some (11, some 11, none, none, 1, 1) := by rfl
example : observe falls [true] = some (99, some 99, none, none, 1, 1) := by rfl
example : observe jumps [true, true, false, true] = some (11, some 11, none, none, 3, 3) := by rfl
example : (checked jumps >>= fun g => g.advance [.read 4, .free 4]).isSome = true := by decide
example : (checked jumps >>= fun g => g.advance [.read 1]).isNone = true := by decide

-- 两臂都跳过后段时不执行它。只要还有一条路径抵达后段，就必须拒绝对 2 的读取。
example : (checked { jumps with after := [.read 2] }).isSome = true := by decide
example : (checked { falls with after := [.read 2] }).isNone = true := by decide

-- 不能跳过初始化直接到达读取点，也不能让某条路径单独消费外层资源。
def badArm (action : Flow) (bad : List Instr) : Loop :=
  { jumps with arms := fun b => if b then jumps.arms true else ⟨bad, action⟩ }
example : (checked (badArm .breakLoop [.read 2])).isNone = true := by decide
example : (checked (badArm .breakLoop [.free 4])).isNone = true := by decide
example : (checked (badArm .continueLoop [.free 4])).isNone = true := by decide
example : (Frame.start.checkJumps jumps).isNone = true := by decide

-- 条件创建 4 时，continue 必须先消费它，break 必须直接保留它。
def producing (a b : List Instr) : Loop where
  test := LoopTests.seed
  before := []
  arms choice := if choice then ⟨a, .continueLoop⟩ else ⟨b, .breakLoop⟩
  after := []

example : (Frame.start.checkJumps (producing [.free 4] [])).isSome = true := by decide
example : (Frame.start.checkJumps (producing [] [])).isNone = true := by decide
example : (Frame.start.checkJumps (producing [.free 4] [.free 4])).isNone = true := by decide

end SHITalgebra.Owner.JumpTests

namespace SHITalgebra.Owner.ReturnTests
open Return

-- 三层各有一项资源。临时名 4、5 分别属于上一层，6 属于调用者。
def seed : List Instr := [.create 1 9 70, .create 2 8 80, .create 3 7 90]
def hops : List Hop := [⟨[3], 4⟩, ⟨[4, 2], 5⟩]
def outer : List Name := [5, 1]

def plan (relay : Bool) (src : Name) (env : Env) :=
  if relay then via env src 6 outer hops
  else stage env src 6 (localsOf outer hops)

def opsOf (relay : Bool) (src : Name) := do
  let (env, _) ← lower empty seed
  let (_, ops) ← plan relay src env
  return ops

example : opsOf true 1 = some [.use (.slot 7) .free, .use (.slot 8) .free] := by rfl
example : opsOf false 1 = opsOf true 1 := by rfl
example : opsOf true 3 = some [.use (.slot 8) .free, .use (.slot 9) .free] := by rfl
example : opsOf false 3 = opsOf true 3 := by rfl

-- 接上调用者的代码，先读返回值，再履行最后一次释放。
def observe (relay : Bool) (src : Name) := do
  let (env, h) ← run seed
  let (e, ops) ← plan relay src env
  let k ← execute Heap.step h ops
  let (_, last) ← evalWith Heap.step e k [.read 6, .free 6]
  return (e 6, last.acc, k.epoch 7, k.epoch 8, k.epoch 9,
    last.epoch 7, last.epoch 8, last.epoch 9)

example : observe false 1 = some (some 9, 70, 1, 1, 0, 1, 1, 1) := by rfl
example : observe true 1 = observe false 1 := by rfl
example : observe false 3 = some (some 7, 90, 0, 1, 1, 1, 1, 1) := by rfl
example : observe true 3 = observe false 3 := by rfl

def accepts (path : Env → Option (Env × List Op)) (tail : List Instr) : Bool :=
  (do
    let (env, t) ← evalWith Table.step empty {} seed
    let (e, ops) ← path env
    let u ← execute Table.step t ops
    evalWith Table.step e u tail).isSome

example : accepts (plan true 1) [.read 6, .free 6] = true := by decide
example : accepts (plan false 1) [.read 1] = false := by decide
example : accepts (plan true 3) [.read 4] = false := by decide
example : accepts (plan true 3) [.read 5] = false := by decide
example : accepts (plan false 3) [.free 6, .free 6] = false := by decide
example : accepts (plan false 4) [] = false := by decide

-- 清理表中即将被释放的名字也不能用作当前交接目标。
example : accepts (fun e => stage e 1 2 [3, 1]) [] = false := by decide
example : accepts (fun e => stage e 1 6 [3, 6, 2, 1]) [] = false := by decide
example : accepts (fun e => via e 1 6 outer [⟨[3, 4], 4⟩]) [] = false := by decide
example : accepts (fun e => via e 1 6 outer [⟨[3], 2⟩]) [] = false := by decide

end SHITalgebra.Owner.ReturnTests

namespace SHITalgebra.Owner.ReturnBalanceTests
open ReturnBalance
open ReturnTests (plan)

-- 1 在外层，2、3 在内层。名字 10 属于调用者，不参与本次清理。
def input := (run [.create 1 9 70,.create 10 10 11]).get (by rfl)
def finish (relaySteps reuse : Bool) (src : Name) := do
  let (env,m) ← evalWith Heap.step input.1 input.2
    (Instr.create 2 8 80 :: (if reuse then [.free 1,.create 3 9 90] else [.create 3 7 90]))
  let (e,ops) ← plan relaySteps src env
  let k ← execute Heap.step m ops
  let s ← e 6
  return (k,(s,k.epoch s))

-- 每行按 I、C、O、T、F 排列。分别检查原主、临时、内层、保留和复用实例。
def report (relaySteps reuse : Bool) (src : Name) := do
  let (k,t) ← finish relaySteps reuse src
  return [(9,0),(8,0),(7,0),(10,0),(9,1)].map fun (s,g) =>
    (live input.2 s g,created input.2 k s g,other k t s g,returned t s g,freed input.2 k s g)

#guard report true false 1 == some [(1,0,0,1,0),(0,1,0,0,1),(0,1,0,0,1),(1,0,1,0,0),(0,0,0,0,0)]
#guard report true false 3 == some [(1,0,0,0,1),(0,1,0,0,1),(0,1,0,1,0),(1,0,1,0,0),(0,0,0,0,0)]
#guard report true true 3 == some [(1,0,0,0,1),(0,1,0,0,1),(0,0,0,0,0),(1,0,1,0,0),(0,1,0,1,0)]
#guard report true true 1 == none

example : report true false 1 = report false false 1 := by rfl
example : report true false 3 = report false false 3 := by rfl
example : report true true 3 = report false true 3 := by rfl
def reused := (finish true true 3).get (by rfl)
example : reused.2 = (9,1) := by rfl
example : live reused.1 9 0 = 0 := by rfl
example : live reused.1 9 1 = 1 := by rfl

-- 若把新实例错当作第 0 代返回，第 0 代就同时被释放和交出。
example : ¬ Balanced input.2 reused.1 (9,0) := by
  intro bad
  have impossible : (1 : Nat) = 2 := (bad 9 0).1
  contradiction

-- 若把一次返回沿途按两次交接计数，同一实例右侧会多一份。
example : returned reused.2 9 1 + returned reused.2 9 1 >
    live input.2 9 1 + created input.2 reused.1 9 1 := by decide

end SHITalgebra.Owner.ReturnBalanceTests
