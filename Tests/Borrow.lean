import SHITalgebra.Derived.Models

namespace SHITalgebra.Owner.BorrowTests
open Borrow

-- 两个不同槽位。用原始槽号和值相同的数字作借用名也不应改变解析结果。
def a : Code := .atom (.create 1 10 7)
def b : Code := .atom (.create 2 20 9)
def readA : Code := .atom (.read 1)
def writeA : Code := .atom (.write 1 99)
def freeA : Code := .atom (.free 1)
def loan (m : Mode) (body : Code) : Code := .seq a (.borrow m 1 10 body)

-- 先读、改另一资源、再读。并存的共享名、原名、再借用名都可以读取。
def readers : Code := loan .shared <|
  .seq (.atom (.read 10)) <|
  .seq b <|
  .seq (.borrow .shared 1 11 <|
    .borrow .shared 10 12 <|
    .seq (.atom (.write 2 77)) <|
    .seq (.atom (.read 11)) <| .seq readA (.atom (.read 12))) <|
  .seq (.atom (.move 2 3)) <| .seq (.atom (.free 3)) (.atom (.read 10))

example : Borrow.check readers = true := by decide
example : (Borrow.run readers).map (fun (_, h) => (h.acc, h.data 10, h.data 20)) =
    some (7, some 7, none) := by decide
example : Borrow.check (.seq readers (.atom (.read 10))) = false := by decide
example : Borrow.check (.seq readers (.atom (.read 2))) = false := by decide
example : Borrow.check (.seq readers (.seq writeA freeA)) = true := by decide

-- 最小冲突与试图在退出前恢复原值或同槽重建的变体。
example : Borrow.check (loan .shared (.seq writeA (.atom (.read 10)))) = false := by decide
example : Borrow.check (loan .shared (.seq writeA (.atom (.write 1 7)))) = false := by decide
example : Borrow.check (loan .shared (.atom (.write 10 99))) = false := by decide
example : Borrow.check (loan .shared (.seq freeA a)) = false := by decide
example : Borrow.check (loan .shared (.atom (.free 10))) = false := by decide
example : Borrow.check (loan .shared (.atom (.move 1 3))) = false := by decide
example : Borrow.check (loan .shared (.borrow .excl 10 11 (.atom (.read 11)))) = false := by decide
example : Borrow.check (loan .shared (.borrow .excl 1 11 (.atom (.read 11)))) = false := by decide
example : Borrow.check (loan .shared (.borrow .shared 10 11 writeA)) = false := by decide

-- 独占转借后逐层恢复权限。子块写入仍可见，借用本身不产生运行时指令。
def chain : Code := .seq (loan .excl <|
    .seq (.borrow .excl 10 11 (.atom (.write 11 42))) <|
    .seq (.borrow .shared 10 12 (.seq (.atom (.read 12)) (.atom (.read 10)))) <|
    .atom (.write 10 88)) <| .seq readA freeA

example : emit chain = some [.create 1 10 7, .write 1 42, .read 1, .read 1,
    .write 1 88, .read 1, .free 1] := by rfl
example : Borrow.check chain = true := by decide
example : (Borrow.run chain).map (fun (_, h) => (h.acc, h.data 10, h.epoch 10)) =
    some (88, none, 1) := by decide
example : Borrow.check (loan .excl readA) = false := by decide
example : Borrow.check (loan .excl writeA) = false := by decide
example : Borrow.check (loan .excl freeA) = false := by decide
example : Borrow.check (loan .excl (.atom (.free 10))) = false := by decide
example : Borrow.check (loan .excl (.atom (.move 10 4))) = false := by decide
example : Borrow.check (loan .excl (.borrow .excl 10 11 (.atom (.read 10)))) = false := by decide
example : Borrow.check (loan .excl (.borrow .shared 10 11 readA)) = false := by decide
example : Borrow.check (loan .excl (.borrow .shared 10 11 (.atom (.write 10 0)))) = false := by decide
example : Borrow.check (loan .excl (.borrow .shared 1 11 (.atom (.read 11)))) = false := by decide

-- 借用名禁止遮蔽、接收 Move 或逃逸。退出后可复用，其他资源的 Move 必须保留。
example : Borrow.check (.borrow .shared 1 10 b) = false := by decide
example : Borrow.check (.seq a (.borrow .shared 1 1 readA)) = false := by decide
example : Borrow.check (loan .shared (.borrow .shared 1 10 readA)) = false := by decide
example : Borrow.check (loan .shared (.atom (.create 10 4 1))) = false := by decide
example : Borrow.check (loan .shared (.seq b (.atom (.move 2 10)))) = false := by decide
example : Borrow.check (loan .shared (.atom (.create 2 10 9))) = false := by decide
example : Borrow.check (.seq readers (.atom (.create 10 4 1))) = true := by decide
example : Borrow.check (.seq (loan .shared (.seq b (.atom (.move 2 3))))
    (.atom (.read 3))) = true := by decide
example : Borrow.check (.seq (loan .excl (.atom (.write 10 42))) (.atom (.read 10))) =
    false := by decide
example : Borrow.check (.seq (loan .excl (.atom (.write 10 42))) (.atom (.move 1 3))) =
    true := by decide

-- 区分权限拒绝与更低层的槽位占用错误。只看 check 的 false 无法分辨两者。
example : emit (loan .shared (.seq writeA (.atom (.read 10)))) = none := by rfl
example : (emit (loan .shared (.atom (.create 2 10 9)))).isSome = true := by decide

end SHITalgebra.Owner.BorrowTests

namespace SHITalgebra.Owner.BorrowModeTests
open Borrow

-- 从同一所有者 1 借给 10。逐次重新进入，避免前一项改变后一项的入口。
private def probe (m : Mode) (i : Instr) :=
  Borrow.check (BorrowTests.loan m (.atom i))

private def accesses (m : Mode) :=
  [.read 1, .write 1 8, .read 10, .write 10 8, .move 1 3, .free 1, .move 10 3, .free 10].map
    (probe m)

example : accesses .shared = [true, false, true, false, false, false, false, false] := by decide
example : accesses .excl   = [false, false, true, true, false, false, false, false] := by decide

-- 两个借用块各自退出。此时可以经原名读取并清理，独占写入产生的新值仍可见。
private def outside (m : Mode) (tail : Code) : Code :=
  .seq (BorrowTests.loan m (.atom (if m == .shared then .read 10 else .write 10 42))) tail

private def observed (m : Mode) :=
  (Borrow.run (outside m (.seq BorrowTests.readA BorrowTests.freeA))).map
    fun (_, h) => (h.acc, h.data 10)

example : observed .shared = some (7, none) := by decide
example : observed .excl = some (42, none) := by decide
example (m : Mode) : Borrow.check (outside m (.atom (.read 10))) = false := by
  cases m <;> decide

-- 内层退出只恢复直接出借者。外层独占未结束时，原名 1 仍然不能读取。
private def nested (m : Mode) (reader : Name) :=
  Borrow.check (BorrowTests.loan .excl (.seq
    (.borrow m 10 3 (.atom (.read 3))) (.atom (.read reader))))

example (m : Mode) : nested m 10 = true ∧ nested m 1 = false := by cases m <;> decide

end SHITalgebra.Owner.BorrowModeTests

namespace SHITalgebra.Owner.ExclMoveTests
open ExclMove

private def raw (body : List Instr) := Owner.run (.create 1 9 7 :: wrap 1 2 body)
private def checked (i : Instr) (rest : List Instr) :=
  Borrow.check (.seq (.atom (.create 1 9 7)) (.borrow .excl 1 2 (atoms i rest)))

-- 两条路径的出口都归还了原槽、原世代，读到的值也是 7。
private def observe (body : List Instr) :=
  (raw body).map fun (e, h) => (e 1, e 2, h.data 9, h.epoch 9, h.acc)

example : observe [.read 2] = some (some 9, none, some 7, 0, 7) := by rfl
example : observe [.move 2 1, .read 1, .move 1 2] = observe [.read 2] := by rfl
example : checked (.read 2) [] = true := by decide
example : checked (.move 2 1) [.read 1, .move 1 2] = false := by decide

-- 单独触碰其中一个名字也能穿过无约束往返。
example : (raw [.move 2 3, .move 3 2]).isSome = true := by decide
example : checked (.move 2 3) [.move 3 2] = false := by decide
example : (raw [.create 1 8 0, .free 1]).isSome = true := by decide
example : checked (.create 1 8 0) [.free 1] = false := by decide

-- 可以写借用名，也能正常创建、移交和清理另一资源。
example : checked (.write 2 42) [.create 3 8 0, .move 3 4, .free 4, .read 2] = true := by decide
example : checked (.read 1) [] = false := by decide

end SHITalgebra.Owner.ExclMoveTests

namespace SHITalgebra.Owner.NestedExclTests
open Borrow NestedExcl

-- 1、2、3 分别代表 a、p、q。原始指令受保护，块生成的交接则按栈顺序返回。
private def nested (inner tail : Code) : Code :=
  .seq (.atom (.create 1 9 7)) (.seq
    (.borrow .excl 1 2 (.seq (.borrow .excl 2 3 inner) tail)) (.atom (.read 1)))

private def observe (b : Code) :=
  ((expand (fun _ => true) b).bind Owner.run).map fun (e, h) =>
    (e 1, e 2, e 3, e 4, e 5, h.acc)

private def writeQ : Code := .atom (.write 3 42)
private def readP : Code := .atom (.read 2)

example : expand (fun _ => true) (nested writeQ readP) =
    some [.create 1 9 7, .move 1 2, .move 2 3, .write 3 42, .move 3 2, .read 2,
      .move 2 1, .read 1] := by rfl
example : observe (nested writeQ readP) = some (some 9, none, none, none, none, 42) := by rfl

-- 内层读 p、内层退出后读 a 或 q 均被拒绝。
private def denied (b : Code) : Bool := (observe b).isNone && !Borrow.check b
example : denied (nested readP readP) := by decide
example : denied (nested writeQ (.atom (.read 1))) := by decide
example : denied (nested writeQ (.atom (.read 3))) := by decide

-- 只检查目标槽为空会漏掉借回祖先名。无约束 Move 往返实际可以执行。
private def ancestor : Code := .seq (.atom (.create 1 9 7))
  (.borrow .excl 1 2 (.borrow .excl 2 1 (.atom (.read 1))))
example : Owner.check (.create 1 9 7 :: ExclMove.wrap 1 2 (ExclMove.wrap 2 1 [.read 1])) := by decide
example : denied ancestor := by decide

-- 内层移交无关资源。若直接恢复入口整表，5 的绑定会丢失。
private def unrelated : Code := .seq (.atom (.create 4 8 0))
  (nested (.seq (.atom (.move 4 5)) writeQ) (.seq (.atom (.read 5)) readP))
example : observe unrelated = some (some 9, none, none, none, some 8, 42) := by rfl
example : Borrow.check unrelated := by decide

end SHITalgebra.Owner.NestedExclTests

namespace SHITalgebra.Owner.SharedAliasTests
open Borrow SharedAlias

-- 1 是根 a，2、3 分别是 p、q。q 借自 p，三个名字应解析到同一个根。
private def outer (body : Code) : Code :=
  .seq (.atom (.create 1 9 7)) (.borrow .shared 1 2 body)
private def inner (body : Code) : Code := .borrow .shared 2 3 body
private def reads : Code :=
  inner (.seq (.atom (.read 1)) (.seq (.atom (.read 2)) (.atom (.read 3))))
private def accepted : Code := .seq (outer (.seq reads (.atom (.read 2)))) (.atom (.write 1 42))
private def emitted (b : Code) := (SharedAlias.expand [] empty b).map Prod.snd

example : emitted accepted =
    some [.create 1 9 7, .read 1, .read 1, .read 1, .read 1, .write 1 42] := by rfl
example : (Borrow.run accepted).map (fun (_, h) => (h.acc, h.data 9)) = some (7, some 42) := by rfl

private def denied (b : Code) := (emitted b).isNone && !Borrow.check b

-- 底层 bind 单独使用会放行写入。纯共享块必须同时封住根和所有临时名。
example : SHITalgebra.check [.create 9 7, .use (.slot 9) (.bind 2), .use (.ref 2) (.write 42)] := by decide
example : [1, 2, 3].all (fun z => denied (outer (inner (.atom (.write z 42))))) := by decide
example : denied (outer (.seq reads (.atom (.write 1 42)))) := by decide
example : denied (outer (.seq reads (.atom (.read 3)))) := by decide
example : denied (outer (.borrow .shared 1 2 (.atom (.read 2)))) := by decide
example : denied (outer (.atom (.move 1 4))) := by decide
example : denied (outer (.atom (.free 1))) := by decide
example : denied (outer (.atom (.create 2 8 0))) := by decide

-- 不同根独立，内层结束后可改写第二个根并复用临时名，移交的其他资源仍然存在。
private def independent : Code := outer (.seq (.atom (.create 4 8 0)) (.seq
  (.borrow .shared 4 3 (.seq (.atom (.read 2)) (.atom (.read 3))))
  (.seq (.atom (.write 4 42)) (.seq (.atom (.move 4 3)) (.atom (.read 3))))))
example : ((emitted independent).bind Owner.run).map (fun (e, h) => (e 3, h.acc)) =
    some (some 8, 42) := by rfl
example : Borrow.check independent := by decide

-- 混合模式仍须区分被暂停的原名。只能经当前独占者和新的共享名读取。
private def mixed (z : Name) : Code := .seq (.atom (.create 1 9 7))
  (.borrow .excl 1 2 (inner (.atom (.read z))))
example : [1, 2, 3].map (fun z => Borrow.check (outer (inner (.atom (.read z))))) =
    [true, true, true] := by decide
example : [1, 2, 3].map (fun z => Borrow.check (mixed z)) = [false, true, true] := by decide

end SHITalgebra.Owner.SharedAliasTests

namespace SHITalgebra.Owner.SharedRowsTests
open Borrow (Code)
open SharedRows

-- a、b、c、x 分别为 1、2、3、4。5 是另一位所有者。
private def group : Rows := add (add (add (add [] 1 2) 5 6) 1 3) 1 4
example : row group 1 = ⟨1, [4,3,2]⟩ := by rfl
example : row group 5 = ⟨5, [6]⟩ := by rfl
example : [1,2,3,4,5,6].map (root group) = [1,1,1,1,5,5] := by rfl

private def outer (body : Code) : Code :=
  .seq (.atom (.create 1 9 7)) (.borrow .shared 1 2 body)
private def inner (i : Instr) : Code :=
  .borrow .shared 2 3 (.borrow .shared 1 4 (.atom i))
private def emit (b : Code) := (expand [] empty b).map Prod.snd

example : [1,2,3,4].all (fun z => (emit (outer (inner (.read z)))).isSome) := by decide
example : [1,2,3,4].all (fun z => (emit (outer (inner (.write z 0)))).isNone) := by decide
example : emit (outer (inner (.move 1 7))) = none := by rfl
example : emit (outer (inner (.free 1))) = none := by rfl
example : emit (outer (.borrow .shared 2 2 (.atom (.read 2)))) = none := by rfl
example : emit (outer (.seq (inner (.read 4)) (.atom (.write 1 0)))) = none := by rfl
example : emit (outer (.seq (inner (.read 4)) (.atom (.read 3)))) = none := by rfl

-- 内层退出后仍能经 b 读，最外层退出后才可移交给刚刚空出的 b。
private def transfer : Code :=
  .seq (outer (.seq (inner (.read 3)) (.atom (.read 2))))
    (.seq (.atom (.move 1 2)) (.seq (.atom (.write 2 42)) (.atom (.free 2))))
example : emit transfer = some [.create 1 9 7, .read 1, .read 1, .move 1 2,
    .write 2 42, .free 2] := by rfl
example : ((emit transfer).bind Owner.run).map (fun (_,h) => (h.data 9,h.epoch 9)) =
    some (none,1) := by rfl

end SHITalgebra.Owner.SharedRowsTests

namespace SHITalgebra.Owner.ParentRowsTests
open ParentRows E.Dep.Flow

-- 旧分配器改名后复用原名字创建另一座分配器，两块缓冲仍属于原槽。
private def tree := Creation.scan {} [
  .root 1 10 0 .allocator, .alloc 2 20 0 .allocator 1,
  .alloc 3 30 7 .value 2, .move 2 8, .root 2 50 0 .allocator,
  .alloc 4 40 9 .value 8]

example : tree.map (fun st =>
    let h := st.history
    (st.env 2, st.env 8, parent h 30, children h.created (parent h) 20,
     children h.created (parent h) 50, children h.created (parent h) 10)) =
    some (some 50, some 20, some 20, [30,40], [], [20]) := by rfl

private def clears (order : List Slot) := tree.any fun st =>
  (execute (Bundle.release st.history.links) st.table
    (order.map fun p => Op.use (.slot p) .free)).isSome

#guard clears [30,40,20,10,50] && clears [50,40,30,20,10]
#guard !clears [30,20,40,10,50] && !clears [10,20,30,40,50]

-- 两个分配器都在外层。两臂给同一个槽选择不同的来源。
private def branch (l r : Name) : Code := .seq
  (.block [.event (.root 1 10 0 .allocator), .event (.root 2 20 0 .allocator)])
  (.branch (.block [.event (.alloc 3 30 7 .value l)])
           (.block [.event (.alloc 3 30 7 .value r)]))

private def choices (l r : Name) := (build emptyState (branch l r)).map fun st =>
  parents st.links 30

#guard choices 1 1 == some [10]
private def both (l r : Name) := (choices l r).any fun ps =>
  ps.length == 2 && ps.contains 10 && ps.contains 20
#guard both 1 2 && both 2 1
#guard (Partial.finish (branch 1 2)).isSome
#guard (E.Dep.Flow.check (.seq (branch 1 2) (.block [.free 3,.free 1,.free 2]))).isSome
#guard (E.Dep.Flow.check (.seq (branch 1 2) (.block [.free 2,.free 3,.free 1]))).isNone

-- 只保留第一条边会错误放行先释放槽 20 的顺序。
#guard Partial.ready [(30,10)] [10,20,30] 20
#guard !Partial.ready [(30,10),(30,20)] [10,20,30] 20

end SHITalgebra.Owner.ParentRowsTests

namespace SHITalgebra.Owner.MixedBorrowTests
open Borrow MixedBorrow

private def inside (body : Code) : Code :=
  .seq (.atom (.create 1 9 7)) (.borrow .excl 1 2 (.borrow .shared 2 3 body))

private def good : Code := .seq (.atom (.create 1 9 7)) (.seq
  (.borrow .excl 1 2 (.seq
    (.borrow .shared 2 3 (.seq (.atom (.read 2)) (.borrow .shared 3 4 (.atom (.read 4)))))
    (.atom (.write 2 42))))
  (.seq (.atom (.read 1)) (.atom (.free 1))))

example : (lowerBlock {} empty good).map Prod.snd = some [.create 9 7,
    .use (.slot 9) .read, .use (.slot 9) .read, .use (.slot 9) (.write 42),
    .use (.slot 9) .read, .use (.slot 9) .free] := by rfl
example : Borrow.check good := by decide
example : (Borrow.run good).map (fun (_, h) => (h.acc, h.data 9)) = some (42, none) := by rfl

private def denied (b : Code) := (lowerBlock {} empty b).isNone && !Borrow.check b

example : denied (inside (.atom (.read 1))) := by decide
example : [1, 2, 3].all (fun z => denied (inside (.atom (.write z 8)))) := by decide
example : denied (inside (.borrow .excl 2 4 (.atom (.read 4)))) := by decide
example : denied (inside (.borrow .shared 3 1 (.atom (.read 1)))) := by decide
example : denied (inside (.atom (.free 3))) := by decide
example : denied (inside (.atom (.move 2 4))) := by decide

-- 不同根可同时持有共享和独占，内层对其他资源的移动不能被回滚。
private def independent : Code := .seq (.atom (.create 4 8 1)) (.seq
  (inside (.seq (.atom (.move 4 5)) (.borrow .excl 5 6 (.atom (.write 6 99)))))
  (.atom (.read 5)))
example : (lowerBlock {} empty independent).map (fun (v, _) => (v 1, v 2, v 3, v 4, v 5)) =
    some (some 9, none, none, none, some 8) := by rfl
example : (Borrow.run independent).map (fun (_, h) => h.acc) = some 99 := by rfl

-- 名字通过不代表槽位可用。相同活槽重复创建仍由后续 Table.step 拒绝。
private def clash := inside (.atom (.create 4 9 0))
example : (lowerBlock {} empty clash).isSome := by decide
example : Borrow.check clash = false := by decide

end SHITalgebra.Owner.MixedBorrowTests
