import Tests.Control

namespace SHITalgebra.Owner.StackCallTests
open ScopeStack (Path)
open StackCall (link)

-- 4 移入函数，5 仍由调用者持有。右臂先弹栈，再复用刚清空的槽 2。
def initial : List Instr := [.create 4 4 40,.create 5 5 50]
def input := (Frame.start.advance initial).get (by rfl)
def first : List Instr := [.create 2 2 20,.write 4 47]
def second : List Instr := [.create 3 2 30,.read 4]
def both : Path := .enter first (.branch (.give 2) (.leave (.enter second (.give 3))))
def linked := (link input (.owned 4) 9 both).get (by rfl)
def after : List Instr := [.read 9,.free 9,.read 5,.free 5]

example : Structured.Observe linked.2 (first ++ [.move 2 9,.free 4]) (some .caller) :=
  .pass .done (.yes .done)
example : Structured.Observe linked.2
    (first ++ ([.free 2] ++ (second ++ [.move 3 9,.free 4]))) (some .caller) :=
  .pass .done (.no (.pass .done (.pass .done .done)))
example : Structured.Observe linked.2 (first ++ ([.free 2] ++ [])) none :=
  .pass .done (.no (.pass .done (.pause (.cut ⟨second,rfl⟩))))
example : (linked.1.advance after).isSome = true := by rfl
example : (linked.1.advance [.read 4]).isNone = true := by rfl

def observe (choice : Bool) := do
  let ops ← ScopeStackTests.select choice linked.2
  let (e,h) ← Owner.run (initial ++ ops)
  let (_,k) ← evalWith Heap.step e h after
  return (e 4,e 5,e 9,h.data 5,h.epoch 5,h.epoch 4,h.data 2,h.epoch 2,
    k.acc,k.data 5,k.data 2,k.epoch 5,k.epoch 2)

#guard observe true == some (none,some 5,some 2,some 50,0,1,some 20,0,50,none,none,1,1)
#guard observe false == some (none,some 5,some 2,some 50,0,1,some 30,1,50,none,none,1,2)

-- 这些分支都能在裸表上归还 4，但读 5 或改完再改回仍违反调用边界。
def snoop : Path := .branch (.give 4) (.enter [.read 5] (.give 4))
def restored : Path := .enter [.write 5 99,.write 5 50] (.give 4)
example : (ScopeStack.compile 9 input [[4]] snoop).isSome = true := by rfl
example : (link input (.owned 4) 9 snoop).isNone = true := by rfl
example : (ScopeStack.compile 9 input [[4]] restored).isSome = true := by rfl
example : (link input (.owned 4) 9 restored).isNone = true := by rfl
example : (link input (.owned 4) 9 (.give 5)).isNone = true := by rfl
example : (link input (.owned 4) 9 (.enter [.move 5 6] (.give 4))).isNone = true := by rfl
example : (link input (.owned 4) 9 (.enter [.create 6 5 0] (.give 6))).isNone = true := by rfl
example : (link input (.pair (.owned 4) (.owned 4)) 9 (.give 4)).isNone = true := by rfl
example : (link input (.owned 4) 5 (.give 4)).isNone = true := by rfl

end SHITalgebra.Owner.StackCallTests

namespace SHITalgebra.Owner.ReturnExitTests
open StackCallTests (initial input first second)
open ReturnBalance (live created other returned freed)

-- 调用者移交 4，保留 5。9 是唯一结果名。
def test := ReturnExit.check input (.owned 4) 9
def old : List Instr := [.move 4 9]
def fresh : List Instr := [.create 2 2 20,.move 2 9,.free 4]
def leaked : List Instr := [.create 2 2 20,.move 4 9]
def missing : List Instr := [.create 2 2 20,.move 2 9]
def replaced : List Instr := [.free 5,.create 5 5 50,.move 4 9]

example : (test old).isSome = true := by rfl
example : (test fresh).isSome = true := by rfl
example : (test [.create 2 2 20,.move 4 9,.free 2]).isSome = true := by rfl
example : (test [.free 4,.create 9 4 47]).isSome = true := by rfl
example : (test [.free 4]).isNone = true := by rfl
example : (test [.move 4 9,.free 5]).isNone = true := by rfl
example : (test [.move 5 9,.free 4]).isNone = true := by rfl

-- 下列两条路径本身都能正常执行，且逐实例守恒，但 O 中多了一项。
example : (input.advance leaked).isSome = true := by rfl
example : (test leaked).isNone = true := by rfl
example : (input.advance missing).isSome = true := by rfl
example : (test missing).isNone = true := by rfl

def start := (Owner.run initial).get (by rfl)
def leakEnd := (evalWith Heap.step start.1 start.2 leaked).get (by rfl)
example : ReturnBalance.Balanced start.2 leakEnd.2 (4,0) :=
  ReturnBalance.balance
    (ReturnBalance.segment (env := start.1) (e := leakEnd.1) (code := leaked) (by rfl)) (by rfl)

-- 即便名字、槽号、数据和存活位相同，释放并重建也会改变调用者资源的世代。
def original := (input.advance old).get (by rfl)
def forged := (input.advance replaced).get (by rfl)
example : forged.env 5 = original.env 5 := by rfl
example : forged.env 9 = original.env 9 := by rfl
example : forged.table.live 5 = original.table.live 5 := by rfl
example : (test replaced).isNone = true := by rfl

-- 真实的分支清理序列均保留 5。两条路径使用同一返回槽的不同世代。
example : (test (first ++ [.move 2 9,.free 4])).isSome = true := by rfl
example : (test (first ++ [.free 2] ++ second ++ [.move 3 9,.free 4])).isSome = true := by rfl
example : (StackCall.link input (.owned 4) 9
    (.enter [.write 5 51] (.give 4)) [] [5]).isSome = true := by rfl
example : (StackCall.link input (.owned 4) 9
    (.enter [.write 5 51] (.give 4)) [5] []).isNone = true := by rfl

def observe (ops : List Instr) (s : Slot) := do
  let (env,h) ← Owner.run initial
  let (out,k) ← evalWith Heap.step env h ops
  let r ← out 9
  let t := (r,k.epoch r)
  return ((test ops).isSome,live h s 0,created h k s 0,other k t s 0,
    returned t s 0,freed h k s 0,k.epoch s,k.data s)

#guard observe old 5 == some (true,1,0,1,0,0,0,some 50)
#guard observe leaked 2 == some (false,0,1,1,0,0,0,some 20)
#guard observe missing 4 == some (false,1,0,1,0,0,0,some 40)
#guard observe replaced 5 == some (false,1,0,0,0,1,1,some 50)
#guard observe fresh 4 == some (true,1,0,0,0,1,1,none)

end SHITalgebra.Owner.ReturnExitTests

namespace SHITalgebra.Owner.StackSharedTests
open StackCall (link)
open StackCallTests (input initial after snoop restored)

-- 两个只读实参都指向 5。两臂在不同的作用域内再次读取它。
def first : List Instr := [.create 2 2 20,.read 5]
def second : List Instr := [.create 3 2 30,.read 5]
def both : ScopeStack.Path :=
  .enter first (.branch (.enter [.read 5] (.give 2)) (.leave (.enter second (.give 3))))
def linked := (link input (.owned 4) 9 both [5,5]).get (by rfl)

example : Structured.Observe linked.2
    (first ++ ([.read 5] ++ [.move 2 9,.free 4])) (some .caller) :=
  .pass .done (.yes (.pass .done .done))
example : Structured.Observe linked.2
    (first ++ ([.free 2] ++ (second ++ [.move 3 9,.free 4]))) (some .caller) :=
  .pass .done (.no (.pass .done (.pass .done .done)))
example : Structured.Observe linked.2 (first ++ ([.free 2] ++ [])) none :=
  .pass .done (.no (.pass .done (.pause (.cut ⟨second,rfl⟩))))
example : (linked.1.advance after).isSome = true := by rfl

def observe (choice : Bool) := do
  let ops ← ScopeStackTests.select choice linked.2
  let (e,h) ← Owner.run (initial ++ ops)
  let (_,k) ← evalWith Heap.step e h after
  return (h.acc,e 5,h.data 5,h.epoch 5,h.data 2,h.epoch 2,k.data 5,k.epoch 5)

#guard observe true == some (50,some 5,some 50,0,some 20,0,none,1)
#guard observe false == some (50,some 5,some 50,0,some 30,1,none,1)

-- 同一条读指令只有获得授权才通过。授权 5 也不能顺便读 4。
example : (link input (.owned 4) 9 snoop [5]).isSome = true := by rfl
example : (link input (.owned 4) 9 both).isNone = true := by rfl
example : (link input .plain 9 (.enter first (.give 2)) [5,5]).isSome = true := by rfl
example : (link input .plain 9 (.enter (first ++ [.read 4]) (.give 2)) [5]).isNone = true := by rfl
-- 即使完全没有读取，也拒绝不存在的名字或与移交参数冲突的名字。
example : (link input (.owned 4) 9 (.give 4) [5,6]).isNone = true := by rfl
example : (link input (.owned 4) 9 (.give 4) [4]).isNone = true := by rfl
-- 不能靠另一个好分支、写回原值或生成的返回移动绕过权限。
example : (link input (.owned 4) 9 (.branch (.give 4) restored) [5]).isNone = true := by rfl
example : (link input (.owned 4) 9 (.give 5) [5]).isNone = true := by rfl
example : (link input (.owned 4) 9 (.enter [.move 5 6] (.give 4)) [5]).isNone = true := by rfl
example : (link input (.owned 4) 9 (.enter [.free 5] (.give 4)) [5]).isNone = true := by rfl

end SHITalgebra.Owner.StackSharedTests

namespace SHITalgebra.Owner.StackExclTests
open StackCall (link)
open ScopeStack (Path)

-- 4 移交，5 共享，6 独占借入，7 未传入。名字 6 故意绑定到槽 8。
def initial : List Instr := StackCallTests.initial ++ [.create 6 8 60,.create 7 7 70]
def input := (Frame.start.advance initial).get (by rfl)
def first : List Instr := [.create 2 2 20,.read 5,.write 6 61]
def second : List Instr := [.create 3 2 30,.read 6,.write 6 62]
def both : Path := .enter first (.branch (.give 2) (.leave (.enter second (.give 3))))
def linked := (link input (.owned 4) 9 both [5,5] [6]).get (by rfl)
def after : List Instr := [.read 6,.free 6,.free 5,.free 7,.free 9]

example : Structured.Observe linked.2 (first ++ [.move 2 9,.free 4]) (some .caller) :=
  .pass .done (.yes .done)
example : Structured.Observe linked.2
    (first ++ ([.free 2] ++ (second ++ [.move 3 9,.free 4]))) (some .caller) :=
  .pass .done (.no (.pass .done (.pass .done .done)))
example : (linked.1.advance after).isSome = true := by rfl

def observe (choice : Bool) := do
  let ops ← ScopeStackTests.select choice linked.2
  let (e,h) ← Owner.run (initial ++ ops)
  let (_,k) ← evalWith Heap.step e h after
  return (h.acc,e 6,h.data 8,h.epoch 8,h.data 5,h.data 7,h.data 4,k.acc,k.data 8,k.epoch 8)

-- 右臂弹栈后的第一次读取必须得到 61。调用者读到 62，再清理槽 8 一次。
#guard observe true == some (50,some 8,some 61,0,some 50,some 70,none,61,none,1)
#guard observe false == some (61,some 8,some 62,0,some 50,some 70,none,62,none,1)

def accepted (shared excl : List Name) (p : Path := .give 4) :=
  (link input (.owned 4) 9 p shared excl).isSome

-- 入口校验与函数体是否访问参数无关。
example : accepted [5,5] [6,7] = true := by rfl
example : accepted [5,5] [6,6] = false := by rfl
example : accepted [5,6] [6] = false := by rfl
example : accepted [5] [4] = false := by rfl
example : accepted [5] [8] = false := by rfl
example : accepted [5,6] [] both = false := by rfl
example : accepted [5] [6] (.give 6) = false := by rfl
example : accepted [5] [6] (.enter [.free 6] (.give 4)) = false := by rfl
example : accepted [5] [6] (.enter [.move 6 1] (.give 4)) = false := by rfl
example : accepted [5] [6] (.enter [.create 1 8 88] (.give 4)) = false := by rfl
example : accepted [5] [6] (.branch (.give 4) StackCallTests.restored) = false := by rfl
example : accepted [5] [6] (.enter [.read 7] (.give 4)) = false := by rfl
example : accepted [5] [6] (.enter [.write 7 71] (.give 4)) = false := by rfl

end SHITalgebra.Owner.StackExclTests

namespace SHITalgebra.Owner.StackLoanTests
open StackExclTests (initial input)
open ScopeStack (Path)

-- 6 → 10 → 11 对应 a → x → y，槽号为 8。另一个槽 7 可独立修改。
def outer := (Borrow.enter {} input.env .excl 6 10).get (by rfl)
def inner := (Borrow.enter outer input.env .shared 10 11).get (by rfl)
def first : List Instr := [.create 2 2 20,.read 11,.write 7 71]
def second : List Instr := [.create 3 2 30,.write 7 72,.read 11]
def both : Path := .enter first (.branch (.give 2) (.leave (.enter second (.give 3))))
def linked := (StackLoan.link inner input (.owned 4) 9 both [11] [7]).get (by rfl)

example : Structured.Observe linked.2
    ([.create 2 2 20,.read 6,.write 7 71] ++ [.move 2 9,.free 4]) (some .caller) :=
  .pass .done (.yes .done)
example : Structured.Observe linked.2
    ([.create 2 2 20,.read 6,.write 7 71] ++ ([.free 2] ++
      ([.create 3 2 30,.write 7 72,.read 6] ++ [.move 3 9,.free 4]))) (some .caller) :=
  .pass .done (.no (.pass .done (.pass .done .done)))

def observe (choice : Bool) := do
  let (_,before) ← Borrow.compile outer input.env (.atom (.write 10 61))
  let ops ← ScopeStackTests.select choice linked.2
  let (e,h) ← Owner.run (initial ++ before ++ ops)
  let (_,after) ← Borrow.compile outer e (.atom (.write 10 62))
  let (next,k) ← evalWith Heap.step e h after
  let (_,last) ← Borrow.compile {} next (.atom (.read 6))
  let (_,final) ← evalWith Heap.step next k last
  return (h.acc,e 6,e 11,h.data 7,h.data 8,k.data 8,final.acc,final.epoch 8)

#guard observe true == some (61,some 8,none,some 71,some 61,some 62,62,0)
#guard observe false == some (61,some 8,none,some 72,some 61,some 62,62,0)

def accepts (rd wr : List Name) (p : Path := .give 4) :=
  (StackLoan.link inner input (.owned 4) 9 p rd wr).isSome

-- x 保留读权，但须按实际传入的名字授权。原所有者 a 仍暂停。
example : accepts [10,11] [] (.enter [.read 10,.read 11] (.give 4)) = true := by rfl
example : accepts [11] [] (.enter [.read 10] (.give 4)) = false := by rfl
example : accepts [11] [] (.enter [.read 6] (.give 4)) = false := by rfl
example : accepts [6] [] = false := by rfl
example : accepts [] [10] = false := by rfl
example : accepts [] [11] = false := by rfl
example : accepts [10,11] [] (.branch (.give 4)
    (.enter [.write 10 61] (.give 4))) = false := by rfl
example : accepts [11] [] (.enter [.move 11 1] (.give 4)) = false := by rfl
example : accepts [11] [] (.give 11) = false := by rfl
example : (StackLoan.link inner input (.pair (.owned 4) (.owned 6)) 9 (.give 4)).isNone = true := by rfl
example : (StackLoan.link inner input (.owned 4) 11 (.give 4)).isNone = true := by rfl
example : (StackLoan.link outer input (.owned 4) 9 (.enter [.write 10 62] (.give 4))
    [] [10]).isSome = true := by rfl
example : (Borrow.compile outer linked.1.env (.atom (.read 11))).isNone = true := by rfl
example : (Borrow.compile outer linked.1.env (.atom (.read 6))).isNone = true := by rfl
example : (Borrow.compile outer linked.1.env (.atom (.write 6 99))).isNone = true := by rfl

end SHITalgebra.Owner.StackLoanTests

namespace SHITalgebra.Owner.StackChainTests
open Storage.LoanJoin (descend)
open StackExclTests (initial input)
open StackLoanTests (outer)

-- 6 独占借给 10，再沿 11、12、13 连续共享。别名都指向槽 8。
def chain (names : List Name) := descend outer input.env 10 names
def deepest := (chain [11,12,13]).get (by rfl)
def path : ScopeStack.Path := .enter [.create 2 2 20,.read 13] (.branch
  (.enter [.write 7 71] (.give 2))
  (.leave (.enter [.create 3 2 30,.write 7 72,.read 11] (.give 3))))
def linked := (StackLoan.link deepest input (.owned 4) 9 path [11,13] [7]).get (by rfl)

def rights (keep : List Name) := do
  let mid ← chain keep
  let can := fun i => (Borrow.compile mid linked.1.env (.atom i)).isSome
  return ([6,10,11,12,13].map (fun z => can (.read z)),
          [6,10,11,12,13].map (fun z => can (.write z 64)))

#guard rights [11,12,13] == some ([false,true,true,true,true],[false,false,false,false,false])
#guard rights [11,12] == some ([false,true,true,true,false],[false,false,false,false,false])
#guard rights [11] == some ([false,true,true,false,false],[false,false,false,false,false])
#guard rights [] == some ([false,true,false,false,false],[false,true,false,false,false])

def observe (choice : Bool) := do
  let (_,before) ← Borrow.compile outer input.env (.atom (.write 10 61))
  let ops ← ScopeStackTests.select choice linked.2
  let (e,h) ← Owner.run (initial ++ before ++ ops)
  let mid ← chain [11]
  let (_,read) ← Borrow.compile mid e (.atom (.read 11))
  let (_,write) ← Borrow.compile outer e (.atom (.write 10 64))
  let (_,k) ← evalWith Heap.step e h (read ++ write)
  return (e 6,e 9,k.acc,k.data 8,k.epoch 8,k.data 7,k.data 2,k.epoch 2)

#guard observe true == some (some 8,some 2,61,some 64,0,some 71,some 20,0)
#guard observe false == some (some 8,some 2,61,some 64,0,some 72,some 30,1)

example : (chain [11,12,11]).isNone = true := by rfl
example : (chain [11,10]).isNone = true := by rfl
example : (chain [11,7]).isNone = true := by rfl
example : (StackLoan.link deepest input (.owned 4) 9 path [13] [7]).isNone = true := by rfl
example : (StackLoan.link deepest input (.owned 4) 9 (.give 4) [] [10]).isNone = true := by rfl
example : (StackLoan.link deepest input (.owned 4) 12 (.give 4)).isNone = true := by rfl
example : (Borrow.enter deepest input.env .excl 13 14).isNone = true := by rfl
example : (Borrow.enter deepest input.env .excl 10 14).isNone = true := by rfl
example : (Borrow.enter deepest input.env .shared 6 14).isNone = true := by rfl
example : (Borrow.enter outer linked.1.env .excl 10 11).isSome = true := by rfl

end SHITalgebra.Owner.StackChainTests

namespace SHITalgebra.Owner.StackComposeTests
open StackChainTests (chain linked)
open StackExclTests (input initial)
open StackLoanTests (outer)
open ScopeStack (Path)

-- 退出 13、12，保留 11。第二次调用只链接一次，移交第一次返回的 9。
def mid := (chain [11]).get (by rfl)
def second : Path := .enter [.read 11,.create 14 4 44] (.branch
  (.enter [.read 7] (.give 14)) (.enter [.read 9] (.give 14)))
def next := (StackLoan.link mid linked.1 (.owned 9) 15 second [11,7]).get (by rfl)

example : Structured.Observe next.2 [.read 6] none :=
  .pause (.cut ⟨[.create 14 4 44],rfl⟩)
example : Structured.Observe next.2
    ([.read 6,.create 14 4 44] ++ ([.read 7] ++ [.move 14 15,.free 9])) (some .caller) :=
  .pass .done (.yes (.pass .done .done))
example : Structured.Observe next.2
    ([.read 6,.create 14 4 44] ++ ([.read 9] ++ [.move 14 15,.free 9])) (some .caller) :=
  .pass .done (.no (.pass .done .done))

def observe (a b : Bool) := do
  let (_,before) ← Borrow.compile outer input.env (.atom (.write 10 61))
  let xs ← ScopeStackTests.select a linked.2
  let ys ← ScopeStackTests.select b next.2
  let (e,h) ← Owner.run (initial ++ before ++ xs)
  let (_,partialHeap) ← evalWith Heap.step e h (ys.take 1)
  let (last,k) ← evalWith Heap.step e h ys
  return (partialHeap.acc,k.acc,last 9,last 15,k.epoch 2,k.epoch 4,k.data 8,k.epoch 8)

-- 左臂读取槽 7 的新值，右臂读取返回槽 2 的实际内容。槽 4 在新世代复用。
#guard observe true true == some (61,71,none,some 4,1,1,some 61,0)
#guard observe true false == some (61,20,none,some 4,1,1,some 61,0)
#guard observe false true == some (61,72,none,some 4,2,1,some 61,0)
#guard observe false false == some (61,30,none,some 4,2,1,some 61,0)

def accepts (rd wr : List Name) (body : Path := .give 9) :=
  (StackLoan.link mid linked.1 (.owned 9) 15 body rd wr).isSome

-- 原入口没有结果名 9。退出的名字即使没有实际读写也不能传入。
example : (StackLoan.link mid input (.owned 9) 15 second [11,7]).isNone = true := by rfl
example : accepts [12] [] = false := by rfl
example : accepts [] [13] = false := by rfl
example : (StackLoan.link mid linked.1 (.owned 12) 15 (.give 12)).isNone = true := by rfl
example : accepts [11] [] (.enter [.read 12] (.give 9)) = false := by rfl
example : accepts [] [10] (.enter [.write 10 61] (.give 9)) = false := by rfl
example : accepts [] [6] = false := by rfl
example : accepts [] [11] = false := by rfl
example : accepts [] [] (.enter [.create 12 4 22] (.give 12)) = true := by rfl
example : accepts [] [] (.enter [.create 11 4 22] (.give 11)) = false := by rfl
example : (StackLoan.link outer linked.1 (.owned 9) 15 (.enter [.write 10 64] (.give 9))
    [] [10]).isSome = true := by rfl

end SHITalgebra.Owner.StackComposeTests

namespace SHITalgebra.Owner.StackSeriesTests
open StackSeries (State Site Trace)
open StackExclTests (input initial)
open StackLoanTests (outer)

def start : State := ⟨input,[11,12,13]⟩
def first : Site := ⟨.owned 4,9,StackChainTests.path,[11,13],[7],1,[]⟩
def second : Site := ⟨.owned 9,15,StackComposeTests.second,[11,7],[],1,[]⟩
def third : Site := ⟨.owned 15,16,.enter [.read 11,.read 15] (.give 15),[11],[],1,[]⟩
def series := StackSeries.check outer 10 start
def linked := (series [first,second,third]).get (by rfl)
def a : List Instr := [.create 2 2 20,.read 6] ++ ([.write 7 71] ++ [.move 2 9,.free 4])
def b : List Instr := [.read 6,.create 14 4 44] ++ ([.read 7] ++ [.move 14 15,.free 9])

example : Trace linked.2 (a ++ (b ++ [.read 6])) false :=
  .next (.pass .done (.yes (.pass .done .done)))
    (.next (.pass .done (.yes (.pass .done .done))) (.pause (.pause (.cut ⟨[.read 15],rfl⟩))))
example : Trace linked.2 (a ++ (b ++ (([.read 6,.read 15] ++ [.move 15 16]) ++ []))) true :=
  .next (.pass .done (.yes (.pass .done .done)))
    (.next (.pass .done (.yes (.pass .done .done))) (.next (.pass .done .done) .done))
example : Trace [] [] true := .done
example : (series []).isSome = true := by rfl
example : linked.1.names = [] := by rfl
example : (series [first,second,{third with pop := 0}]).isSome = true := by rfl
example : (series [first,second,{third with pop := 2}]).isNone = true := by rfl
example : (series [first,{second with pop := 2},third]).isNone = true := by rfl
example : (series [first,second,{third with shared := [11,12]}]).isNone = true := by rfl
example : (series [first,second,{third with excl := [10]}]).isNone = true := by rfl
example : (series [first,second,{third with arg := .owned 9}]).isNone = true := by rfl

-- 返回后分别保留一层、退出全部。第三次调用时共享根仍冻结。
def observe (u v : Bool) (pop : Nat) := do
  let (last,[ca,cb,cc]) ← series [first,second,{third with pop := pop}] | none
  let (_,before) ← Borrow.compile outer input.env (.atom (.write 10 61))
  let xs ← ScopeStackTests.select u ca
  let ys ← ScopeStackTests.select v cb
  let zs ← ScopeStackTests.select true cc
  let (e,h) ← Owner.run (initial ++ before ++ xs ++ ys)
  let (_,paused) ← evalWith Heap.step e h (zs.take 1)
  let (env,k) ← evalWith Heap.step e h zs
  let mid ← Storage.LoanJoin.descend outer env 10 last.names
  let write := Borrow.compile mid env (.atom (.write 10 64))
  let final ← evalWith Heap.step env k ((write.map Prod.snd).getD [])
  return (h.acc,paused.acc,k.acc,env 16,k.data 7,k.epoch 2,write.isSome,final.2.data 8,final.2.epoch 8)

#guard observe true true 0 == some (71,61,44,some 4,some 71,1,false,some 61,0)
#guard observe true true 1 == some (71,61,44,some 4,some 71,1,true,some 64,0)
#guard observe false true 1 == some (72,61,44,some 4,some 72,2,true,some 64,0)
#guard observe true false 1 == some (20,61,44,some 4,some 71,1,true,some 64,0)
#guard observe false false 1 == some (30,61,44,some 4,some 72,2,true,some 64,0)

end SHITalgebra.Owner.StackSeriesTests

namespace SHITalgebra.Owner.StackGrowTests
open StackSeries (Site Trace)
open StackSeriesTests (first second third series a)
open StackLoanTests (outer)
open StackExclTests (input initial)

-- [11,12,13] → [11,17,18,19] → [11,17,20] → []。
def grow : Site := {first with pop := 2, push := [17,18,19]}
def turn : Site := {second with
  path := .enter [.read 19,.create 14 4 44]
    (.branch (.enter [.read 7] (.give 14)) (.enter [.read 9] (.give 14)))
  shared := [19,7], pop := 2, push := [20]}
def finish : Site := {third with
  path := .enter [.read 20,.read 17] (.give 15), shared := [17,20], pop := 3}
def linked := (series [grow,turn,finish]).get (by rfl)

example : (series [grow]).map (·.1.names) = some [11,17,18,19] := by rfl
example : (series [grow,turn]).map (·.1.names) = some [11,17,20] := by rfl
example : linked.1.names = [] := by rfl
example : Trace linked.2 (a ++ [.read 6]) false :=
  .next (.pass .done (.yes (.pass .done .done))) (.pause (.pause (.cut ⟨[.create 14 4 44],rfl⟩)))

-- 返回槽 9 现已占用，移出的名字 4 已可重新绑定。未使用的新名字也要检查。
example : (series [{grow with push := [9]}]).isNone = true := by rfl
example : (series [{grow with push := [4]}]).isSome = true := by rfl
example : (series [{grow with push := [17,11]}]).isNone = true := by rfl
example : (series [{grow with push := [17,17]}]).isNone = true := by rfl
example : (series [{grow with push := [10]}]).isNone = true := by rfl
example : (series [{grow with pop := 3}]).isNone = true := by rfl
example : (series [{grow with pop := 0}]).isSome = true := by rfl
example : (series [grow,{turn with shared := [19,7,12]}]).isNone = true := by rfl
example : (series [grow,{turn with excl := [10]}]).isNone = true := by rfl
example : (series [grow,turn,{finish with shared := [17,20,19]}]).isNone = true := by rfl
example : (series [grow,turn,{finish with excl := [18]}]).isNone = true := by rfl
example : (series [grow,turn,{finish with excl := [20]}]).isNone = true := by rfl
-- 显式重新借出 12 才能用同一名字读取。
def readOld : Site := {turn with path := .enter [.read 12] (.give 9), shared := [12]}
example : (series [grow,readOld]).isNone = true := by rfl
example : (series [{grow with push := [12,19]},readOld]).isSome = true := by rfl

def observe (u v : Bool) := do
  let (last,[ca,cb,cc]) ← series [grow,turn,finish] | none
  let (_,before) ← Borrow.compile outer input.env (.atom (.write 10 61))
  let xs ← ScopeStackTests.select u ca
  let ys ← ScopeStackTests.select v cb
  let zs ← ScopeStackTests.select true cc
  let (e,h) ← Owner.run (initial ++ before ++ xs)
  let (_,fresh) ← evalWith Heap.step e h (ys.take 1)
  let (env,k) ← evalWith Heap.step e h ys
  let (_,again) ← evalWith Heap.step env k (zs.take 1)
  let (out,done) ← evalWith Heap.step env k zs
  let back ← Storage.LoanJoin.descend outer out 10 last.names
  let (_,write) ← Borrow.compile back out (.atom (.write 10 64))
  let (_,final) ← evalWith Heap.step out done write
  return (fresh.acc,k.acc,again.acc,done.acc,final.data 7,final.data 8,final.epoch 8,out 16)

#guard observe true true == some (61,71,61,61,some 71,some 64,0,some 4)
#guard observe false true == some (61,72,61,61,some 72,some 64,0,some 4)
#guard observe true false == some (61,20,61,61,some 71,some 64,0,some 4)
#guard observe false false == some (61,30,61,61,some 72,some 64,0,some 4)

end SHITalgebra.Owner.StackGrowTests

namespace SHITalgebra.Owner.StackExclusiveTests
open StackSeries (State Site Trace)
open StackExclTests (input initial)
open StackLoanTests (outer)

-- 所有者 6 指向槽 8。外层 10 将独占权逐层交给 11 和 12。
def start : State := ⟨input,[11,12]⟩
def first : Site := ⟨.owned 4,9,.branch (.enter [.write 12 71] (.give 4))
  (.enter [.write 12 72] (.give 4)),[],[12],1,[]⟩
def second : Site := ⟨.owned 9,15,.enter [.read 11,.write 11 73] (.give 9),[],[11],1,[]⟩
def series := StackExclusive.check outer 10 start
def linked := (series [first,second]).get (by rfl)

example : Trace linked.2 (([.write 6 71] ++ [.move 4 9]) ++ [.read 6]) false :=
  .next (.yes (.pass .done .done)) (.pause (.pause (.cut ⟨[.write 6 73],rfl⟩)))
example : Trace linked.2 (([.write 6 72] ++ [.move 4 9]) ++
    (([.read 6,.write 6 73] ++ [.move 9 15]) ++ [])) true :=
  .next (.no (.pass .done .done)) (.next (.pass .done .done) .done)
example : (series [first]).map (·.1.names) = some [11] := by rfl
example : linked.1.names = [] := by rfl
example : (series [{first with shared := [11]}]).isNone = true := by rfl
example : (series [{first with shared := [6]}]).isNone = true := by rfl
example : (series [{first with excl := [10,12]}]).isNone = true := by rfl
example : (series [{first with path := .branch (.give 4) (.enter [.read 11] (.give 4))}]).isNone = true := by rfl
example : (series [{first with path := .enter [.free 12] (.give 4)}]).isNone = true := by rfl
example : (series [{first with path := .give 12}]).isNone = true := by rfl
example : (series [{first with arg := .owned 6}]).isNone = true := by rfl
example : (series [{first with push := [9]}]).isNone = true := by rfl
example : (series [{first with push := [11]}]).isNone = true := by rfl
example : (series [{first with pop := 2,push := [13]}]).isNone = true := by rfl
example : (StackExclusive.descend StackLoanTests.inner input.env 11 [12]).isNone = true := by rfl
example : (series [first,{second with shared := [10]}]).isNone = true := by rfl
example : (series [first,{second with shared := [6]}]).isNone = true := by rfl
example : (series [{first with pop := 0},second]).isNone = true := by rfl

def again : Site := {second with path := .enter [.read 12,.write 12 73] (.give 9),excl := [12],pop := 2}
example : (series [first,{again with pop := 1}]).isNone = true := by rfl
example : (series [{first with push := [12]},again]).isSome = true := by rfl
example : (series [{first with push := [12,13]},again]).isNone = true := by rfl

def observe (choice : Bool) := do
  let (last,[u,v]) ← series [first,second] | none
  let xs ← ScopeStackTests.select choice u
  let ys ← ScopeStackTests.select true v
  let (e,h) ← Owner.run (initial ++ xs)
  let (out,k) ← evalWith Heap.step e h ys
  let back ← StackExclusive.descend outer out 10 last.names
  let (_,read) ← Borrow.compile back out (.atom (.read 10))
  let (_,write) ← Borrow.compile back out (.atom (.write 10 74))
  let (_,seen) ← evalWith Heap.step out k read
  let (_,done) ← evalWith Heap.step out seen write
  let (_,root) ← Borrow.compile {} out (.atom (.read 6))
  let (_,final) ← evalWith Heap.step out done root
  return (h.data 8,k.acc,seen.acc,(Borrow.compile back out (.atom (.read 6))).isNone,
    final.acc,final.epoch 8,out 6,out 15)

#guard observe true == some (some 71,71,73,true,74,0,some 8,some 4)
#guard observe false == some (some 72,72,73,true,74,0,some 8,some 4)

end SHITalgebra.Owner.StackExclusiveTests

namespace SHITalgebra.Owner.StackMixedTests
open StackSeries (State Site Trace)
open StackLoanTests (outer)
open StackExclTests (input initial)
open StackMixed (walk)

-- 形状由实际 enter 检查。重复使用已有名字即使模式顺序正确也会失败。
example : (walk outer input.env 10 []).isSome = true := by rfl
example : (walk outer input.env 10 [(.shared,11),(.shared,12)]).isSome = true := by rfl
example : (walk outer input.env 10 [(.excl,11),(.excl,12)]).isSome = true := by rfl
example : (walk outer input.env 10 [(.excl,11),(.shared,12)]).isSome = true := by rfl
example : (walk outer input.env 10 [(.shared,11),(.excl,12)]).isNone = true := by rfl
example : (walk outer input.env 10 [(.excl,11),(.shared,12),(.shared,13),(.excl,14)]).isNone = true := by rfl
example : (walk outer input.env 10 [(.excl,11),(.shared,11)]).isNone = true := by rfl

-- 6 → 10 → 11 → 12 独占，12 借出共享链 [13,14]，中途改成 [13,16]。
def start : State := ⟨input,[13,14]⟩
def first : Site := ⟨.owned 4,9,.branch (.enter [.read 12,.write 7 71] (.give 4))
  (.enter [.read 14,.write 7 72] (.give 4)),[12,14],[7],1,[16]⟩
def second : Site := ⟨.owned 9,15,.enter [.read 13,.read 16] (.give 9),[13,16],[],2,[]⟩
def third : Site := ⟨.owned 15,17,.enter [.read 12,.write 12 73] (.give 15),[],[12],1,[]⟩
def fourth : Site := ⟨.owned 17,18,.enter [.read 11,.write 11 74] (.give 17),[],[11],1,[]⟩
def link := StackMixed.link outer 10 [11,12] start
def linked := (link [first,second] [third,fourth]).get (by rfl)

example : linked.1.names = [] := by rfl
example : (link [] []).isNone = true := by rfl
example : (link [first,second] []).isSome = true := by rfl
example : (link [first,{second with pop := 1}] [third]).isNone = true := by rfl
example : (link [first,{second with pop := 1}] []).isNone = true := by rfl
example : (link [{first with shared := [11,12,14]},second] [third]).isNone = true := by rfl
example : (link [{first with shared := [6,12,14]},second] [third]).isNone = true := by rfl
example : (link [{first with ret := 11,pop := 2,push := []}] []).isNone = true := by rfl
example : (link [first,{second with shared := [13,16,14]}] [third]).isNone = true := by rfl
example : (link [first,{second with excl := [12]}] [third]).isNone = true := by rfl
example : (link [first,second] [{third with shared := [11]}]).isNone = true := by rfl
example : (link [first,second] [{third with shared := [16]}]).isNone = true := by rfl
example : (link [first,second] [{third with arg := .owned 4}]).isNone = true := by rfl
example : (link [first,second] [{third with pop := 0},fourth]).isNone = true := by rfl

-- 在两个阶段内各停一次。两次都已将源名解析成根 6。
example : Trace linked.2 [.read 6] false :=
  .pause (.yes (.pause (.cut ⟨[.write 7 71],rfl⟩)))
example : Trace linked.2 (([.read 6,.write 7 72] ++ [.move 4 9]) ++
    (([.read 6,.read 6] ++ [.move 9 15]) ++ [.read 6])) false :=
  .next (.no (.pass .done .done)) (.next (.pass .done .done) (.pause (.pause (.cut ⟨[.write 6 73],rfl⟩))))

def observe (choice : Bool) := do
  let (last,[u,v,w,t]) ← link [first,second] [third,fourth] | none
  let us ← ScopeStackTests.select choice u
  let vs ← ScopeStackTests.select true v
  let ws ← ScopeStackTests.select true w
  let ts ← ScopeStackTests.select true t
  let (e,h) ← Owner.run (initial ++ us ++ vs)
  let (f,k) ← evalWith Heap.step e h ws
  let (g,m) ← evalWith Heap.step f k ts
  let back ← StackExclusive.descend outer g 10 last.names
  let (_,read) ← Borrow.compile back g (.atom (.read 10))
  let (_,done) ← evalWith Heap.step g m read
  return (h.acc,k.acc,m.acc,done.acc,done.data 7,done.epoch 8,g 6,g 18)

#guard observe true == some (60,60,73,74,some 71,0,some 8,some 4)
#guard observe false == some (60,60,73,74,some 72,0,some 8,some 4)

end SHITalgebra.Owner.StackMixedTests

namespace SHITalgebra.Owner.StackRoundsTests
open StackSeries (State Site Trace)
open StackRounds (Round)
open StackLoanTests (outer)
open StackExclTests (input initial)

-- 三轮的独占栈依次是 [11,12]、[11,12]、[11]，最后交回 10。
def start : State := ⟨input,[11,12]⟩
def series := StackRounds.check outer 10 start
def readAt (src dst z : Name) : Site :=
  ⟨.owned src,dst,.enter [.read z] (.give src),[z],[],1,[]⟩
def a : Round := ⟨[14],[readAt 4 9 14],
  [⟨.owned 9,15,.branch (.enter [.write 12 71] (.give 9))
    (.enter [.write 12 72] (.give 9)),[],[12],0,[]⟩]⟩
def b : Round := ⟨[16],[readAt 15 17 16],
  [⟨.owned 17,18,.branch (.enter [.write 12 73] (.give 17))
    (.enter [.write 12 74] (.give 17)),[],[12],1,[]⟩]⟩
def c : Round := ⟨[14],[readAt 18 19 14],
  [⟨.owned 19,20,.enter [.write 11 75] (.give 19),[],[11],1,[]⟩]⟩
def linked := (series [a,b,c]).get (by rfl)

example : (series []).map (·.1.names) = some [11,12] := by rfl
example : (series [a]).map (·.1.names) = some [11,12] := by rfl
example : (series [a,b]).map (·.1.names) = some [11] := by rfl
example : linked.1.names = [] := by rfl
example : linked.2.length = 6 := by rfl

-- 旧读者、旧实参和提前恢复的祖先都不能越过轮次边界。
example : (series [a,{b with shared := [readAt 15 17 14]}]).isNone = true := by rfl
example : (series [a,{b with readers := [14],shared := [readAt 15 17 14]}]).isSome = true := by rfl
example : (series [a,{b with shared := [readAt 4 17 16]}]).isNone = true := by rfl
example : (series [a,{b with shared := [readAt 15 17 11]}]).isNone = true := by rfl
example : (series [a,{b with shared := [readAt 15 17 12]}]).isSome = true := by rfl
example : (series [a,{b with readers := [15,16]}]).isNone = true := by rfl
example : (series [a,{b with readers := [11,16]}]).isNone = true := by rfl
example : (series [a,{b with readers := [13,16]}]).isNone = true := by rfl
example : (series [a,b,{c with shared := [readAt 18 19 12]}]).isNone = true := by rfl
example : (series [a,b,{c with readers := [12],shared := [readAt 18 19 12]}]).isSome = true := by rfl
example : (series [a,b,{c with shared := [readAt 18 19 11]}]).isSome = true := by rfl
example : (series [a,b,{c with shared := [readAt 18 19 10]}]).isNone = true := by rfl

-- 第二轮刚读完、第三轮写完但尚未交接返回值，都属于前缀。
example : Trace linked.2 (([.read 6] ++ [.move 4 9]) ++
    (([.write 6 71] ++ [.move 9 15]) ++ [.read 6])) false :=
  .next (.pass .done .done) (.next (.yes (.pass .done .done)) (.pause (.pause (.cut ⟨[],rfl⟩))))
example : Trace linked.2 (([.read 6] ++ [.move 4 9]) ++
    (([.write 6 71] ++ [.move 9 15]) ++ (([.read 6] ++ [.move 15 17]) ++
    (([.write 6 74] ++ [.move 17 18]) ++ (([.read 6] ++ [.move 18 19]) ++ [.write 6 75]))))) false :=
  .next (.pass .done .done) (.next (.yes (.pass .done .done)) (.next (.pass .done .done)
    (.next (.no (.pass .done .done)) (.next (.pass .done .done) (.pause (.pause (.cut ⟨[],rfl⟩)))))))

def observe (u v : Bool) := do
  let (last,[ar,aw,br,bw,cr,cw]) ← series [a,b,c] | none
  let (e,h) ← Owner.run (initial ++ (← ScopeStackTests.select true ar))
  let (f,k) ← evalWith Heap.step e h
    ((← ScopeStackTests.select u aw) ++ (← ScopeStackTests.select true br))
  let (g,m) ← evalWith Heap.step f k
    ((← ScopeStackTests.select v bw) ++ (← ScopeStackTests.select true cr))
  let (env,done) ← evalWith Heap.step g m (← ScopeStackTests.select true cw)
  let back ← StackExclusive.descend outer env 10 last.names
  let (_,read) ← Borrow.compile back env (.atom (.read 10))
  let (_,final) ← evalWith Heap.step env done read
  return (h.acc,k.acc,m.acc,final.acc,final.epoch 8,env 6,env 20)

#guard observe true true == some (60,71,73,75,0,some 8,some 4)
#guard observe true false == some (60,71,74,75,0,some 8,some 4)
#guard observe false true == some (60,72,73,75,0,some 8,some 4)
#guard observe false false == some (60,72,74,75,0,some 8,some 4)

-- 4 → 9 → 4 还原入口绑定，12 仍持有独占权，槽值可以与入口不同。
def cycleRound : Round := ⟨[14],[readAt 4 9 14],
  [⟨.owned 9,4,.branch (.enter [.write 12 71] (.give 9))
    (.enter [.write 12 72] (.give 9)),[],[12],0,[]⟩]⟩
def once := (series [cycleRound]).get (by rfl)

theorem closed : series [cycleRound] = some (start,once.2) :=
  StackBackedge.loop_iff.mp (by rfl)

example (n : Nat) : series (List.replicate n [cycleRound]).flatten =
    some (start,(List.replicate n once.2).flatten) := StackRounds.repeatable closed n

-- 同样的栈深度仍可能改变实参绑定。a 交回 15，第二次再交出 4 应失败。
example : (series [a,a]).isNone = true := by rfl

def repeatValues := do
  let [rd,wr] ← StackBackedge.loop? outer 10 start [cycleRound] | none
  let read ← ScopeStackTests.select true rd
  let (e,h) ← Owner.run (initial ++ read ++ (← ScopeStackTests.select true wr))
  let (f,k) ← evalWith Heap.step e h (read ++ (← ScopeStackTests.select false wr))
  let (_,m) ← evalWith Heap.step f k read
  return (h.acc,k.acc,m.acc,m.epoch 8)

#guard repeatValues == some (60,71,72,0)

end SHITalgebra.Owner.StackRoundsTests

namespace SHITalgebra.Owner.StackBackedgeTests
open StackSeries (State Site)
open StackRounds (Round)
open StackRoundsTests (start series readAt a cycleRound)
open StackLoanTests (outer)
open StackExclTests (input)
open StackBackedge (loop? candidates changed)

def accepts (rs : List Round) := (loop? outer 10 start rs).isSome
def changes (rs : List Round) := (series rs).map fun result => changed start result.1 rs

example : accepts [] = true := by rfl
example : candidates [cycleRound] = [9,4] := by rfl
example : accepts [cycleRound] = true := by rfl
example : changes [cycleRound] = some [] := by rfl
example : accepts [a] = false := by rfl
example : changes [a] = some [4,15] := by rfl

-- 只要求整段闭合。第一轮把 4 移给 15，第二轮归还原槽。
def give (x y : Name) : Site := ⟨.owned x,y,.give x,[],[],0,[]⟩
def restore : Round := ⟨[],[],[give 15 4]⟩
example : accepts [a,restore] = true := by rfl
example : accepts [restore] = false := by rfl
example : changes [restore] = none := by rfl

-- 相同的活名字和活槽集合，4 和 5 的绑定互换。
def swapSlots : Round := ⟨[],[],[give 4 9,give 5 4,give 9 5]⟩
example : changes [swapSlots] = some [4,5] := by rfl
example : accepts [swapSlots] = false := by rfl
example : accepts [swapSlots,swapSlots] = true := by rfl

-- 返回 4 的原槽，只有嵌套在变体中的第二个移交叶子 5 已被清理。
def packed : Round := ⟨[14],[{readAt 4 9 14 with
    arg := .pair (.owned 4) (.variant 1 (.owned 5))}],[give 9 4]⟩
example : changes [packed] = some [5] := by rfl
example : accepts [packed] = false := by rfl

-- 无所有权实参，唯一变化来自返回名 9。临时名 2 在出口已不可见。
def make : Round := ⟨[],[],[⟨.plain,9,.enter [.create 2 2 22] (.give 2),[],[],0,[]⟩]⟩
example : candidates [make] = [9] := by rfl
example : changes [make] = some [9] := by rfl
example : accepts [make] = false := by rfl

-- 交换栈中间两层。深度、名字集合、栈顶和资源帧都相同。
def deep : State := ⟨input,[11,12,13,14]⟩
def reorder (names : List Name) : Round := ⟨[16],[readAt 4 9 16],
  [{give 9 4 with pop := 3,push := names}]⟩
def permuted := reorder [13,12,14]
def deepSeries := StackRounds.check outer 10 deep
def after := (deepSeries [permuted]).get (by rfl)
example : changed deep after.1 [permuted] = [] := by rfl
example : after.1.names = [11,13,12,14] := by rfl
example : (loop? outer 10 deep [permuted]).isNone = true := by rfl
example : (loop? outer 10 deep [reorder [12,13,14]]).isSome = true := by rfl

-- 弹出 14 后，原链只允许 13 读，交换过的链只允许 12 读。
def seeParent (z : Name) : Round := ⟨[],[],[{give 4 9 with pop := 1},
  ⟨.owned 9,4,.enter [.read z] (.give 9),[z],[],0,[]⟩]⟩
example : (deepSeries [seeParent 13]).isSome = true := by rfl
example : (deepSeries [seeParent 12]).isNone = true := by rfl
example : (deepSeries [permuted,seeParent 13]).isNone = true := by rfl
example : (deepSeries [permuted,seeParent 12]).isSome = true := by rfl

def report := (accepts [a],accepts [a,restore],changes [packed],changes [swapSlots],
  (loop? outer 10 deep [permuted]).isSome)
#guard report == (false,true,some [5],some [4,5],false)

end SHITalgebra.Owner.StackBackedgeTests

namespace SHITalgebra.Owner.StackWhileTests
open StackSeries (Trace)
open StackRounds (Round)
open StackRoundsTests (start readAt series)
open StackBackedgeTests (give)
open StackExclTests (initial)
open StackLoanTests (outer)
open StackWhile (expand)

-- 条件读原槽，4 → 15 → 9，独占栈顶从 12 换为 13。再次求值时已是 13。
def test : Round := ⟨[14],[readAt 4 15 14],[{give 15 9 with pop := 1,push := [13]}]⟩
def body : Round := ⟨[],[],[⟨.owned 9,4,.branch (.enter [.write 13 71] (.give 9))
  (.enter [.write 13 72] (.give 9)),[],[13],0,[]⟩]⟩
def checked := (StackWhile.check outer 10 start [test] [body]).get (by rfl)
def head := checked.1
def first := checked.2.1
def back := checked.2.2
def after := StackRounds.check outer 10 head
def exitAt (src z : Name) : Round :=
  ⟨[],[],[⟨.owned src,20,.enter [.read z] (.give src),[z],[],1,[]⟩]⟩

example : head.names = [11,13] := by rfl
example : head.frame.env 4 = none := by rfl
example : head.frame.env 9 = some 4 := by rfl
example : first.length = 2 := by rfl
example : back.length = 3 := by rfl
example : (after [exitAt 9 13]).isSome = true := by rfl
example : (after [exitAt 4 13]).isNone = true := by rfl
example : (after [exitAt 9 12]).isNone = true := by rfl

-- T 接 B 若强制恢复循环前的状态，会拒绝这个合法例子。B 单独也不恢复判断点。
example : (StackBackedge.loop? outer 10 start [test,body]).isNone = true := by rfl
example : (StackBackedge.loop? outer 10 head [body]).isNone = true := by rfl
example : (StackBackedge.loop? outer 10 head [body,test]).isSome = true := by rfl
example (n : Nat) : series (expand [test] [body,test] n) = some (head,expand first back n) :=
  StackWhile.unroll (base := outer) (x := 10) (a := start) (test := [test]) (body := [body])
    (by rfl) n

-- B 合法，但未交回 4，下一次条件失败。
def wrong : Round := ⟨[],[],[give 9 16]⟩
example : (series [test,wrong]).isSome = true := by rfl
example : (series [test,wrong,test]).isNone = true := by rfl
example : (StackWhile.check outer 10 start [test] [wrong]).isNone = true := by rfl

-- 零轮和一轮均能完成，但一轮额外搬走了 5，判断点不同。
def drift : Round := ⟨[],[],[give 9 4,give 5 17]⟩
example : (series [test,drift,test]).isSome = true := by rfl
example : (StackWhile.check outer 10 start [test] [drift]).isNone = true := by rfl
example : (StackWhile.check outer 10 start [body] []).isNone = true := by rfl
example : (StackWhile.check outer 10 start [] []).isSome = true := by rfl

-- 首次条件已读尚未移交、零轮退出、在下一次条件内暂停。
example : Trace (expand first back 0) [.read 6] false :=
  .pause (.pause (.cut ⟨[],rfl⟩))
example : Trace (expand first back 0) (([.read 6] ++ [.move 4 15]) ++
    ([.move 15 9] ++ [])) true :=
  .next (.pass .done .done) (.next .done .done)
example : Trace (expand first back 1) (([.read 6] ++ [.move 4 15]) ++
    ([.move 15 9] ++ (([.write 6 71] ++ [.move 9 4]) ++ [.read 6]))) false :=
  .next (.pass .done .done) (.next .done (.next (.yes (.pass .done .done))
    (.pause (.pause (.cut ⟨[],rfl⟩)))))

-- n 给出循环体执行次数，choice 只决定体内写入的值。
def observe (n : Nat) (choice : Bool) := do
  let (out,tail) ← after [exitAt 9 13]
  let calls ← (expand first back n).mapM (ScopeStackTests.select choice)
  let suffix ← tail.mapM (ScopeStackTests.select choice)
  let (e,h) ← Owner.run (initial ++ calls.flatten)
  let (f,k) ← evalWith Heap.step e h suffix.flatten
  return (h.acc,e 4,e 9,k.acc,k.epoch 8,f 20,out.names)

#guard observe 0 true == some (60,none,some 4,60,0,some 4,[11])
#guard observe 1 true == some (71,none,some 4,71,0,some 4,[11])
#guard observe 2 false == some (72,none,some 4,72,0,some 4,[11])

end SHITalgebra.Owner.StackWhileTests

namespace SHITalgebra.Owner.StackJumpTests
open StackSeries (Trace)
open StackRounds (Round)
open StackRoundsTests (start)
open StackLoanTests (outer)
open StackExclTests (initial)
open StackWhileTests (test exitAt)
open StackBackedgeTests (give)
open StackJump (Arm Loop edge)

-- 判断点持有 9。进入分支先转给 17，各臂使用同一临时槽，离开调用时清理。
def before : Round := ⟨[],[],[give 9 17]⟩
def write (dst n : Nat) : Round := ⟨[],[],[⟨.owned 17,dst,
  .enter [.create 2 2 22,.write 13 n] (.give 17),[],[13],0,[]⟩]⟩
def go : Arm := ⟨[write 4 71],.continueLoop⟩
def stop : Arm := ⟨[write 9 72],.breakLoop⟩
def normal : Arm := ⟨[write 18 73],.fallthrough⟩
-- 只有正常落下的路径交回 18。误入后段就会使用未绑定的名字。
def post : Round := ⟨[],[],[⟨.owned 18,4,.enter [.write 13 79] (.give 18),[],[13],0,[]⟩]⟩
def loopOf (left right : Arm) : Loop := ⟨[test],[before],fun b => if b then left else right,[post]⟩
def jumps := loopOf go stop
def mixed := loopOf normal stop
def runLoop := StackJump.check outer 10 start
def linked := (runLoop jumps).get (by rfl)
def plan (bs : List Bool) := linked.2.1 ++ StackJump.trace jumps linked.2.2 bs

example : edge jumps true = [before,write 4 71,test] := by rfl
example : edge jumps false = [before,write 9 72] := by rfl
example : edge mixed true = [before,write 18 73,post,test] := by rfl
example : (plan []).length = 2 := by rfl
example : (plan [true]).length = 6 := by rfl
example : (plan [false,true]).length = 4 := by rfl
example : (plan [true,false]).length = 8 := by rfl
example (bs : List Bool) : plan (false :: bs) = plan [false] := by rfl
example (bs : List Bool) : StackRounds.check outer 10 start
    (jumps.test ++ StackJump.trace jumps (edge jumps) bs) = some (linked.1,plan bs) :=
  StackJump.unroll (base := outer) (x := 10) (a := start) (p := jumps)
    (first := linked.2.1) (edges := linked.2.2) (by rfl) bs

-- 保持所有读写不变，仅改跳转，分别破坏出口、条件和后段的要求。
example : (runLoop (loopOf {go with flow := .breakLoop} stop)).isNone = true := by rfl
example : (runLoop (loopOf go {stop with flow := .continueLoop})).isNone = true := by rfl
example : (runLoop (loopOf {go with flow := .fallthrough} stop)).isNone = true := by rfl
example : (runLoop (loopOf {normal with flow := .continueLoop} stop)).isNone = true := by rfl
-- 名字 9 正确，但独占链少了一层。
def short : Arm := ⟨[⟨[],[],[{give 17 9 with pop := 1}]⟩],.breakLoop⟩
example : (runLoop (loopOf go short)).isNone = true := by rfl

example : Trace (plan [false,true]) (([.read 6] ++ [.move 4 15]) ++
    ([.move 15 9] ++ ([.move 9 17] ++ [.create 2 2 22]))) false :=
  .next (.pass .done .done) (.next .done (.next .done (.pause (.pause (.cut ⟨[.write 6 72],rfl⟩)))))
example : Trace (plan [true]) (([.read 6] ++ [.move 4 15]) ++
    ([.move 15 9] ++ ([.move 9 17] ++ (([.create 2 2 22,.write 6 71] ++
      [.move 17 4,.free 2]) ++ [.read 6])))) false :=
  .next (.pass .done .done) (.next .done (.next .done (.next (.pass .done .done)
    (.pause (.pause (.cut ⟨[],rfl⟩))))))

-- 比较最后一次条件与循环后调用的读数，并观察槽 2 的清理和根槽 8 的世代。
def observe (p : Loop) (choices : List Bool) := do
  let (head,first,edges) ← runLoop p
  let (_,tail) ← StackRounds.check outer 10 head [exitAt 9 13]
  let calls ← (first ++ StackJump.trace p edges choices).mapM (ScopeStackTests.select true)
  let suffix ← tail.mapM (ScopeStackTests.select true)
  let (e,h) ← Owner.run (initial ++ calls.flatten)
  let (f,k) ← evalWith Heap.step e h suffix.flatten
  return (h.acc,k.acc,h.epoch 2,h.data 2,e 9,f 20,k.epoch 8)

#guard observe jumps [] == some (60,60,0,none,some 4,some 4,0)
#guard observe jumps [true] == some (71,71,1,none,some 4,some 4,0)
#guard observe jumps [false,true] == some (60,72,1,none,some 4,some 4,0)
#guard observe jumps [true,true,false,true] == some (71,72,3,none,some 4,some 4,0)
#guard observe mixed [true] == some (79,79,1,none,some 4,some 4,0)

end SHITalgebra.Owner.StackJumpTests

namespace SHITalgebra.Owner.StackReturnTests
open StackReturn (Context Program Dest Plan)
open StackSeries (Trace)
open StackRounds (Round)
open StackJumpTests (before write go stop normal post)
open StackWhileTests (test)
open StackExclTests (initial)

-- 移入 4 和 5，借用 6，调用者另有不参与调用的 7。结果交给 30。
def ctx : Context := ⟨StackLoanTests.outer,10,StackRoundsTests.start,
  .pair (.owned 4) (.owned 5),30⟩
def localValue : Round := ⟨[],[],[⟨.plain,23,.enter [.create 3 3 33] (.give 3),[],[],0,[]⟩]⟩
-- 循环后的调用先读借入根，再写结果槽。提前返回不能运行它。
def tail : Round := ⟨[],[],[⟨.owned 9,20,
  .enter [.read 13,.write 9 49] (.give 9),[13],[],2,[]⟩]⟩
def early : StackReturn.Exit := ⟨18,[[23,18],[5,4]]⟩
def program (left : StackJump.Arm) (right : StackReturn.Exit) : Program :=
  ⟨[test],[before],fun i => if i then left.rounds else [write 18 73,localValue],
   fun i => if i then .loop left.flow else .caller right,[post],[tail],⟨20,[[20,5,4]]⟩⟩
def loop := program go early
def breaks := program stop early
def falls := program normal early
def build := StackReturn.check ctx
def compiled := (build loop).get (by rfl)
def plan (bs : List Bool) := StackReturn.run loop compiled.2 bs

example : compiled.1.env 30 = some 4 := by rfl
example : compiled.1.env 5 = none := by rfl
example : compiled.1.env 6 = some 8 := by rfl
example : compiled.1.env 7 = some 7 := by rfl
example : compiled.1.env 23 = none := by rfl
example : (compiled.1.advance [.read 30,.free 30,.read 6]).isSome = true := by rfl
example : (compiled.1.advance [.read 18]).isNone = true := by rfl
example (bs : List Bool) : plan (false :: bs) = plan [false] := by rfl
example (bs : List Bool) : plan (true :: false :: bs) = plan [true,false] := by rfl
example : (plan []).length = 4 := by rfl
example : (plan [false]).length = 6 := by rfl

-- 缺失内层或外层清理，错误清理保留项，用借用名交接，或者返回槽不一致。
example : (build (program go ⟨18,[[5]]⟩)).isNone = true := by rfl
example : (build (program go ⟨18,[[23]]⟩)).isNone = true := by rfl
example : (build (program go ⟨18,[[23],[5,7]]⟩)).isNone = true := by rfl
example : (build (program go ⟨18,[[23],[5,6]]⟩)).isNone = true := by rfl
example : (build (program go ⟨13,[[23,18],[5]]⟩)).isNone = true := by rfl
example : (build (program go ⟨23,[[23,18],[5]]⟩)).isNone = true := by rfl
example : (build (program go ⟨18,[[23],[5,30]]⟩)).isNone = true := by rfl
example : (build {loop with result := ⟨20,[[20]]⟩}).isNone = true := by rfl
example : (build (program {go with flow := .breakLoop} early)).isNone = true := by rfl
example : (StackReturn.check {ctx with ret := 13} loop).isNone = true := by rfl

-- 交接后先释放内层 23，再释放外层 5。中途也有合法的执行前缀。
def path (suffix : List Instr) :=
  ([Instr.read 6] ++ [.move 4 15]) ++ ([.move 15 9] ++ ([.move 9 17] ++
    (([.create 2 2 22,.write 6 73] ++ [.move 17 18,.free 2]) ++
      (([.create 3 3 33] ++ [.move 3 23]) ++ suffix))))
def cleanupOps : List Instr := [.move 18 30,.free 23,.free 5]
example : Trace (plan [false,true]) (path [.move 18 30,.free 23]) false :=
  .next (.pass .done .done) (.next .done (.next .done (.next (.pass .done .done)
    (.next (.pass .done .done) (.pause (.cut ⟨[.free 5],rfl⟩))))))
theorem returned : Trace (plan [false,true]) (path (cleanupOps ++ [])) true :=
  .next (.pass .done .done) (.next .done (.next .done (.next (.pass .done .done)
    (.next (.pass .done .done) (.next .done .done)))))
example : ReturnExit.check ctx.start.frame ctx.arg ctx.ret (path (cleanupOps ++ [])) =
    some compiled.1 :=
  StackReturn.exit_checked (p := loop) (q := compiled.2) (by rfl) [false,true] returned

def observe (p : Program) (bs : List Bool) := do
  let (_,q) ← build p
  let blocks ← (StackReturn.run p q bs).mapM (ScopeStackTests.select true)
  let (e,h) ← Owner.run (initial ++ blocks.flatten)
  let (_,k) ← evalWith Heap.step e h [.read 30,.free 30]
  return (h.acc,k.acc,h.data 8,h.data 7,h.epoch 2,h.epoch 3,h.epoch 5,k.epoch 4)

#guard observe loop [] == some (60,49,some 60,some 70,0,0,1,1)
#guard observe loop [true] == some (71,49,some 71,some 70,1,0,1,1)
#guard observe breaks [true,false] == some (72,49,some 72,some 70,1,0,1,1)
#guard observe falls [true] == some (79,49,some 79,some 70,1,0,1,1)
#guard observe loop [false,true] == some (60,40,some 73,some 70,1,1,1,1)
#guard observe loop [true,true,false,true] == some (71,40,some 73,some 70,3,1,1,1)

-- 提前交还槽 3 自身合法。两边都交还槽 3 时通过，与正常交还槽 4 混用才失败。
def fresh := {program go ⟨23,[[23,18],[5]]⟩ with
  tail := [localValue], result := ⟨23,[[23,9],[5]]⟩}
example : (build fresh).isSome = true := by rfl
example : (build {fresh with dest := loop.dest}).isNone = true := by rfl
#guard observe fresh [] == some (60,33,some 60,some 70,0,0,1,1)
#guard observe fresh [false] == some (60,33,some 73,some 70,1,0,1,1)

-- 只看内层调用时读取 7 合法，但它没有传给外层函数。
def hidden : Round := ⟨[],[],[⟨.owned 9,20,.enter [.read 7] (.give 9),[7],[],0,[]⟩]⟩
example : (StackRounds.check ctx.base ctx.lender ctx.start [test,hidden]).isSome = true := by rfl
example : (build {loop with tail := [hidden]}).isNone = true := by rfl

end SHITalgebra.Owner.StackReturnTests
