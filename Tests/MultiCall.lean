import Tests.Calls
import SHITalgebra.Derived.Call.MultiCall

namespace SHITalgebra.MultiCallTests
open Owner Owner.Borrow Owner.MultiCall

-- 三个输出原值分别为 70、80、90。共享输入 1、2、3 分别为 21、5、n。
def setup (n : Nat) : List Instr :=
  [.create 10 7 70,.create 20 8 80,.create 30 9 90,
   .create 1 11 21,.create 2 12 5,.create 3 13 n]

def add (dst x y : Name) : Job :=
  ⟨dst,⟨[1,2],SharedCallTests.sumBody,by rfl⟩,[x,y]⟩

def first := add 10 1 1
def second := add 20 1 2
def third := add 30 3 3
def pair := [first,third]
def triple := [first,second,third]

def accepted (jobs : List Job) := ((Frame.start.advance (setup 0)).bind fun f =>
    MultiCall.prepare {} f jobs).isSome
example : accepted [] = true := by rfl
example : accepted [first] = true := by rfl
example : accepted triple = true := by rfl
example : accepted [first,second,first] = false := by rfl
example : accepted [first,add 10 2 3] = false := by rfl
-- 单独看都能通过，放到一起时后一项读取了前一项的写入目标。
example : accepted [add 20 10 1] = true := by rfl
example : accepted [first,add 20 10 1] = false := by rfl
example : accepted [add 20 10 1,first] = false := by rfl
example : accepted [first,second,add 30 2 10] = false := by rfl
example : accepted [first,add 20 20 2] = false := by rfl
example : accepted [first,add 99 1 2] = false := by rfl
example : accepted [first,add 20 99 2] = false := by rfl
example : accepted [first,{second with args := [1]}] = false := by rfl

def loan (mode : Mode) (name : Name) (jobs : List Job) := (do
  let f ← Frame.start.advance (setup 0)
  let l ← enter {} f.env mode name 40
  MultiCall.prepare l f jobs).isSome

example : loan .shared 1 [first,add 20 1 40] = true := by rfl
example : loan .shared 10 triple = false := by rfl
example : loan .excl 10 [add 40 1 1,second] = true := by rfl
example : loan .excl 10 [add 40 1 1,add 20 40 2] = false := by rfl
example : loan .excl 10 [add 40 1 1,add 20 10 2] = false := by rfl
example : loan .excl 10 triple = false := by rfl

def observe (jobs : List Job) (n : Nat) (cs : Choices := []) := do
  let f ← Frame.start.advance (setup n)
  let (_,h) ← Owner.run (setup n)
  let plan ← MultiCall.prepare {} f jobs
  let (last,result) ← MultiCall.run plan h cs
  return (result,last.data 7,last.data 8,last.data 9,last.data 11,last.data 12,
    last.data 13,last.epoch 7,last.epoch 8,last.epoch 9)

example : observe [] 3 = some (.ok [],some 70,some 80,some 90,some 21,some 5,some 3,0,0,0) := by rfl
example : observe pair 3 =
    some (.ok [(7,42),(9,6)],some 42,some 80,some 6,some 21,some 5,some 3,0,0,0) := by rfl
example : observe triple 3 =
    some (.ok [(7,42),(8,26),(9,6)],some 42,some 26,some 6,some 21,some 5,some 3,0,0,0) := by rfl
example : observe triple 2147483647 =
    some (.ok [(7,42),(8,26),(9,4294967294)],some 42,some 26,some 4294967294,
      some 21,some 5,some 2147483647,0,0,0) := by rfl
example : observe pair 2147483648 =
    some (.error .overflow,some 70,some 80,some 90,some 21,some 5,some 2147483648,0,0,0) := by rfl
example : observe triple 2147483648 = observe pair 2147483648 := by rfl
example : observe [third,first,second] 2147483648 = observe pair 2147483648 := by rfl
example : observe [first,third,second] 2147483648 = observe pair 2147483648 := by rfl
example : (observe [first,first] 3).isSome = false := by rfl

def nested : Job :=
  ⟨20,⟨[1,2],SharedCallTests.nested (.read 2),by rfl⟩,[1,2]⟩
example : observe [first,nested,third] 3 [[],[.round false [] (.round true [.round true [] .done] .done)]]
    = observe triple 3 := by rfl

-- 成功和失败之后的所有权都交回原调用者，同一份清理代码可以接上。
def finish (n : Nat) (tail : List Instr) := (do
  let f ← Frame.start.advance (setup n)
  let (_,h) ← Owner.run (setup n)
  let plan ← MultiCall.prepare {} f triple
  let (last,_) ← MultiCall.run plan h []
  evalWith Heap.step f.env last tail).isSome
def release : List Instr := [.free 10,.free 20,.free 30,.free 1,.free 2,.free 3]
example : finish 3 release = true := by rfl
example : finish 2147483648 release = true := by rfl
example : finish 3 (release ++ [Instr.free 10]) = false := by rfl
example : finish 2147483648 (release ++ [Instr.free 20]) = false := by rfl

end SHITalgebra.MultiCallTests
