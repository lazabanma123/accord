import Tests.SameReturn
import SHITalgebra.Derived.Call.ReturnIdentity

namespace SHITalgebra.Owner.WriteSetTests
open RecursiveCallTests (setup frame site)
open WriteSet (writes)

def ordinary (v : Nat) := do
  let input ← Frame.start.advance [.create 20 3 0]
  WriteSet.direct SummaryTests.layout 20 input
    {CallTests.sample with after := [.write 20 v]} site .done

def other : RecursiveCall.Site :=
  ⟨10,.pair (.owned 11) (.owned 20),site.links⟩

def recursiveAt (p : RecursiveCall.Site) (steps : Nat) :=
  WriteSet.recursive RecursiveArgTests.pair 0 p
    (List.replicate 4 true ++ List.replicate steps false)

def mixed := do
  let f ← frame
  let (_,h) ← Owner.run setup
  let a ← ordinary 99
  let b ← recursiveAt other 8
  let slots ← writes f {} [a,b]
  let k ← WriteSet.run f {} h [a,b]
  let tail := [Instr.read 11, .read 10, .read 20]
  let _ ← f.advance tail
  let (_,last) ← evalWith Heap.step f.env k tail
  return (slots,k.data 1,k.data 2,k.data 3,k.epoch 3,k.data 4,k.data 5,last.acc)

-- 相同写入范围，倒序后结果不同。第一种顺序还原入口值 23。
def repeatSlot := do
  let f ← frame
  let (_,h) ← Owner.run setup
  let a ← ordinary 99
  let b ← ordinary 23
  let forward ← writes f {} [a,b]
  let reverse ← writes f {} [b,a]
  let first ← WriteSet.run f {} h [a]
  let restored ← WriteSet.run f {} h [a,b]
  let changed ← WriteSet.run f {} h [b,a]
  return (forward,reverse,h.data 3,first.data 3,restored.data 3,changed.data 3)

def checkFailures := do
  let f ← frame
  let (_,h) ← Owner.run setup
  let a ← ordinary 99
  let b ← recursiveAt other 8
  let busy ← Borrow.enter {} f.env .shared 10 88
  let waiting ← recursiveAt other 2
  return (writes f {} [],writes f busy [a],writes f busy [a,b],writes f {} [a,waiting],
    (WriteSet.run f {} h [a,waiting]).isNone)

example : (WriteSet.recursive RecursiveArgTests.replace 0 site []).isNone = true := by rfl
example : (do
    let input ← Frame.start.advance [.create 20 3 0]
    WriteSet.direct SummaryTests.layout 20 input SameReturnTests.replace site .done).isNone = true :=
  by rfl

#guard mixed == some ([3,1],some 42,some 18,some 99,1,some 40,some 50,99)
#guard repeatSlot == some ([3],[3],some 23,some 99,some 23,some 99)
#guard checkFailures == some (some [],some [3],none,some [3,1],true)

-- 两条路径都能接回同一后段，旧名在两条路径上都不能复用。
private def suffix (x : Name) := E.Program.check (.seq (.block [.create 20 3 99])
  (.seq (.branch (.block [.write 20 99]) (.block [.free 20,.create 20 3 99]))
    (.block [.move 20 21,.read x,.free 21])))

#guard (suffix 21).isSome
#guard (suffix 20).isNone

-- 两份数据均为 99，槽号都是 3，只有重建路径推进世代。
private def instanceAtExit (xs : List Instr) := do
  let (e,h) ← Owner.run (.create 20 3 99 :: xs)
  return (e 20,h.data 3,h.epoch 3)

#guard instanceAtExit [.write 20 99] == some (some 3,some 99,0)
#guard instanceAtExit [.free 20,.create 20 3 99] == some (some 3,some 99,1)

end SHITalgebra.Owner.WriteSetTests
