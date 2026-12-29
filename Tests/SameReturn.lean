import Tests.Control
import SHITalgebra.Derived.Call.SameReturn

namespace SHITalgebra.Owner.SameReturnTests

open RecursiveCallTests (site setup frame)
open SameReturn (directCode)

def build (body : Nested.Program) := do
  let input ← Frame.start.advance [.create 20 3 0]
  SameReturn.compile SummaryTests.layout 20 input body

-- 只在循环正常退出的路径上偷换实例，提前返回路径仍然合法。
def replace : Nested.Program :=
  {CallTests.sample with after := [.free 20,.create 20 3 99]}

def plain (body : Nested.Program) := do
  let input ← Frame.start.advance [.create 20 3 0]
  let (_,plan) ← Summary.compile SummaryTests.layout (.owned 20) input body
  let (e,h) ← Owner.run (setup ++ directCode plan .done body.ret 20)
  return (e 20,e 9,h.data 3,h.epoch 3)

example : (build CallTests.sample).isSome = true := by rfl
example : (build replace).isSome = false := by rfl
example : (build {CallTests.sample with after := [.move 20 6,.move 6 20]}).isSome = false := by rfl

def admission (a b : Name) := do
  let (q,_) ← build CallTests.sample
  let c ← frame
  let loans ← Borrow.enter {} c.env .shared a b
  return (SameReturn.link (.fixed 20 q) c loans site, SameReturn.link .isolated c loans site)

-- 两类调用都用入口表检查同一段后续。先直接调用，再把同一槽移给递归组。
def chain (cs : Nested.Schedule) := do
  let (q,plan) ← build CallTests.sample
  let c ← frame
  let (_,h) ← Owner.run setup
  let s ← SameReturn.link (.fixed 20 q) c {} site
  let (e,k) ← evalWith Heap.step c.env h (directCode plan cs 9 20)
  let tail := [Instr.read 10,.read 11,.read 20]
  let _ ← c.advance tail
  let (_,afterDirect) ← evalWith Heap.step e k tail
  let r ← SameReturn.link .isolated c {} site
  guard (RecursiveArg.checkGroup RecursiveArgTests.pair)
  let .returned out ← RecursiveCall.invoke RecursiveArgTests.pair 0 c afterDirect {} site
    (List.replicate 4 true ++ List.replicate 8 false) | none
  let (_,afterBoth) ← evalWith Heap.step out.env out.heap tail
  return (s,r,afterDirect.acc,afterBoth.acc,afterBoth.epoch 3,afterBoth.data 1,
    afterBoth.data 2,afterBoth.data 6,afterBoth.epoch 6)

#guard plain CallTests.sample == some (some 3,none,some 99,1)
#guard plain replace == some (some 3,none,some 99,2)
#guard admission 20 88 == some (none,none)
#guard admission 10 88 == some (some 3,some 3)
#guard admission 10 9 == some (none,some 3)
#guard chain .done == some (3,3,99,42,1,some 17,some 18,none,0)
#guard chain (.round true [] .done) == some (3,3,42,42,1,some 17,some 18,none,1)

end SHITalgebra.Owner.SameReturnTests
