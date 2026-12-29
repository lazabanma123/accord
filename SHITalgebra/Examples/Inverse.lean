import SHITalgebra.Derived.Algebra.Inverse

namespace SHITalgebra.Owner.Algebra
open Observation
namespace Tagged

namespace Tests
private def setup (s : Slot) : Env := put empty 1 (some s)
private def body : List Instr := [.move 1 2,.read 2,.write 2 42,.free 2]

#guard record (setup 8) body = some [.move 1 2,.read 2,.write 2 42,.free 2 8]
#guard record (setup 9) body = some [.move 1 2,.read 2,.write 2 42,.free 2 9]
#guard record empty body = none
#guard record empty [.free 1] = none
#guard record (setup 8) [.free 1,.create 1 9 3,.free 1] =
  some [.free 1 8,.create 1 9 3,.free 1 9]

-- 只通过名字解析不够。两个名字不能占用同一个活槽。
private def clash : List Instr := [.create 1 8 1,.create 2 8 2]
#guard (record empty clash).isSome
#guard !Owner.check clash

private def table8 : Table := {live := put (fun _ => false) 8 true}
#guard (check (setup 8) table8 [.free 1 8]).isSome
#guard (check (setup 8) table8 [.free 1 9]).isNone
#guard (check empty {} [.create 1 8 1,.create 2 8 2]).isNone

-- 相同空出口，反向恢复的槽不同。初值 7 没有恢复，世代仍已推进。
private def roundTrip (s : Slot) := do
  let word ← record (setup s) body
  let (e,h) ← Owner.run ([Instr.create 1 s 7] ++ body ++ (reverse word).map erase)
  return (e 1,e 2,h.data s,h.epoch s)

#guard roundTrip 8 == some (some 8,none,some 0,1)
#guard roundTrip 9 == some (some 9,none,some 0,1)
end Tests

end Tagged
end SHITalgebra.Owner.Algebra
