import SHITalgebra.Derived.Algebra.CheckEquivalence
import SHITalgebra.Examples.Join

namespace SHITalgebra.E.Dep.Flow
open Renew (Cursor OK)

namespace FactorTests
open JoinTests

-- 同名同槽同初值，父分配器可以不同。复用去掉依赖后的帧执行结果。
theorem children (x y : Owner.Name) : Aligned (child x) (child y) :=
  Aligned.of_program rfl

def release : Code := .block [.free 3]

theorem cleanup : SameCheck (.seq choose release)
    (.branch (.seq (child 1) release) (.seq (child 2) release)) :=
  factor_tail (children 1 2) (by trivial)

theorem repeated : SameCheck (.seq setup (.loop (.seq choose release)))
    (.seq setup (.loop (.branch (.seq (child 1) release) (.seq (child 2) release)))) :=
  (SameCheck.refl setup).seq cleanup.loop

def compare (a b p : Code) :=
  let accepts (q : Code) := (build emptyState (.seq setup q)).isSome
  (accepts (.seq (.branch a b) p),accepts (.branch (.seq a p) (.seq b p)))

def otherSlot : Code := .block [.event (.alloc 3 31 7 .value 2)]

#guard compare (child 1) (child 2) release == (true,true)
#guard compare (child 1) (child 2) (.block [.free 1]) == (false,false)
#guard compare (child 1) (child 2) (.seq release (.block [.free 1,.free 2])) == (true,true)
#guard compare (child 1) (child 2) (.loop body) == (true,false)
#guard compare (child 1) otherSlot release == (false,true)
#guard (build emptyState (.seq setup (.loop (.seq choose release)))).isSome
#guard (build emptyState (.seq setup (.loop
  (.branch (.seq (child 1) release) (.seq (child 2) release))))).isSome

end FactorTests
end SHITalgebra.E.Dep.Flow
