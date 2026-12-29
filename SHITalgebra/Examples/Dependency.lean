import SHITalgebra.Derived.Algebra.Dependency

namespace SHITalgebra.Owner.Algebra.Dependency
open Observation
open Witness

#guard Bundle.valid [(9, 8)] pair.table
#guard (E.Dep.scan [] pair [.free 1, .free 2]).isSome
#guard (E.Dep.scan [(9, 8)] pair [.free 2, .free 1]).isSome
#guard (E.Dep.scan [(9, 8)] pair [.free 1, .free 2]).isNone
#guard (E.Dep.scan [(9, 8)] pair [.move 1 3, .free 3]).isNone
#guard (E.Dep.scan [(9, 8)] pair [.move 1 3, .free 2, .free 3]).isSome

example : E.Dep.scan [(10, 8), (10, 9), (9, 8)] = E.Dep.scan [(10, 9), (9, 8)] :=
  redundant (d := [(10, 9), (9, 8)]) (c := 10) (p := 8)
    (.parent (.parent (p := 9) .self (by simp)) (by simp))

end SHITalgebra.Owner.Algebra.Dependency
