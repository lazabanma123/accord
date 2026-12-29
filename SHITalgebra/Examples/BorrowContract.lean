import SHITalgebra.Derived.Algebra.BorrowContract

namespace SHITalgebra.Owner.Borrow

namespace Tests
private def test (x : Code) :=
  (checked Table.step {} (.seq (.atom (.create 1 8 7)) x) (empty,{})).isSome
private def shared (x : Code) := Code.borrow .shared 1 2 x
private def w := Code.atom (.write 1 42)
private def r := Code.atom (.read 2)

#guard test w
#guard test (shared r)
#guard !test (shared w)
#guard !test (shared (.atom (.move 1 3)))
#guard test (.seq (shared r) w)
#guard !test (.seq (shared r) r)
#guard test (shared (.borrow .shared 2 3 (.atom (.read 3))))
#guard !test (shared (.borrow .shared 2 3 (.atom (.write 3 42))))
end Tests
end SHITalgebra.Owner.Borrow
