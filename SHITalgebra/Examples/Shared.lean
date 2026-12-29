import SHITalgebra.Derived.Algebra.Shared

namespace SHITalgebra.Owner.SharedAlias
open Borrow
open Algebra
open Witness


#guard Owner.check (start ++ underLoan (.atom (.read 1)))
#guard !Owner.check (start ++ underLoan (.atom (.write 1 0)))
#guard !Owner.check (start ++ underLoan (.atom (.move 1 3)))
#guard !Owner.check (start ++ underLoan (.atom (.free 1)))
#guard Owner.check (start ++ underLoan (.borrow .shared 2 3 (.atom (.read 3))) ++ [.write 1 42])
#guard !Owner.check (start ++ underLoan (.borrow .shared 1 2 (.atom (.read 1))))
#guard !Owner.check (start ++ underLoan (.atom (.read 2)) ++ [.read 2])
#guard !Owner.check ([.create 2 8 7] ++ underLoan (.atom (.create 3 9 0)))
#guard !Owner.check (start ++ [.create 2 9 0] ++ underLoan (.atom (.read 1)))

#guard Owner.check (start ++ [.create 3 9 0] ++ underLoan (.atom (.move 3 4)) ++ [.read 4])
#guard !Owner.check (start ++ [.create 3 9 0] ++ underLoan (.atom (.move 3 4)) ++ [.read 3])

end SHITalgebra.Owner.SharedAlias
