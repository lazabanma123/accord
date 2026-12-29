import SHITalgebra.Derived.Algebra.Borrow

namespace SHITalgebra.Owner.Borrow
open Algebra

-- 同一个裸 Move 往返允许两种路径。带借用边界时，第二条被拒绝。
example {e : Env} {a p : Name} {s : Slot} (src : e a = some s) (dst : e p = none) :
    lower e (ExclMove.wrap a p [.read p]) =
      lower e (ExclMove.wrap a p [.move p a, .read a, .move a p]) ∧
    denote (represent {} (.borrow .excl a p
      (.seq (.atom (.move p a)) (.seq (.atom (.read a)) (.atom (.move a p)))))) = 0 := by
  obtain ⟨ok, bad⟩ := ExclMove.early_return src dst
  exact ⟨ok.trans bad.symm, early_zero ..⟩

private def nested (i : Instr) : Code :=
  .borrow .excl 1 2 (.borrow .shared 2 3 (.atom i))

private def accepts (b : Code) : Bool :=
  Owner.check ([.create 1 8 7, .create 4 9 0] ++ represent {} b)

#guard accepts (nested (.read 2))
#guard accepts (nested (.read 3))
#guard !accepts (nested (.read 1))
#guard !accepts (nested (.write 2 0))
#guard !accepts (nested (.move 2 1))
#guard !accepts (nested (.free 1))
#guard !accepts (.borrow .shared 1 2 (.borrow .excl 2 3 (.atom (.read 3))))
#guard !accepts (.borrow .excl 1 2 (.borrow .shared 2 1 (.atom (.read 2))))
#guard accepts (.seq (.borrow .excl 1 2 (.seq (.borrow .shared 2 3 (.atom (.read 3)))
  (.atom (.write 2 42)))) (.atom (.read 1)))
#guard !accepts (.seq (nested (.read 3)) (.atom (.read 2)))
#guard accepts (.seq (nested (.move 4 5)) (.atom (.read 5)))
#guard !accepts (.seq (nested (.move 4 5)) (.atom (.read 4)))

end SHITalgebra.Owner.Borrow
