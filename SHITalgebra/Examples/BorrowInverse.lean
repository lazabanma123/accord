import SHITalgebra.Derived.Algebra.BorrowInverse

namespace SHITalgebra.Owner.Borrow.Reversal
open Algebra Tagged

namespace Tests
private def shared (p : Plan) := Plan.borrow .shared 1 2 p
private def enterBoth : List Instr := [.create 1 8 7,.create 3 9 42]
private def test (p : Plan) (setup : List Instr := enterBoth) := do
  let (e,t) ← evalWith Table.step empty {} setup
  let (f,_) ← checked Table.step {} (forget p) (e,t)
  return (f 1,f 2,f 3,f 4,(Tagged.check e t (encode {} p)).isSome)

private def nested : Plan := shared (.seq (.borrow .shared 2 5 (.atom (.read 5)))
  (.seq (.atom (.move 3 4)) (.atom (.free 4 9))))
private def denied := shared (.atom (.write 1 42))
private def wrong := shared (.atom (back (.write 1 42)))

#guard test nested == some (some 8,none,none,none,true)
#guard test (reversePlan nested) [.create 1 8 7] == some (some 8,none,some 9,none,true)
#guard (test (reversePlan nested) []).isNone
#guard (test (reversePlan nested) [.create 1 8 7,.create 2 10 0]).isNone
#guard (test denied).isNone
#guard (test (reversePlan denied)).isNone
-- 先把写变为读，越权块就会被误放行。
#guard (test wrong).isSome
#guard (test (shared (.atom (.move 1 4)))).isNone
#guard (test (.seq (shared (.atom (.read 2))) (.atom (.read 2)))).isNone
#guard (test (.seq (shared (.atom (.read 2))) (.atom (.write 1 0)))).isSome
-- 擦除槽号的代码能成功，指定了错误槽号的路径仍需拒绝。
#guard test (shared (.atom (.free 3 10))) == some (some 8,none,none,none,false)
#guard (test (.borrow .excl 1 2 (.borrow .shared 2 5 (.atom (.read 5))))).isSome
#guard (test (.borrow .excl 1 2 (.borrow .shared 2 5 (.atom (.write 2 0))))).isNone

-- 脱离权限环境，普通块可以在测试前创建根名字，两种顺序立即分开。
#guard (Tagged.check empty {} (guardWord 1 2 ++ [.create 1 8 7])).isNone
#guard (Tagged.check empty {} ([Letter.create 1 8 7] ++ guardWord 1 2)).isSome
end Tests
end SHITalgebra.Owner.Borrow.Reversal
