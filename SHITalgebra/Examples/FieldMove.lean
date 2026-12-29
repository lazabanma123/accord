import SHITalgebra.Derived.Owner.FieldMove

namespace SHITalgebra.Owner.FieldMove.Tests

-- 1 拥有 a，2 是 a.next，3 是 b.next，4 是 c.next。
-- 5 是空的根位置，6 是 a 的另一个空字段。
private def parent : Parent
  | 2 | 6 => some 10
  | 3 => some 20
  | 4 => some 30
  | _ => none

private def tree : E.State :=
  (Frame.start.advance [.create 1 10 0, .create 2 20 0, .create 3 30 0]).get (by rfl)

private theorem initial : Forest parent tree.env := by
  intro n a hit
  have ha : Reach parent tree.env (some 10) := .step (n := 1) .root rfl
  have hb : Reach parent tree.env (some 20) := .step (n := 2) ha rfl
  by_cases n3 : n = 3
  · subst n; exact hb
  by_cases n2 : n = 2
  · subst n; exact ha
  by_cases n1 : n = 1
  · subst n; exact .root
  change put (put (put empty 1 (some 10)) 2 (some 20)) 3 (some 30) n = some a at hit
  simp [put,empty,n3,n2,n1] at hit

-- 扁平表允许把根交给空位 4，但此时 a → b → c → a 没有根。
private def cycle : E.State := (tree.advance [.move 1 4]).get (by rfl)
example : E.build tree (.block [.move 1 4]) = some (cycle,.block [.move 1 4]) := by rfl
example : ¬ Forest parent cycle.env := by
  intro h
  exact (preserves_iff (x := 1) (y := 4) (ns := [3,2,1]) (g := cycle)
    initial rfl rfl).mp h (by simp)

example : move parent tree 1 4 [3,2,1] = none := by rfl
example : move parent tree 1 4 [3] = none := by rfl
example : move parent tree 1 6 [1] = none := by rfl
example : move parent tree 2 4 [3,2,1] = none := by rfl

-- 同一根下可移到兄弟字段，目标已被占用时仍由 E 拒绝。
example : (move parent tree 2 6 [1]).isSome = true := by rfl
example : move parent tree 3 2 [1] = none := by rfl

-- 摘出 b 后，c 的路径变为 [3,5]，可将 a 接到 c 下。
private def detached : E.State := (move parent tree 2 5 []).get (by rfl)
example : follows parent detached.env [3,2,1] (parent 4) = false := by rfl
example : (move parent detached 1 4 [3,5]).isSome = true := by rfl

private def rotated : E.State := (move parent detached 1 4 [3,5]).get (by rfl)

example : Forest parent rotated.env := by
  have ok : Forest parent detached.env :=
    ((checked_iff (x := 2) (y := 5) (ns := []) (g := detached) initial).mp rfl).2.2
  exact ((checked_iff (x := 1) (y := 4) (ns := [3,5]) (g := rotated) ok).mp rfl).2.2

end SHITalgebra.Owner.FieldMove.Tests
