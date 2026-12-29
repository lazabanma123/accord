import Tests.Observation
import SHITalgebra.Derived.Borrow.Reborrow

namespace SHITalgebra.ReborrowTests
open Scalar Reborrow
open NamedLoanTests (env values heap table)

-- 名字 10 持有槽 2，借给 7。名字 2 持有槽 1，可作为独立加数。
def lower (b : Block) := Reborrow.compile {} env table 10 7 b
def result (b : Block) :=
  (lower b).map fun (s,acts) =>
    (LocalLoan.withCell values s acts).map fun (w : Values) => (w.acc,w.data 2,w.data 1)
def direct (b : Block) :=
  (Reborrow.prepare {} env table 10 7 b).map fun (_,parts) =>
    (source (commands parts) heap).map fun (h : Heap) =>
      (h.acc,(h.data 2).getD 0,(h.data 1).getD 0)

def start : Block := .chunk [.set 42]
def twice (z : Owner.Name) : Block := .loan z (.chunk [.add z])
def demo : Block := .seq start (.seq (twice 1) (.chunk [.read]))
-- acc 是恢复 7 后的读数，第二项是退出后所有者可读的值，第三项为另一槽。
example : lower demo = some (2,[.set 42,.double,.read]) := by rfl
example : result demo = some (.ok (84,84,8)) := by rfl
example : direct demo = result demo := by rfl
example : lower (twice 1) = lower (.chunk [.add 7]) := by rfl
example : lower (.loan 1 (.chunk [])) = some (2,[]) := by rfl
example : result (.seq start (.loan 1 (.chunk [.read]))) = some (.ok (42,42,8)) := by rfl

-- 同级可复用已退出的借用名。内层读数与后续更新的最终值可不同。
def siblings : Block := .seq demo (.seq (twice 1) (.chunk [.add 2]))
example : result siblings = some (.ok (84,176,8)) := by rfl
example : direct siblings = result siblings := by rfl
def deep : Block := .seq start (.seq
  (.loan 1 (.seq (.chunk [.add 2]) (.seq
    (.loan 3 (.seq (twice 4) (.chunk [.add 3]))) (.chunk [.add 1]))))
  (.chunk [.add 7,.read]))
example : result deep = some (.ok (800,800,8)) := by rfl
example : direct deep = result deep := by rfl

-- 父名、祖先名暂停。子名不能带到后缀，也不能覆盖所有者或活跃的借用名。
example : lower (.loan 1 (.chunk [.add 7])) = none := by rfl
example : lower (.loan 1 (.loan 3 (.chunk [.add 7]))) = none := by rfl
example : lower (.loan 1 (.chunk [.add 10])) = none := by rfl
example : lower (.seq (twice 1) (.chunk [.add 1])) = none := by rfl
example : lower (.loan 2 (.chunk [])) = none := by rfl
example : lower (.loan 7 (.chunk [])) = none := by rfl
example : lower (.loan 1 (.loan 7 (.chunk []))) = none := by rfl
example : lower (.seq (twice 1) (.chunk [.add 7])) = some (2,[.double,.double]) := by rfl

-- 若内层错误地从外层初值 34 重建单元，就会漏掉溢出，甚至执行后面的写入。
def boundary (n : Fin limit) : Block :=
  .seq (.chunk [.set n]) (.seq (.loan 1 (.seq (twice 3) (.chunk [.read]))) (.chunk [.set 0]))
example : result (boundary 2147483647) = some (.ok (4294967294,0,8)) := by rfl
example : result (boundary 2147483648) = some (.error .overflow) := by rfl
example : direct (boundary 2147483648) = result (boundary 2147483648) := by rfl

end SHITalgebra.ReborrowTests
