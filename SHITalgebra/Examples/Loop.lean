import SHITalgebra.Derived.Algebra.Loop
import SHITalgebra.Examples.Join

namespace SHITalgebra.E.Dep.Flow
open Renew (Cursor OK)

-- 内层循环仍使用原来的严格规则。复用上节的反例，外层第一次检查就可能失败。
theorem nested_miss :
    ∃ (s t : Cursor) (p : Code), OK s ∧ Invariant s (.loop p) t ∧
      tryLoop s (.loop p) = none := by
  obtain ⟨l,r,p,left,right,eq,pass,fail,_⟩ := JoinTests.loop_counterexample
  obtain ⟨out,body⟩ := Option.isSome_iff_exists.mp pass
  have good := join_ok left right eq
  have same := ((loop_iff good).mp body).1
  subst out
  refine ⟨l,join l r,p,left,⟨good,rfl,?_,_,body,rfl,le_rfl⟩,?_⟩
  · rw [obligations_join eq]; exact le_sup_left
  · simp [tryLoop,fail]

namespace LoopTests
open JoinTests

private def start (init : Code) := build emptyState (.seq setup init)
private def checkBody (b : Code) := (start (child 1)).bind fun s => build s b
private def trial (b : Code) := (start (child 1)).bind fun s => tryLoop s b

-- 原入口只有 A。无论每轮选择 A/B，还是总换成 B，零轮的 A 都必须保留。
private def replaceByB : Code := .seq (.block [.free 3]) (child 2)
private def cleanup (xs : List Renew.Cmd) :=
  ((trial replaceByB).bind fun t => Renew.run t xs).isSome

#guard (checkBody (.loop body)).isNone
#guard (trial body).isSome
#guard (checkBody (.loop replaceByB)).isNone
#guard (trial replaceByB).isSome
#guard !cleanup [.free 1]
#guard !cleanup [.free 2]
#guard cleanup [.free 3,.free 2,.free 1]
#guard (trial (.block [.event (.move 3 4)])).isNone

-- 仅第一轮能提前释放 B。重建 x 后，下一轮 B 已经有子槽。
private def unsafeSecond : Code := .seq
  (.block [.free 2,.event (.root 2 20 0 .allocator)]) replaceByB

#guard (checkBody unsafeSecond).isSome
#guard (checkBody (.seq unsafeSecond unsafeSecond)).isNone
#guard (trial unsafeSecond).isNone

-- x 始终依赖 A。仅改变 B 的资格，验证资格取交集。
private def dropRole : Code := .block [.free 2,.event (.root 2 20 0 .value)]
private def useB : Code := .block [.event (.alloc 4 40 0 .value 2),.free 4]
private def loseProvider : Code := .seq useB dropRole
#guard (trial dropRole).isSome
#guard ((trial dropRole).bind fun t => build t useB).isNone
#guard (checkBody loseProvider).isSome
#guard (trial loseProvider).isNone
#guard (trial (.block [.event (.read 3)])).isSome

end LoopTests

end SHITalgebra.E.Dep.Flow
