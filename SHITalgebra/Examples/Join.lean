import SHITalgebra.Derived.Algebra.Join

namespace SHITalgebra.E.Dep.Flow
open Owner
open Creation (History)
open Renew (Cursor Cmd)

namespace JoinTests

-- 两臂的名字和槽位相同，只有 30 的父槽不同。
def setup : Code := .block
  [.event (.root 1 10 0 .allocator),.event (.root 2 20 0 .allocator)]
def child (parent : Name) : Code := .block [.event (.alloc 3 30 7 .value parent)]
def choose : Code := .branch (child 1) (child 2)
private def accepts (init tail : Code) :=
  (build emptyState (.seq setup (.seq init tail))).isSome
private def dropFirst : Code := .block [.free 1]
private def reset : Code := .block [.free 3,.event (.alloc 4 30 42 .value 2),.free 1]

#guard !(accepts (child 1) dropFirst)
#guard accepts (child 2) dropFirst
#guard !(accepts choose dropFirst)
#guard accepts choose reset
#guard !(accepts choose (.seq reset (.block [.free 2])))
#guard accepts choose (.seq reset (.block [.free 4,.free 2]))

-- 同一槽只有左臂能分配，合并后不得用它创建子槽。
private def root (kind : Creation.Kind) : Code := .block [.event (.root 3 30 0 kind)]
private def useRoot : Code := .block [.event (.alloc 4 40 0 .value 3)]
#guard accepts (root .allocator) useRoot
#guard !(accepts (root .value) useRoot)
#guard !(accepts (.branch (root .allocator) (root .value)) useRoot)

-- 一轮后父槽候选总是 {10,20}。只有合并入口满足现有回边的集合相等判据。
def body : Code := .seq (.block [.free 3]) choose
#guard accepts (child 1) body
#guard accepts (child 2) body
#guard !(accepts (child 1) (.loop body))
#guard !(accepts (child 2) (.loop body))
#guard accepts choose (.loop body)

-- 两侧都能独立通过并非有循环时的必要条件。两个入口都由实际程序生成。
theorem loop_counterexample :
    ∃ (l r : Cursor) (p : Code), Renew.OK l ∧ Renew.OK r ∧ l.frame = r.frame ∧
      (build (join l r) (.loop p)).isSome = true ∧
      build l (.loop p) = none ∧ build r (.loop p) = none := by
  have pass : accepts choose (.loop body) = true := by decide
  have reject (n : Name) (bad : accepts (child n) (.loop body) = false)
      {f out : Cursor} (init : build emptyState setup = some f)
      (arm : build f (child n) = some out) : build out (.loop body) = none := by
    cases result : build out (.loop body) with
    | none => rfl
    | some u =>
      have ran := seq_iff.mpr ⟨_,init,seq_iff.mpr ⟨_,arm,result⟩⟩
      have good : accepts (child n) (.loop body) = true := Option.isSome_iff_exists.mpr ⟨u,ran⟩
      simp [bad] at good
  obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp pass
  obtain ⟨f,init,rest⟩ := seq_iff.mp ran
  obtain ⟨_,arms,loop⟩ := seq_iff.mp rest
  have ok := (verified empty_ok init).1
  obtain ⟨l,r,one,two,eq,rfl⟩ := (branch_iff ok).mp arms
  exact ⟨l,r,body,(verified ok one).1,(verified ok two).1,eq,
    Option.isSome_iff_exists.mpr ⟨_,loop⟩,reject 1 (by decide) init one,
    reject 2 (by decide) init two⟩

end JoinTests

end SHITalgebra.E.Dep.Flow
