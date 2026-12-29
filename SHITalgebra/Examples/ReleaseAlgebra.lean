import SHITalgebra.Derived.Algebra.ReleaseAlgebra
import SHITalgebra.Examples.Join

namespace SHITalgebra.E.Dep.Flow.ReleaseOrder
open Renew (Cursor OK)

namespace Tests
open JoinTests

-- 同一条旧边不会因为槽号复用而复活，且先违规再释放子槽不能补救。
private def fx := single [.use (.slot 30) .free]
private def fb := single [.use (.slot 20) .free]
private def edge := Obligation.pending 30 20

#guard advance {} edge = some edge
#guard advance fx edge = some .done
#guard advance fb edge = none
#guard advance (seq fx fb) edge = some .done
#guard advance (seq fb fx) edge = none
#guard advance (loop fx) edge = some edge
#guard advance (seq (loop fx) fb) edge = none
#guard advance (seq (branch fx {}) fb) edge = none
#guard advance (seq (branch fx fx) fb) edge = some .done

-- x 在 30，原来依赖 A。问外层若补入 x → B（20），本段顺序是否允许。
private def resetX := Code.seq (.block [.free 3]) (child 1)
private def resetB := Code.block [.free 2,.event (.root 2 20 0 .allocator)]
private def probe (p : Code) := do
  let s ← build emptyState (.seq setup (child 1))
  let (_,d) ← Nested.describe s p
  return (allows d 30 20,d.must.contains 30)

#guard probe resetX == some (true,true)
#guard probe (.loop resetX) == some (true,false)
#guard probe (.seq resetX resetB) == some (true,true)
#guard probe (.seq resetB resetX) == some (false,true)
#guard probe (.seq (.loop resetX) resetB) == some (false,false)
#guard probe (.loop (.seq resetX resetB)) == some (true,false)
#guard probe (.seq (.loop resetX) (.loop resetB)) == some (false,false)

open Owner

-- 参考堆对照。这里不要求入口槽存活，故也覆盖从空槽开始的创建与释放。
private theorem epoch_step {e f : Env} {i : Instr} {ops : List Op} {h k : Heap} {s : Slot}
    (lo : resolve e i = some (f,ops)) (ran : execute Heap.step h ops = some k) :
    k.epoch s = h.epoch s ↔ Op.use (.slot s) .free ∉ ops := by
  cases i with
  | create =>
    simp [resolve] at lo
    rw [← lo.2.2] at ran ⊢
    simp [execute,Heap.step] at ran
    rw [← ran.2]
    simp
  | move =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp lo
    split at next <;> cases next
    cases ran
    simp
  | read | write | free =>
    obtain ⟨x,_,found⟩ := Option.bind_eq_some_iff.mp lo
    cases found
    simp [execute,Heap.step,Heap.lookup,Option.bind_eq_some_iff] at ran
    obtain ⟨_,_,rfl⟩ := ran
    by_cases eq : s = x <;> simp [Heap.applyAt,put,eq]

theorem epoch_iff_noFree {e f : Env} {xs : List Instr} {ops : List Op} {h k : Heap}
    (lo : lower e xs = some (f,ops)) (ran : execute Heap.step h ops = some k) (s : Slot) :
    k.epoch s = h.epoch s ↔ Op.use (.slot s) .free ∉ ops := by
  induction xs generalizing e ops h with
  | nil => cases lo; cases ran; simp
  | cons i xs ih =>
    obtain ⟨⟨_,_⟩,res,more⟩ := Option.bind_eq_some_iff.mp lo
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [execute_append] at ran
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.mem_append,not_or,← epoch_step res one,← ih tail rest]
    have a := (ReturnBalance.execution one).epoch s
    have b := (ReturnBalance.execution rest).epoch s
    omega

-- 即使入口为空且从未释放，也不能据此认定每步都存活。
example : ¬ Renew.LiveThrough empty {} 30 [.create 1 20 0] := by
  rintro ⟨_,eq,live,_⟩
  cases eq
  contradiction

-- 名字 3 移到 4 后仍然释放槽 30，随后可以在原槽重建。
private def names : Env := put (put empty 2 (some 20)) 3 (some 30)
private def freeChild : Op := .use (.slot 30) .free
private def freeParent : Op := .use (.slot 20) .free
private def moved : List Instr := [.move 3 4,.free 4,.create 3 30 7,.free 2]
example : (lower names moved).map Prod.snd =
    some [freeChild,.create 30 7,freeParent] := by rfl
#guard allows (scan names moved) 30 20
#guard !(allows (scan names [.free 2,.free 3]) 30 20)

-- 只看最后两者都已释放会漏掉先释放父槽的错误，前缀必须也满足摘要。
example : Valid (seq fx fb) [freeParent,freeChild] true := by
  simp [Valid,seq,fx,fb,single,allows,freeParent,freeChild]
  grind

example : ¬ Valid (seq fx fb) [freeParent] false := by
  intro valid
  exact valid.1 (c := 30) (p := 20) rfl (by simp [freeParent]) (by simp [freeParent])

end Tests
end SHITalgebra.E.Dep.Flow.ReleaseOrder
