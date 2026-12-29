import SHITalgebra.Core.Call.Call
import SHITalgebra.Derived.Control.NestedErase

/-! 直接调用复用嵌套循环的槽位计划。入口允许调用者保留其他资源。
必须先通过调用边界的检查，不能只比较函数返回后的堆。 -/
namespace SHITalgebra.Owner.CallErase
open NestedErase (Plan erase trace exec)

variable {f out : Frame []} {d : Call.Boundary} {p : Nested.Program} {body : Plan}

def build (f : Frame []) (d : Call.Boundary) (p : Nested.Program) : Option Plan := do
  let (_, q) ← Call.check f d p
  erase f.env q

theorem accepted (f : Frame []) (d : Call.Boundary) (p : Nested.Program) :
    (build f d p).isSome = (Call.check f d p).isSome := by
  cases pass : Call.check f d p with
  | none => simp [build, pass]
  | some pair =>
    obtain ⟨out, q⟩ := pair
    obtain ⟨_, gen, _⟩ := NestedErase.from_checked (Call.checked pass).2.1
    simp [build, pass, gen]

theorem equivalent {heap : Heap} (wf : NoFuture heap) (entry : project heap = f.table)
    (built : build f d p = some body) (s : Nested.Schedule) :
    (∀ op ∈ (trace body [s]).ops, MixedBorrow.CRWF op) ∧
    ∃ out q last, Call.check f d p = some (out, q) ∧
      evalWith Heap.step f.env heap (Nested.run q [s]).code = some (out.env, last) ∧
      exec body [s] heap = some (last, .caller) ∧ project last = out.table ∧
      OwnOK out.env (project last) ∧ NoFuture last ∧ Call.Intact f d heap out.env last := by
  obtain ⟨⟨out,q⟩, pass, gen⟩ := Option.bind_eq_some_iff.mp built
  have checked := (Call.checked pass).2.1
  obtain ⟨_, same, rel⟩ := NestedErase.from_checked checked
  cases Option.some.inj (same.symm.trans gen)
  obtain ⟨dest, lo⟩ := rel s
  obtain ⟨_, ret⟩ := Nested.exits_to_caller checked s
  obtain ⟨last, ran, safe⟩ := Call.returned wf entry pass s
  refine ⟨MixedBorrow.lower_crwf lo, out, q, last, pass, ran, ?_, safe⟩
  unfold evalWith at ran
  rw [lo] at ran
  rw [NestedErase.exec_eq]
  cases e : execute Heap.step heap (trace body [s]).ops <;> simp [e] at ran
  simp [NestedErase.replay, e, ran, dest, ret, LoopErase.jump]

end SHITalgebra.Owner.CallErase
