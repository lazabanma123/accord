import Accord.Proof.ActiveVisit

/-! 到达一条指令就能确定它的调用条件，或把真实空读写归回当前过程的候选名。证明不依赖这次调用是否成功，
    也不需要从中断消息还原路径。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {op : Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {c : Code}

/-- 载荷位置若在读写时仍是占位，复核结果必定列出了该名字。 -/
def Listed (names : List Nat) (g : Frame) (op : Op) :=
  ∀ ⦃i⦄, access op = some i → i ∈ g.vacant → i ∈ names

private theorem tail_names (table : Table) (s : State) (xs ys : List Op) :
    (block table (block table s xs).post ys).unresolved ⊆
      (block table s (xs ++ ys)).unresolved := by
  induction xs generalizing s with
  | nil => exact List.Subset.refl _
  | cons op xs ih =>
    intro i m
    exact List.mem_append_right _ (ih (advance table s op) m)

theorem allowed_before {names : List Nat} (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (site : Before ps d c f op g)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) :
    (scan table s c).unresolved ⊆ names → Allowed table g op ∧ Listed names g op := by
  induction site generalizing s with
  | clock clk _ ih => exact ih (start.clock clk) (fits.clock clk) pass
  | block eq run clk =>
    intro cover
    rw [eq,scan] at pass cover
    obtain ⟨_,h,tail,_⟩ := through next offer start run fits ⟨pass.sent,pass.packed⟩
    refine ⟨allowed (h.clock clk).1 (h.clock clk).2 (fun _ m => tail (List.mem_append_left _ m)),?_⟩
    intro i atOp gap
    apply cover
    apply tail_names
    apply List.mem_append_left
    simp [uncertain,atOp,(h.clock clk).1.possible gap]
  | first _ ih =>
    intro cover
    rw [scan] at pass cover
    have here : Bound table _ _ := fits
    exact ih start (here.starts _) (separated pass).1 (fun _ m => cover (List.mem_append_left _ m))
  | next actual _ ih =>
    intro cover
    rw [scan] at pass cover
    obtain ⟨x,y⟩ := separated pass
    have here : Bound table _ _ := fits
    have h : Bound table _ _ := (trace next offer start actual (here.starts _) x).1
    exact ih (Walk.trace next start actual).last (h.starts _) y (fun _ m => cover (List.mem_append_right _ m))
  | branch cond _ ih =>
    intro cover
    rw [scan] at pass cover
    have here : Bound table _ _ := fits
    have h := here.choose cond
    split at ih
    · rename_i eq
      rw [eq] at h
      exact ih (start.test cond) (h.starts _) (separated pass).1 (fun _ m => cover (List.mem_append_left _ m))
    · rename_i eq
      rw [Bool.eq_false_iff.mpr eq] at h
      exact ih (start.test cond) (h.starts _) (separated pass).2 (fun _ m => cover (List.mem_append_right _ m))
  | test clk _ ih =>
    intro cover
    rw [scan] at cover
    exact ih (start.clock clk) (Bound.clock fits clk) (block_check (loop_checks pass).1)
      (fun _ m => cover (List.mem_append_left _ m))
  | body cond _ ih =>
    intro cover
    rw [scan] at cover
    obtain ⟨valid,before,_⟩ := condition next offer start cond fits pass
    exact ih valid (before.starts _) (loop_checks pass).2 (fun _ m => cover (List.mem_append_right _ m))
  | again cond body back _ ih =>
    obtain ⟨valid,before,_⟩ := condition next offer start cond fits pass
    have walk := Walk.trace next valid body
    obtain ⟨atEnd,moves⟩ := trace next offer valid body (before.starts _) (loop_checks pass).2
    obtain ⟨_,_,run⟩ := body
    exact ih walk.last ⟨iteration walk moves run.path before.1,recovered atEnd back⟩ pass

end Accord.Active
