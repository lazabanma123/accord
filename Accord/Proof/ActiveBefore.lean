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
  ∀ ⦃i⦄, i ∈ reads op → i ∈ g.vacant → i ∈ names

private theorem tail_names (table : Table) (s : State) (xs ys : List Op) :
    (block table (block table s xs).post ys).unresolved ⊆
      (block table s (xs ++ ys)).unresolved := by
  induction xs generalizing s with
  | nil => exact List.Subset.refl _
  | cons op xs ih =>
    intro i m
    exact List.mem_append_right _ (ih (advance table s op) m)

theorem allowed_before {names : List Nat} (next : Route.Children ps d sub)
    (start : Tracked a f) (site : Before ps d c f op g)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) (guard : Guard table ps d c f) :
    (scan table s c).unresolved ⊆ names → Allowed table g op ∧ Listed names g op := by
  induction site generalizing s with
  | clock clk _ ih => exact ih (start.clock clk) (fits.clock clk) pass (fun _ _ h => guard (.clock clk h))
  | block eq run clk =>
    intro cover
    rw [eq,scan] at pass cover
    obtain ⟨_,h,tail,_⟩ := through next start run fits ⟨pass.sent,pass.packed⟩
      (fun _ _ _ _ _ e seen t => guard (.block (eq.trans e) seen t))
    refine ⟨allowed (h.clock clk).1 (h.clock clk).2 (Bool.and_eq_true_iff.mp tail.2).1
      (fun _ m => tail.1 (List.mem_append_left _ m)),?_⟩
    intro i atOp gap
    apply cover
    apply tail_names
    apply List.mem_append_left
    simp [uncertain,atOp,(h.clock clk).1.possible gap]
  | first _ ih =>
    intro cover
    rw [scan] at pass cover
    have here : Bound table _ _ := fits
    exact ih start (here.starts _) (separated pass).1 (fun _ _ h => guard (.first h)) (fun _ m => cover (List.mem_append_left _ m))
  | next actual _ ih =>
    intro cover
    rw [scan] at pass cover
    obtain ⟨x,y⟩ := separated pass
    have here : Bound table _ _ := fits
    have h : Bound table _ _ := (trace next start actual (here.starts _) x (fun _ _ h => guard (.first h))).1
    exact ih (Walk.trace next start actual).last (h.starts _) y (fun _ _ h => guard (.next actual h)) (fun _ m => cover (List.mem_append_right _ m))
  | branch cond _ ih =>
    intro cover
    rw [scan] at pass cover
    have here : Bound table _ _ := fits
    have h := here.choose cond
    split at ih
    · rename_i eq
      rw [eq] at h cond
      exact ih (start.test cond) (h.starts _) (separated pass).1 (fun _ _ b => guard (.branch cond b)) (fun _ m => cover (List.mem_append_left _ m))
    · rename_i eq
      rw [Bool.eq_false_iff.mpr eq] at h cond
      exact ih (start.test cond) (h.starts _) (separated pass).2 (fun _ _ b => guard (.branch cond b)) (fun _ m => cover (List.mem_append_right _ m))
  | test clk _ ih =>
    intro cover
    rw [scan] at cover
    exact ih (start.clock clk) (Bound.clock fits clk) (block_check (loop_checks pass).1) (fun _ _ h => guard (.test clk h))
      (fun _ m => cover (List.mem_append_left _ m))
  | body cond _ ih =>
    intro cover
    rw [scan] at cover
    obtain ⟨valid,before,_⟩ := condition next start cond fits pass guard
    exact ih valid (before.starts _) (loop_checks pass).2 (fun _ _ h => guard (.body cond h)) (fun _ m => cover (List.mem_append_right _ m))
  | again cond body back _ ih =>
    obtain ⟨valid,before,_⟩ := condition next start cond fits pass guard
    have walk := Walk.trace next valid body
    obtain ⟨atEnd,moves⟩ := trace next valid body (before.starts _) (loop_checks pass).2 (fun _ _ h => guard (.body cond h))
    obtain ⟨atBody,clk,run⟩ := body
    exact ih walk.last ⟨iteration walk moves run.path
      (by rcases back with rfl | rfl <;> simp) before.1 atEnd,recovered atEnd back⟩ pass
      (fun _ _ h => guard (.again cond ⟨atBody,clk,run⟩ back h))

end Accord.Active
