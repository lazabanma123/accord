import Accord.Proof.ActiveVisit

/-! 到达一条调用指令就能确定它的输入条件。证明不依赖这次调用是否成功，
    也不需要从中断消息还原路径。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {op : Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {c : Code}

theorem allowed_before (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (site : Before ps d c f op g)
    (fits : Starts s f c) (pass : Good table name (scan table s c)) :
    Allowed table g op := by
  induction site generalizing s with
  | clock clk _ ih => exact ih (start.clock clk) (fits.clock clk) pass
  | block eq run clk =>
    rw [eq,scan] at pass
    obtain ⟨_,h,tail⟩ := through next offer start run fits pass.sent
    exact allowed (h.clock clk) (fun _ m => tail (List.mem_append_left _ m))
  | first _ ih =>
    rw [scan] at pass
    have here : Fits _ _ := fits
    exact ih start (here.starts _) (separated pass).1
  | next actual _ ih =>
    rw [scan] at pass
    obtain ⟨x,y⟩ := separated pass
    have here : Fits _ _ := fits
    have h : Fits _ _ := trace next offer start actual (here.starts _) x
    exact ih (Walk.trace next start actual).last (h.starts _) y
  | branch cond _ ih =>
    rw [scan] at pass
    have here : Fits _ _ := fits
    have h := here.choose cond
    split at ih
    · rename_i eq
      rw [eq] at h
      exact ih (start.test cond) (h.starts _) (separated pass).1
    · rename_i eq
      rw [Bool.eq_false_iff.mpr eq] at h
      exact ih (start.test cond) (h.starts _) (separated pass).2
  | test clk _ ih =>
    exact ih (start.clock clk) (Fits.clock fits clk) (block_check (loop_checks pass).1)
  | body cond _ ih =>
    obtain ⟨valid,before⟩ := condition next start cond fits
    exact ih valid (before.starts _) (loop_checks pass).2
  | again cond body _ _ ih =>
    obtain ⟨valid,before⟩ := condition next start cond fits
    have walk := Walk.trace next valid body
    obtain ⟨_,_,run⟩ := body
    exact ih walk.last (iteration walk run.path before) pass

end Accord.Active
