import Accord.Proof.ActiveReport

/-! 证明顺序块及循环条件。普通执行和失败前缀共用同一条前缀结论。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {test ops tail : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {side : Bool} {limit : List Nat}

theorem block_check (pass : (block table s ops).calls ⊆ table.entries) :
    Good table name (scan table limit s (.block ops)) := by
  rw [scan]
  refine ⟨?_,pass,?_⟩
  · clear pass
    induction ops generalizing s with
    | nil => rfl
    | cons op _ ih => exact ih (s := advance table s op)
  clear pass
  induction ops generalizing s with
  | nil => exact List.nil_subset _
  | cons op _ ih => exact ih (s := advance table s op)

theorem through (next : Route.Children ps d sub) (ih : Offers table ps d sub)
    (start : Tracked a f) (ok : Drive.runOps tick (step ps d) ops f = .ok g) (fits : Fits s f)
    (pass : (block table s (ops ++ tail)).calls ⊆ table.entries) :
    Tracked a g ∧ Fits (block table s ops).post g ∧
      (block table (block table s ops).post tail).calls ⊆ table.entries := by
  unfold Drive.runOps at ok
  induction ops generalizing s f with
  | nil => simp at ok; cases ok; exact ⟨start,fits,pass⟩
  | cons op rest more =>
    rw [List.foldlM_cons] at ok
    obtain ⟨m,one,run⟩ := bind_ok ok
    obtain ⟨_,clk,stepOk⟩ := bind_ok one
    have bound := start.clock clk
    obtain ⟨r,kept⟩ := inspect_step op bound next
    have post := transition ih (fits.clock clk) (fun _ x => pass (List.mem_append_left _ x))
      bound r stepOk
    exact more (kept m stepOk) run post (fun _ x => pass (List.mem_append_right _ x))

theorem through_block (next : Route.Children ps d sub) (ih : Offers table ps d sub)
    (start : Tracked a f) (ok : Drive.runOps tick (step ps d) ops f = .ok g) (fits : Fits s f)
    (pass : (block table s ops).calls ⊆ table.entries) :
    Tracked a g ∧ Fits (block table s ops).post g := by
  obtain ⟨t,h,_⟩ := through (tail := []) next ih start ok fits (by simpa)
  exact ⟨t,h⟩

theorem through_test (next : Route.Children ps d sub) (ih : Offers table ps d sub)
    (start : Tracked a f) (ok : Drive.testCond tick popCond (step ps d) test f = .ok (side,g))
    (fits : f.vacant ⊆ limit)
    (pass : (block table {holes := limit} test).calls ⊆ table.entries)
    (endTest : within (block table {holes := limit} test).post limit) :
    Tracked a g ∧ Fits {holes := limit} g := by
  unfold Drive.testCond at ok
  obtain ⟨_,clk,more⟩ := bind_ok ok
  obtain ⟨_,done,pop⟩ := bind_ok more
  obtain ⟨valid,post⟩ := through_block next ih (start.clock clk) done ((blank fits).clock clk) pass
  refine ⟨valid.test pop,blank ?_⟩
  unfold popCond at pop
  obtain ⟨⟨_,_⟩,read,eq⟩ := bind_ok pop
  cases eq
  rw [popInt_shape read]
  exact post.within endTest

end Accord.Active
