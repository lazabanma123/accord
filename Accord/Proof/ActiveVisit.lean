import Accord.Proof.ActiveBlocks

/-! 分支和循环按实际执行路径选取已经核对的返回行。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {xs : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {c : Code} {out : Option Exit}

theorem visit (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fits : Starts s f c) (pass : Good table name (scan table s c)) :
    Arrives table name (scan table s c) g out := by
  induction actual generalizing s with
  | block ok =>
    rw [scan] at pass ⊢
    exact (through_block next offer start ok fits pass.sent).2
  | @exit e =>
    have h : Fits _ _ := fits
    cases e
    case returned =>
      obtain ⟨row,hit,known⟩ := h.exportRow
      exact ⟨⟨row,pass.rows hit,known⟩,h.possible⟩
    all_goals trivial
  | next clk left clk' _ first last =>
    rw [scan] at pass ⊢
    obtain ⟨x,y⟩ := separated pass
    have mid := (Walk.visit next (start.clock clk) left).last
    have here : Fits _ _ := fits
    have ok : Fits _ _ := first (start.clock clk) ((here.clock clk).starts _) x
    exact then_last (last (mid.clock clk') ((ok.clock clk').starts _) y)
  | @skip _ _ _ _ _ ex _ clk _ first =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    have seen := first (start.clock clk) ((here.clock clk).starts _) (separated pass).1
    exact then_first seen
  | left cond clk _ first =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    exact merged (.inl (first ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).1))
  | right cond clk _ last =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    exact merged (.inr (last ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).2))
  | done cond => exact (condition next start cond fits).2
  | stop cond clk body _ =>
    obtain ⟨valid,before⟩ := condition next start cond fits
    exact iteration (Walk.visit next (valid.clock clk) body) body.path (before.clock clk)
  | ret cond clk _ ih =>
    obtain ⟨valid,before⟩ := condition next start cond fits
    exact ih (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2
  | again cond clk body _ _ _ rest =>
    obtain ⟨valid,before⟩ := condition next start cond fits
    have walk := Walk.visit next (valid.clock clk) body
    exact rest walk.last (iteration walk body.path (before.clock clk)) pass

theorem trace (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Trace tick popCond (step ps d) c f g xs out)
    (fits : Starts s f c) (pass : Good table name (scan table s c)) :
    Arrives table name (scan table s c) g out := by
  obtain ⟨_,clk,body⟩ := actual
  exact visit next offer (start.clock clk) body (fits.clock clk) pass

end Accord.Active
