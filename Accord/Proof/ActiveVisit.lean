import Accord.Proof.ActiveBlocks

/-! 分支和循环按实际执行路径选取已经核对的返回行。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {xs : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {limit : List Nat} {c : Code} {out : Option Exit}

theorem visit (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fits : Starts s f c) (pass : Good table name (scan table limit s c)) :
    Arrives table name limit (scan table limit s c) g out := by
  induction actual generalizing s limit with
  | block ok =>
    rw [scan] at pass ⊢
    exact (through_block next offer start ok fits pass.sent).2
  | @exit e =>
    have h : Fits _ _ := fits
    cases e
    case returned => exact ⟨⟨_,pass.rows (.head _),h.exportRow⟩,h.possible⟩
    all_goals exact h.within pass.closed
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
  | done cond =>
    obtain ⟨test,cap,_,_⟩ := loop_checks pass
    exact (through_test next offer start cond fits test cap).2
  | stop cond clk _ ih =>
    obtain ⟨test,cap,good,_⟩ := loop_checks pass
    obtain ⟨valid,before⟩ := through_test next offer start cond fits test cap
    exact blank (ih (valid.clock clk) ((before.clock clk).starts _) good)
  | ret cond clk _ ih =>
    obtain ⟨test,cap,good,_⟩ := loop_checks pass
    obtain ⟨valid,before⟩ := through_test next offer start cond fits test cap
    exact ih (valid.clock clk) ((before.clock clk).starts _) good
  | again cond clk body back _ first rest =>
    obtain ⟨test,cap,good,bounded⟩ := loop_checks pass
    obtain ⟨valid,before⟩ := through_test next offer start cond fits test cap
    have seen := first (valid.clock clk) ((before.clock clk).starts _) good
    exact rest (Walk.visit next (valid.clock clk) body).last (jump seen back bounded) pass

theorem trace (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Trace tick popCond (step ps d) c f g xs out)
    (fits : Starts s f c) (pass : Good table name (scan table limit s c)) :
    Arrives table name limit (scan table limit s c) g out := by
  obtain ⟨_,clk,body⟩ := actual
  exact visit next offer (start.clock clk) body (fits.clock clk) pass

end Accord.Active
