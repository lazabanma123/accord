import Accord.Proof.ActiveBlocks

/-! 分支和循环按实际执行路径选取已经核对的返回行。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {xs : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {c : Code} {out : Option Exit}

theorem visit (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) :
    Arrives table name (scan table s c) g out ∧ Flow table xs f g := by
  induction actual generalizing s with
  | block ok =>
    rw [scan] at pass ⊢
    exact (through_block next offer start ok fits pass.sent).2
  | @exit e =>
    have h : Fits _ _ := fits
    refine ⟨?_,.idle rfl⟩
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
    obtain ⟨ok,moves⟩ := first (start.clock clk) ((here.clock clk).starts _) x
    have fit : Fits _ _ := ok
    obtain ⟨done,more⟩ := last (mid.clock clk') ((fit.clock clk').starts _) y
    exact ⟨then_last done,((Flow.clock clk).append moves).append ((Flow.clock clk').append more)⟩
  | @skip _ _ _ _ _ ex _ clk _ first =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    have seen := first (start.clock clk) ((here.clock clk).starts _) (separated pass).1
    exact ⟨then_first seen.1,(Flow.clock clk).append seen.2⟩
  | left cond clk _ first =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    obtain ⟨done,moves⟩ := first ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).1
    exact ⟨merged (.inl done),(Flow.test cond).append ((Flow.clock clk).append moves)⟩
  | right cond clk _ last =>
    rw [scan] at pass ⊢
    have here : Fits _ _ := fits
    obtain ⟨done,moves⟩ := last ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).2
    exact ⟨merged (.inr done),(Flow.test cond).append ((Flow.clock clk).append moves)⟩
  | done cond => exact (condition next offer start cond fits pass).2
  | stop cond clk body first =>
    obtain ⟨valid,before,test⟩ := condition next offer start cond fits pass
    have moves := (first (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2).2
    exact ⟨iteration (Walk.visit next (valid.clock clk) body) moves body.path (before.clock clk),
      test.append ((Flow.clock clk).append moves)⟩
  | ret cond clk _ ih =>
    obtain ⟨valid,before,test⟩ := condition next offer start cond fits pass
    obtain ⟨res,moves⟩ := ih (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2
    exact ⟨res,test.append ((Flow.clock clk).append moves)⟩
  | again cond clk body _ _ first rest =>
    obtain ⟨valid,before,test⟩ := condition next offer start cond fits pass
    have walk := Walk.visit next (valid.clock clk) body
    have moves := (first (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2).2
    obtain ⟨res,more⟩ := rest walk.last (iteration walk moves body.path (before.clock clk)) pass
    exact ⟨res,(test.append ((Flow.clock clk).append moves)).append more⟩

theorem trace (next : Route.Children ps d sub) (offer : Offers table ps d sub)
    (start : Tracked a f) (actual : Drive.Trace tick popCond (step ps d) c f g xs out)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) :
    Arrives table name (scan table s c) g out ∧ Flow table xs f g := by
  obtain ⟨_,clk,body⟩ := actual
  obtain ⟨res,moves⟩ := visit next offer (start.clock clk) body (fits.clock clk) pass
  exact ⟨res,(Flow.clock clk).append moves⟩

end Accord.Active
