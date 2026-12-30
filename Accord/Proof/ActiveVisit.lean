import Accord.Proof.ActiveBlocks

/-! 分支和循环按实际执行路径选取已经核对的返回行。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {xs : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {c : Code} {out : Option Exit}

theorem recovered {r : Report} (post : Arrives table name r g out)
    (back : out = none ∨ out = some .again) : StoredShape.Trees table.bound g table.rule := by
  rcases back with rfl|rfl
  · exact post.2
  · exact post

theorem visit (next : Route.Children ps d sub)
    (start : Tracked a f) (actual : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) (guard : Guard table ps d c f) :
    Arrives table name (scan table s c) g out ∧ Flow table xs f g := by
  induction actual generalizing s with
  | block ok =>
    rw [scan] at pass ⊢
    exact (through_block next start ok fits ⟨pass.sent,pass.packed⟩ guard).2
  | @exit e =>
    have h : Bound table _ _ := fits
    refine ⟨?_,.idle rfl⟩
    cases e
    case returned =>
      obtain ⟨row,hit,known⟩ := h.1.exportRow
      exact ⟨⟨⟨row,pass.rows hit,known⟩,h.1.possible⟩,h.2,h.1.alternative⟩
    all_goals exact h.2
  | next clk left clk' _ first last =>
    rw [scan] at pass ⊢
    obtain ⟨x,y⟩ := separated pass
    have mid := (Walk.visit next (start.clock clk) left).last
    have here : Bound table _ _ := fits
    obtain ⟨ok,moves⟩ := first (start.clock clk) ((here.clock clk).starts _) x
      (fun _ _ h => guard (.first (.clock clk h)))
    have fit : Bound table _ _ := ok
    obtain ⟨done,more⟩ := last (mid.clock clk') ((fit.clock clk').starts _) y
      (fun _ _ h => guard (.next ⟨_,clk,left⟩ (.clock clk' h)))
    exact ⟨then_last done,((Flow.clock clk).append moves).append ((Flow.clock clk').append more)⟩
  | @skip _ _ _ _ _ ex _ clk _ first =>
    rw [scan] at pass ⊢
    have here : Bound table _ _ := fits
    have seen := first (start.clock clk) ((here.clock clk).starts _) (separated pass).1
      (fun _ _ h => guard (.first (.clock clk h)))
    exact ⟨then_first seen.1,(Flow.clock clk).append seen.2⟩
  | left cond clk _ first =>
    rw [scan] at pass ⊢
    have here : Bound table _ _ := fits
    obtain ⟨done,moves⟩ := first ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).1
      (fun _ _ h => guard (.branch cond (.clock clk h)))
    exact ⟨merged (.inl done),(Flow.test cond).append ((Flow.clock clk).append moves)⟩
  | right cond clk _ last =>
    rw [scan] at pass ⊢
    have here : Bound table _ _ := fits
    obtain ⟨done,moves⟩ := last ((start.test cond).clock clk)
      (((here.choose cond).clock clk).starts _) (separated pass).2
      (fun _ _ h => guard (.branch cond (.clock clk h)))
    exact ⟨merged (.inr done),(Flow.test cond).append ((Flow.clock clk).append moves)⟩
  | done cond => exact (condition next start cond fits pass guard).2
  | stop cond clk body first =>
    obtain ⟨valid,before,test⟩ := condition next start cond fits pass guard
    obtain ⟨atEnd,moves⟩ := first (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2
      (fun _ _ h => guard (.body cond (.clock clk h)))
    exact ⟨⟨iteration (Walk.visit next (valid.clock clk) body) moves body.path (by simp)
      (before.clock clk).1 atEnd,atEnd⟩,
      test.append ((Flow.clock clk).append moves)⟩
  | ret cond clk _ ih =>
    obtain ⟨valid,before,test⟩ := condition next start cond fits pass guard
    obtain ⟨res,moves⟩ := ih (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2
      (fun _ _ h => guard (.body cond (.clock clk h)))
    exact ⟨res,test.append ((Flow.clock clk).append moves)⟩
  | again cond clk body back _ first rest =>
    obtain ⟨valid,before,test⟩ := condition next start cond fits pass guard
    have walk := Walk.visit next (valid.clock clk) body
    obtain ⟨atEnd,moves⟩ := first (valid.clock clk) ((before.clock clk).starts _) (loop_checks pass).2
      (fun _ _ h => guard (.body cond (.clock clk h)))
    have trees := recovered atEnd back
    obtain ⟨res,more⟩ := rest walk.last ⟨iteration walk moves body.path
      (by rcases back with rfl | rfl <;> simp) (before.clock clk).1 atEnd,trees⟩ pass
      (fun _ _ h => guard (.again cond ⟨_,clk,body⟩ back h))
    exact ⟨res,(test.append ((Flow.clock clk).append moves)).append more⟩

theorem trace (next : Route.Children ps d sub)
    (start : Tracked a f) (actual : Drive.Trace tick popCond (step ps d) c f g xs out)
    (fits : Starts table s f c) (pass : Good table name (scan table s c)) (guard : Guard table ps d c f) :
    Arrives table name (scan table s c) g out ∧ Flow table xs f g := by
  obtain ⟨_,clk,body⟩ := actual
  obtain ⟨res,moves⟩ := visit next (start.clock clk) body (fits.clock clk) pass (fun _ _ h => guard (.clock clk h))
  exact ⟨res,(Flow.clock clk).append moves⟩

end Accord.Active
