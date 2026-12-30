import Accord.Proof.ActiveReport

/-! 证明顺序块及循环条件。普通执行和失败前缀共用同一条前缀结论。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

variable {table : Table} {s : State} {a f g : Frame} {test ops tail : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}

def BlockPass (table : Table) (r : Report) := r.calls ⊆ table.entries ∧ r.packed

theorem block_check (pass : BlockPass table (block table s ops)) :
    Good table name (scan table s (.block ops)) := by
  rw [scan]
  refine ⟨pass.1,?_,pass.2⟩
  clear pass
  induction ops generalizing s with
  | nil => exact List.nil_subset _
  | cons op _ ih => exact ih (s := advance table s op)

theorem through (next : Route.Children ps d sub)
    (start : Tracked a f) (ok : Drive.runOps tick (step ps d) ops f = .ok g) (fits : Bound table s f)
    (pass : BlockPass table (block table s (ops ++ tail)))
    (guard : ∀ ⦃xs op ys m h⦄, ops ++ tail = xs ++ op :: ys →
      Drive.runOps tick (step ps d) xs f = .ok m → tick m = .ok h →
      SafeStep table ps d h op) :
    Tracked a g ∧ Bound table (block table s ops).post g ∧
      (block table (block table s ops).post tail).calls ⊆ table.entries ∧ Flow table ops f g := by
  unfold Drive.runOps at ok
  induction ops generalizing s f with
  | nil => simp at ok; cases ok; exact ⟨start,fits,pass.1,.idle rfl⟩
  | cons op rest more =>
    rw [List.foldlM_cons] at ok
    obtain ⟨m,one,run⟩ := bind_ok ok
    obtain ⟨_,clk,stepOk⟩ := bind_ok one
    have bound := start.clock clk
    obtain ⟨_,kept⟩ := inspect_step op bound next
    have stored := Bool.and_eq_true_iff.mp pass.2
    have post := guard (xs := []) (op := op) (ys := rest ++ tail) rfl rfl clk
      (fits.clock clk) stored.1 (fun _ x => pass.1 (List.mem_append_left _ x)) bound stepOk
    have tailGuard : ∀ ⦃xs x ys k h⦄, rest ++ tail = xs ++ x :: ys →
        Drive.runOps tick (step ps d) xs m = .ok k → tick k = .ok h → SafeStep table ps d h x := by
      intro xs x ys k h eq seen budget
      apply guard (xs := op :: xs) (ys := ys) _ _ budget
      · simp [eq]
      unfold Drive.runOps at seen ⊢
      rw [List.foldlM_cons,one]
      exact seen
    obtain ⟨last,fits',restPass,moves⟩ := more (kept m stepOk) run post.1
      ⟨fun _ x => pass.1 (List.mem_append_right _ x),stored.2⟩ tailGuard
    exact ⟨last,fits',restPass,(Flow.clock clk).append (post.2.append moves)⟩

theorem through_block (next : Route.Children ps d sub)
    (start : Tracked a f) (ok : Drive.runOps tick (step ps d) ops f = .ok g) (fits : Bound table s f)
    (pass : BlockPass table (block table s ops)) (guard : Guard table ps d (.block ops) f) :
    Tracked a g ∧ Bound table (block table s ops).post g ∧ Flow table ops f g := by
  obtain ⟨t,h,_,moves⟩ := through (tail := []) next start ok fits (by simpa)
    (fun _ _ _ _ _ eq run clk => guard (.block (by simpa using eq) run clk))
  exact ⟨t,h,moves⟩

theorem condition {body side} (next : Route.Children ps d sub)
    (start : Tracked a f) (ok : Drive.testCond tick popCond (step ps d) test f = .ok (side,g))
    (h : Bound table (stable table s (.loop test body)) f)
    (pass : Good table name (scan table s (.loop test body))) (guard : Guard table ps d (.loop test body) f) :
    Tracked a g ∧ Bound table (stable table s (.loop test body)) g ∧ Flow table test f g := by
  have walk := Walk.condition next start ok
  unfold Drive.testCond at ok
  obtain ⟨_,clk,rest⟩ := bind_ok ok
  obtain ⟨_,run,pop⟩ := bind_ok rest
  obtain ⟨_,done,moves⟩ := through_block next (start.clock clk) run (h.clock clk) (loop_checks pass).1
    (fun _ _ h => guard (.test clk h))
  have all : Flow table test f g := by
    simpa using (Flow.clock clk).append (moves.append (Flow.test pop))
  exact ⟨walk.last,⟨along walk all (fun _ _ m => List.mem_append_left _ m) h.1,done.2.test pop⟩,all⟩

end Accord.Active
