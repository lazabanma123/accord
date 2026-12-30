import Accord.Proof.ProcedureSound

/-! 栈高上界和结果的必然存在性由同一条真实执行路径推进。
    只在已成功执行的指令上使用栈高公式，不预设指令一定可以执行。 -/
namespace Accord.ReturnControl
open Run Run.Physical Acceptance

structure Fits (s : State) (f : Frame) : Prop where
  size : f.stack.length ≤ s.level
  ready : s.value → f.result.isSome

variable {s t : State} {a f g : Frame} {ps : Array Procedure} {d : Nat} {sub : ChildProof}
    {branch : Bool} {xs : List Op} {op : Op}

theorem Fits.weaken (h : Fits s f) (le : below s t) : Fits t f := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at le
  refine ⟨Nat.le_trans h.size le.1,fun ready => h.ready ?_⟩
  simpa [ready] using le.2

theorem Fits.clock (h : Fits s f) (ok : tick f = .ok g) : Fits s g := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  exact ⟨h.size,h.ready⟩

theorem Fits.condition (h : Fits s f) (ok : popCond f = .ok (branch,g)) : Fits (pop s) g := by
  unfold popCond at ok
  obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok ok
  cases eq
  have size := int_length hit
  refine ⟨?_,?_⟩
  · simp only [pop]
    have := h.size
    omega
  rw [popInt_shape hit]
  exact h.ready

theorem Fits.step (h : Fits s f) (shape : Run.Entry.stateOf g = advance (Run.Entry.stateOf f) op) :
    Fits (advance s op) g := by
  have level : g.stack.length = CallStack.height f.stack.length op := congrArg State.level shape
  have ready : g.result.isSome = result f.result.isSome op := congrArg State.value shape
  refine ⟨by rw [level]; exact Run.Entry.height_mono op h.size,?_⟩
  rw [ready]
  simp only [advance]
  cases op <;> first | exact h.ready | exact id

theorem block (next : Route.Children ps d sub) (start : Tracked a f)
    (ok : Drive.runOps tick (step ps d) xs f = .ok g) (h : Fits s f) :
    Tracked a g ∧ Fits (xs.foldl advance s) g := by
  unfold Drive.runOps at ok
  induction xs generalizing s f with
  | nil => simp at ok; cases ok; exact ⟨start,h⟩
  | cons op xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok ok
    obtain ⟨_,clk,run⟩ := bind_ok one
    have bound := start.clock clk
    obtain ⟨r,keep⟩ := inspect_step op bound next
    exact ih (keep m run) more ((h.clock clk).step (Run.Entry.completed bound r run).state)

theorem test (next : Route.Children ps d sub) (start : Tracked a f)
    (ok : Drive.testCond tick popCond (step ps d) xs f = .ok (branch,g)) (h : Fits s f) :
    Tracked a g ∧ Fits (pop (xs.foldl advance s)) g := by
  unfold Drive.testCond at ok
  obtain ⟨_,clk,rest⟩ := bind_ok ok
  obtain ⟨_,ops,cond⟩ := bind_ok rest
  obtain ⟨valid,after⟩ := block next (start.clock clk) ops (h.clock clk)
  exact ⟨valid.test cond,after.condition cond⟩

end Accord.ReturnControl
