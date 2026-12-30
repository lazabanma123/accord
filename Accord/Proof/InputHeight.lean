import Accord.Proof.InputSteps
import Accord.Proof.FrameStep

/-! 把静态实参栈下界带到真实调用点。仅从执行前缀计算，
    条件弹栈在 Drive 中发生，不在资源指令列表里。 -/
namespace Accord.Run.Entry
open Physical Acceptance CallStack

variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {start f g : Frame}
    {xs ys : List Op} {n k : Nat} {branch : Bool} {code : Code}

theorem height_mono (op : Op) (le : n ≤ k) : height n op ≤ height k op := by
  cases op
  case' storage op => cases op
  case' text op => cases op
  case' mem i _ => cases i
  case' floating _ op => cases op
  all_goals simp only [height,CallStack.storage] <;> omega

theorem tick_size (ok : tick f = .ok g) : g.stack.length = f.stack.length := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  rfl

theorem pop_size (ok : popCond f = .ok (branch,g)) (le : n ≤ f.stack.length) :
    n-1 ≤ g.stack.length := by
  unfold popCond at ok
  obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok ok
  cases eq
  have size := int_length hit
  omega

theorem block_size (next : Route.Children ps d sub) (startOk : Tracked start f)
    (ran : Drive.runOps tick (step ps d) xs f = .ok g)
    (le : n ≤ f.stack.length) (pass : block n (xs ++ ys) = some k) :
    Tracked start g ∧ ∃ m, m ≤ g.stack.length ∧ block m ys = some k := by
  unfold Drive.runOps at ran
  induction xs generalizing n f with
  | nil =>
    simp at ran
    cases ran
    exact ⟨startOk,n,le,pass⟩
  | cons op xs ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨m,one,more⟩ := bind_ok ran
    obtain ⟨x,budget,ok⟩ := bind_ok one
    have h := startOk.clock budget
    obtain ⟨r,bound⟩ := inspect_step op h next
    rw [List.cons_append,block] at pass
    split at pass
    · refine ih (bound m ok) more ?_ pass
      have size : m.stack.length = height x.stack.length op :=
        congrArg ReturnControl.State.level (completed h r ok).state
      rw [size,tick_size budget]
      exact height_mono op le
    contradiction

theorem done (next : Route.Children ps d sub) (startOk : Tracked start f)
    (ran : Drive.runOps tick (step ps d) xs f = .ok g)
    (le : n ≤ f.stack.length) (pass : block n xs = some k) :
    Tracked start g ∧ k ≤ g.stack.length := by
  obtain ⟨bound,m,size,last⟩ := block_size next startOk ran le
    (ys := []) (by simpa using pass)
  simp [block] at last
  exact ⟨bound,last ▸ size⟩

theorem condition_size (next : Route.Children ps d sub) (startOk : Tracked start f)
    (ran : Drive.testCond tick popCond (step ps d) xs f = .ok (branch,g))
    (pass : block 0 xs = some k) : k-1 ≤ g.stack.length := by
  unfold Drive.testCond at ran
  obtain ⟨_,budget,rest⟩ := bind_ok ran
  obtain ⟨_,ops,cond⟩ := bind_ok rest
  exact pop_size cond (done next (startOk.clock budget) ops (Nat.zero_le _) pass).2

theorem seq_sizes {x y} (ok : scan n (.seq x y) = some k) :
    ∃ m, scan n x = some m ∧ scan m y = some k := by
  simpa [scan,Option.bind_eq_some_iff] using ok

theorem branch_sizes {x y} (ok : scan n (.branch x y) = some k) :
    ∃ a b, scan (n-1) x = some a ∧ scan (n-1) y = some b ∧ k = min a b := by
  simp only [scan,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,l,b,r,eq⟩ := ok
  cases eq
  exact ⟨a,b,l,r,rfl⟩

theorem loop_sizes {test body} (ok : scan n (.loop test body) = some k) :
    ∃ a b, block 0 test = some a ∧ scan (a-1) body = some b ∧ k = 0 := by
  simp only [scan,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,l,b,r,eq⟩ := ok
  cases eq
  exact ⟨a,b,l,r,rfl⟩

end Accord.Run.Entry
