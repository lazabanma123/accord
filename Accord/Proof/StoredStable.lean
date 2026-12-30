import Accord.Proof.AggregateSafetyShape

/-! 对不组装或拆分嵌套对象的指令，直接核对真实树表。
    直接调用按 enter 和 leave 选择树表，闭包调用只继承执行预算和普通值。 -/
namespace Accord.Run.StoredShape
open Physical Acceptance

variable {tag : Option Rule} {b : Option Nat} {f g : Frame} {ps : Array Procedure} {op : Op}
    {d : Nat} {sub : ChildProof}

def notCell : Op → Bool
  | .seal .. | .openCell .. | .elements .. => false
  | _ => true

theorem Trees.empty (eq : f.trees = {}) : Trees b f tag := by
  intro s
  simp [BufferProof.content,eq]
  exact Shape.empty

theorem Trees.clock (h : Trees b f tag) (ok : tick f = .ok g) : Trees b g tag := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  exact h.of_eq rfl

theorem Trees.test {choice} (h : Trees b f tag) (ok : popCond f = .ok (choice,g)) : Trees b g tag := by
  unfold popCond at ok
  obtain ⟨⟨_,_⟩,one,eq⟩ := bind_ok ok
  cases eq
  rw [popInt_shape one]
  exact h.of_eq rfl

private theorem memoryTrees {i label} (ok : memory f i label = .ok g) : g.trees = f.trees := by
  cases i <;> simp only [memory,pure_bind] at ok
  all_goals
    repeat' first
    | contradiction
    | (cases ok; rfl)
    | (obtain ⟨⟨_,r⟩,pop,k⟩ := bind_ok ok; clear ok
       rw [popInt_shape pop] at k
       try dsimp only at k
       revert k; intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; clear ok; revert k; intro ok)
    | split at ok

private theorem Trees.children {id label} (h : Trees b f tag) (ok : releaseChildren f id label = .ok g) :
    Trees b g tag := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  rw [eq] at ok
  split at ok
  · cases ok
    cases f.env id with
    | none => exact h.of_eq rfl
    | some s =>
      cases val : f.trees[s]? with
      | none => exact h.of_eq (by simp [val])
      | some => exact (h.erase s).of_eq (by simp [val])
  contradiction

private theorem duplicateTrees {src x label msg}
    (ok : duplicate f src x label msg = .ok g) : g.trees = f.trees := by
  unfold duplicate at ok
  split at ok
  · cases ok; rfl
  obtain ⟨_,read,create⟩ := bind_ok ok
  exact (memoryTrees create).trans (memoryTrees read)

private theorem storageTrees {k} (ok : storageOp f k = .ok g) : g.trees = f.trees := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    rfl
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  rw [pop_shape one] at rest
  clear ok
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; rfl)
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro rest
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; rfl)
    | split at rest

private theorem waitTrees {id} (ok : waitTask f id = .ok g) : g.trees = f.trees := by
  unfold waitTask at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; rfl

theorem Trees.basic {run : Evaluator} (old : Trees b f tag) (plain : ordinary op)
    (simple : notCell op) (ok : executeOp ps d run f op = .ok g) : Trees b g tag := by
  cases op
  case apply | invoke | «seal» | openCell | elements => contradiction
  case' text k => cases k
  case' mem i _ => cases i
  case' floating _ k => cases k
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage => exact old.of_eq (storageTrees ok)
  case duplicate => exact old.of_eq (duplicateTrees ok)
  case fresh | acquire | create | move | read | write => exact old.of_eq (memoryTrees ok)
  case free =>
    obtain ⟨_,first,mem⟩ := bind_ok ok
    exact (old.children first).of_eq (memoryTrees mem)
  case launch =>
    unfold launch at ok
    obtain ⟨_,_,rest⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok rest
    split at eq
    · contradiction
    cases eq; exact old.of_eq rfl
  all_goals
    repeat' first
    | contradiction
    | (cases ok; exact old.of_eq rfl)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; have hit := waitTrees wait; cases eq; exact old.of_eq hit)
    | (obtain ⟨⟨z,rr⟩,pop,k⟩ := bind_ok ok; clear ok
       first
       | rw [popInt_shape pop] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape pop] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape pop] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; exact old.of_eq rfl)
    | split at ok

theorem Trees.direct {args cross caller child}
    (old : Trees b f tag) (entered : enter f args cross = .ok (caller,child)) (label : String) :
    Trees b (stamp child label) tag := by
  have h := (enter_mixed entered).2.trees
  cases cross
  · exact Trees.empty h
  exact old.of_eq h

theorem Trees.closure {args n ix} (entered : Route.spread f args n = .ok (g,ix)) :
    Trees b g tag := by
  rw [Route.spread_shape entered]
  exact Trees.empty rfl

theorem Trees.returned {child args cross} (caller : Trees b f tag) (callee : Trees b child tag)
    (out : Return.Returned f child g args cross) : Trees b g tag := by
  by_cases h : cross = true
  · exact callee.of_eq (out.shared h).treeTable
  exact caller.of_eq (out.isolated h).1.trees

theorem Trees.call (old : Trees b f tag) (nonlocal : ordinary op = false) (r : Route ps d sub f op)
    (child : ∀ ⦃p start done⦄, sub p start → Trees b start tag →
      executeCode ps (d+1) p.code start = .ok done → Trees b done tag)
    (ok : step ps d f op = .ok g) : Trees b g tag := by
  unfold step at ok
  cases r with
  | basic plain => rw [nonlocal] at plain; contradiction
  | refused err reject => rw [reject] at ok; contradiction
  | partialApp name args caller loaded save =>
    rw [save] at ok
    cases ok
    obtain ⟨_,_,_,bound,clos,_⟩ := loaded
    rw [pop_shape clos,popArgs_shape bound]
    exact old.of_eq rfl
  | invoke pick room modes entered mix called proof handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    have final := child proof (old.direct entered _) ran
    obtain ⟨_,_,rfl,h⟩ := handoff done g ran res
    have same := congrArg Frame.trees (enter_mixed entered).1
    have caller := old.of_eq same
    exact (caller.returned final h).of_eq rfl
  | apply pick room load empty called proof handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    exact old.of_eq (handoff done g ran res).2.trees

end Accord.Run.StoredShape
