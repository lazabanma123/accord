import Accord.Proof.InputReturns
import Accord.Proof.AccessWrites

/-! 从同一条实际调用取得栈高、写回范围和新占位的候选位置。
    保护默认堆还要用到子过程遵守返回权限的证明。 -/
namespace Accord.Run.Entry
open Physical Acceptance FrameInputs

variable {ps : Array Procedure} {d : Nat} {sub : ChildProof}
    {op : Op} {rootFrame f g a b : Frame} {args : List Input.Arg}
    {target : Option Nat} {outputs : Option (List (Nat × Ty))}

private theorem enter_size {cross} (ok : enter f args cross = .ok (a,b)) :
    a.stack.length + args.countP (·.1 == .value) = f.stack.length := by
  unfold enter at ok
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := bind_ok ok
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨_,_,eq⟩ := bind_ok more
    cases eq
    exact popArgs_count pop

private theorem kept {t slots} (ok : Lower.respects [] [0] (.invoke t args target outputs slots)) :
    ¬Access.Receiver args target outputs 0 := by
  simp only [Lower.respects,ResultPorts.targets,List.all_append,Bool.and_eq_true] at ok
  rintro (⟨m,mem,hp,_⟩|rfl|⟨ty,mem,hp⟩)
  · have bad := List.all_eq_true.mp ok.1 _ mem
    simp [hp] at bad
  · simp at ok
  · have bad := List.all_eq_true.mp ok.2.2 0 (by
      exact List.mem_filterMap.mpr ⟨(_,ty),mem,by simp [hp]⟩)
    simp at bad

private theorem applied {name vs n t} (read : Route.Loaded f a n name vs)
    (env : g.env = a.env) (vars : g.vars = a.vars)
    (bundle : g.bundle = a.bundle) (value : g.result = a.result)
    (len : g.stack.length = a.stack.length + 1) : Change f g (.apply t n) := by
  obtain ⟨_,_,_,xs,pop,_⟩ := read
  have shape := pop_shape pop
  rw [popArgs_shape xs] at shape
  refine .simple rfl rfl (env.trans (by rw [shape])) (vars.trans (by rw [shape]))
    (bundle.trans (by rw [shape]; rfl)) (by rw [value,shape]; rfl) ?_
  have one := popArgs_count xs
  have two := pop_length pop
  simp only [CallStack.height]
  omega

def Returns (ps : Array Procedure) (d : Nat) (sub : ChildProof) : Prop :=
  ∀ ⦃p s done⦄, sub p s → executeCode ps (d+1) p.code s = .ok done →
    p.output.all (Lower.canExport p.modes) ∧ Access.Valid p.modes done

def stateOf (f : Frame) : ReturnControl.State := ⟨f.stack.length,f.result.isSome⟩

def touched : Op → List Nat
  | op@(.invoke _ args ..) => updates args ++ writes op
  | op => writes op

structure Completed (ps : Array Procedure) (d : Nat) (sub : ChildProof)
    (f g : Frame) (op : Op) : Prop where
  state : stateOf g = ReturnControl.advance (stateOf f) op
  ifPost : Returns ps d sub → Change f g op
  changes : Changes f g (touched op) (Activation.added f.vacant op)

private theorem applied_changes {k name vs} (popped : Route.Loaded f a k name vs)
    (vars : g.vars = a.vars) (vacant : g.vacant = a.vacant) :
    Changes f g (touched op) (Activation.added f.vacant op) := by
  obtain ⟨_,_,_,xs,pop,_⟩ := popped
  have shape := pop_shape pop
  rw [popArgs_shape xs] at shape
  exact .same (vars.trans (by rw [shape])) (vacant.trans (by rw [shape]))

theorem completed (bound : Tracked rootFrame f) (r : Route ps d sub f op)
    (ok : step ps d f op = .ok g) :
    Completed ps d sub f g op := by
  have full : Change f g op → Changes f g (touched op) (Activation.added f.vacant op) →
      Completed ps d sub f g op :=
    fun h e => ⟨by simp only [stateOf,ReturnControl.advance,h.stack,h.value],fun _ => h,e⟩
  unfold step at ok
  cases r with
  | basic plain =>
    have localStep := basic bound plain ok
    refine full localStep.toChange ?_
    rw [show touched op = writes op by cases op <;> first | rfl | contradiction]
    exact localStep.effect
  | refused err reject => rw [reject] at ok; contradiction
  | partialApp name args caller popped save =>
    rw [save] at ok
    cases ok
    exact full (applied popped rfl rfl rfl rfl rfl) (applied_changes popped rfl rfl)
  | apply pick room read plain called proof handoff =>
    obtain ⟨_,_,popped,_⟩ := read
    rw [called] at ok
    obtain ⟨_,_,res⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok res
    cases eq
    exact full (applied popped rfl rfl rfl rfl rfl) (applied_changes popped rfl rfl)
  | @invoke args outputs t target slots p caller child pick room modes entry mix called proof handoff =>
    have flag : target.isSome = p.output.isSome := by
      by_cases fit : (args.map Prod.fst == p.modes && target.isSome == p.output.isSome) = true
      · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fit).2
      simp only [executeOp,pick,fit] at ok
      contradiction
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨landed,pass,rfl,_⟩ := handoff done g ran res
    obtain ⟨vars,res,len,effect⟩ := leave_values pass
    have size := enter_size entry
    have height : landed.stack.length =
        CallStack.height f.stack.length (.invoke t args target outputs slots) := by
      simp only [CallStack.height,CallStack.need,flag,len,←size,Nat.add_sub_cancel]
    have rest := (enter_mixed entry).1
    rw [rest] at res
    have value : landed.result = f.result := res
    rw [rest] at effect
    refine ⟨?_,?_,effect.relocate rfl rfl rfl rfl⟩
    · simp only [stateOf,stamp,ReturnControl.advance,ReturnControl.result,height,value]
    intro post
    obtain ⟨send,valid⟩ := post proof ran
    rw [←modes] at send valid
    rw [rest] at pass vars
    have limits : Within {f with stack := caller.stack} :=
      ⟨bound.names,bound.data,bound.epochs⟩
    have writes := (Access.writeback limits send valid pass).1
    refine ⟨fun _ m => vars m,?_,height,writes.bundle,by simp [stamp,value,ReturnControl.result]⟩
    intro b base check
    obtain ⟨yes,safe⟩ := Bool.and_eq_true_iff.mp check
    exact (writes.binding (kept safe)).trans (base yes)

end Accord.Run.Entry
