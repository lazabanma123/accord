import Accord.Proof.ActiveBlock
import Accord.Proof.ReturnProgress

/-! 将归还错误逆推到实际实参。只要求和结果有关的参数没有占位。 -/
namespace Accord.Activation
open Run Run.Physical Run.Entry

variable {a f g : Frame} {xs : List Nat} {op : Op} {i : Nat} {p : Procedure}
    {ops : List Op} {d n : Nat} {code : CheckedProcedures} {fall : Needs}

private theorem HasHole.combine {l r : Needs} (h : HasHole f l ∨ HasHole f r) :
    HasHole f (both l r) := by
  intro ids pass
  cases l with
  | none => contradiction
  | some left =>
    cases r with
    | none => contradiction
    | some right =>
      change some (left ++ right).eraseDups = some ids at pass
      cases pass
      rcases h with leftHit|rightHit
      · obtain ⟨i,m,v⟩ := leftHit _ rfl
        exact ⟨i,by simp [m],v⟩
      obtain ⟨i,m,v⟩ := rightHit _ rfl
      exact ⟨i,by simp [m],v⟩

private def atExit (xs : List Nat) (fall : Needs) (out : Option Exit) :=
  if out.isSome then some xs else fall

private theorem path {c : Code} {out : Option Exit}
    (which : ExecutionPath c ops out)
    (walk : Walk code.items d (Access.Verified code n (d+1)) a f ops g)
    (after : HasHole g (atExit xs fall out)) : HasHole f (scan xs c fall) := by
  induction c generalizing fall ops out f g with
  | block =>
    cases which
    exact back_block walk after
  | exit =>
    cases which
    exact back_block (ops := []) walk (need := some xs) after
  | seq l r ih jh =>
    cases which with
    | @next _ ys _ zs _ first last =>
      obtain ⟨m,u,v⟩ := walk.split (xs := ys) (ys := zs) rfl
      exact ih first u (jh last v after)
    | skip first => exact ih first walk after
  | branch l r ih jh =>
    cases which with
    | left w => exact HasHole.combine (.inl (ih w walk after))
    | right w => exact HasHole.combine (.inr (jh w walk after))
  | loop test body =>
    intro ids pass
    cases fall with
    | none => contradiction
    | some tail =>
      simp only [scan,repeatable,Option.bind_eq_bind,Option.bind] at pass
      split at pass
      · rename_i h
        cases pass
        obtain ⟨bound,keep⟩ := Bool.and_eq_true_iff.mp h
        refine trace walk (which.asPrefix.allOps keep) ?_
        cases out <;> obtain ⟨i,m,v⟩ := after _ rfl <;>
          exact ⟨i,List.contains_iff_mem.mp (List.all_eq_true.mp bound i (by simp [m])),v⟩
      contradiction

def Missing (p : Procedure) (args : List Input.Arg) (f : Frame) :=
  ∃ j m x, args[j]? = some (m,x) ∧ m.heap ∧ j+1 ∈ demand p ∧ x ∈ f.vacant

theorem input_hole {args : List Input.Arg} {cross}
    (mix : MixedInputs f g args cross) (gap : i ∈ g.vacant) :
    ∃ j m x, i = j+1 ∧ args[j]? = some (m,x) ∧ m.heap ∧ x ∈ f.vacant := by
  cases i with
  | zero => exact False.elim (mix.placeholders.1 gap)
  | succ j =>
    cases found : args[j]? with
    | none =>
      have lt := List.getElem?_eq_none_iff.mp found
      exact False.elim ((mix.outside (j+1) (by omega)).2 gap)
    | some arg =>
      obtain ⟨m,x⟩ := arg
      have h := mix.binding _ _ found
      simp only [Input.Bound] at h
      split at h
      · rename_i heap
        split at h
        · exact ⟨j,m,x,rfl,found,heap,List.contains_iff_mem.mp (by assumption)⟩
        obtain ⟨_,_,_,act⟩ := h; contradiction
      exact False.elim (h.2.1 gap)

/-- 单个资源结果若在归还时仍有占位，找出调用前已经有占位的具体实参。
    只需过程本身的静态依赖检查，无须假设所有形参均活跃。 -/
theorem missing {args : List Input.Arg} {caller child : Frame} {cross label err}
    (pass : checked p)
    (entry : enter f args cross = .ok (caller,child))
    (proof : Access.Verified code n d p (stamp child label))
    (ran : executeCode code.items d p.code (stamp child label) = .ok g)
    (bad : Obstacle g p.output err) : Missing p args f := by
  cases bad with
  | inactive j gap hit =>
    cases n with
    | zero => rw [Access.Verified] at proof; contradiction
    | succ n =>
      obtain ⟨last,_,_,_,run,_,_,_,endRun⟩ := proof.path
      rcases endRun with ⟨_,ok,eq,which⟩|⟨_,fail,_⟩
      · rw [ran] at ok; cases ok
        rw [eq] at gap
        have post : HasHole last (atExit [j] (some [j]) g.exit) := by
          intro ids h
          simp [atExit] at h
          exact ⟨j,by simp [←h],gap⟩
        have start := path which run.walk post
        obtain ⟨required,valid⟩ := Option.isSome_iff_exists.mp pass
        have name : demand p = required := by simp [demand,valid]
        simp [inspect,hit] at valid
        obtain ⟨i,need,old⟩ := start _ valid
        obtain ⟨k,m,x,rfl,found,heap,gap⟩ := input_hole (enter_mixed entry).2 old
        exact ⟨k,m,x,found,heap,name.symm ▸ need,gap⟩
      rw [ran] at fail; contradiction

end Accord.Activation
