import Accord.Proof.InputMemory

/-! 顺序执行的普通指令。栈只量长度，弹出、打包和函数捕获
    均依据解释器实际取出的参数数目。 -/
namespace Accord.Run.Entry
open Physical FrameInputs

variable {f g a : Frame} {ps : Array Procedure} {d : Nat} {run : Evaluator}

private theorem popCount {xs : List Nat} {z u : Frame × List Value}
    (done : forIn xs z (fun _ x => do
      let item ← pop x.1
      pure (ForInStep.yield (item.2,item.1::x.2))) = (.ok u : Check (Frame × List Value))) :
    u.1.stack.length + xs.length = z.1.stack.length := by
  induction xs generalizing z with
  | nil => rw [List.forIn_nil] at done; cases done; rfl
  | cons hd xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨t,one,rest⟩ := bind_ok done
    obtain ⟨⟨v,r⟩,hit,save⟩ := bind_ok one
    cases save
    have next := ih (z := (r,v::z.2)) rest
    have first := pop_length hit
    simp only [List.length_cons] at next ⊢
    omega

theorem popArgs_count {vs k} (ok : popArgs f k = .ok (vs,g)) :
    g.stack.length + k = f.stack.length := by
  simp only [popArgs,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨⟨u,xs⟩,fold,rest⟩ := bind_ok ok
  cases rest
  simpa [Std.Legacy.Range.size] using popCount fold

private theorem storage {op} (ok : storageOp f op = .ok g) : LocalChange f g (.storage op) := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    exact .simple rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  have len := pop_length one
  rw [pop_shape one] at rest
  clear ok
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; refine .simple rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
       simp only [CallStack.height,CallStack.storage,List.length_cons] <;> omega)
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | have size := int_length step
         rw [popInt_shape step] at k
         dsimp only at size
         try dsimp only at k
         revert k; intro rest
       | have size := pop_length step
         rw [pop_shape step] at k
         dsimp only at size
         cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; refine .simple rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
       simp only [CallStack.height,CallStack.storage,List.length_cons] <;> omega)
    | split at rest

private theorem waited {id} (ok : waitTask f id = .ok g) : Cells f g [] := by
  have jobs := Tasks.join ok
  simp only [waitTask] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; exact ⟨.same rfl rfl rfl,fun h => h,rfl,⟨fun _ h => h,jobs,fun _ _ => ⟨rfl,rfl⟩⟩,.same rfl rfl⟩

theorem basic {op} (bound : Tracked a f) (plain : ordinary op)
    (ok : executeOp ps d run f op = .ok g) : LocalChange f g op := by
  cases op
  case apply | invoke => contradiction
  case' text op => cases op
  case' mem i _ => cases i
  case' floating _ op => cases op
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage => exact storage ok
  case elements op l =>
    have h := elements ok
    cases op <;> exact Cells.change rfl rfl rfl rfl h
  case duplicate => exact duplicate bound ok
  case «seal» => exact Cells.change rfl rfl rfl rfl (packed ok)
  case openCell => exact Cells.change rfl rfl rfl rfl (unpacked ok)
  case launch =>
    have jobs := Tasks.start ok
    unfold launch at ok
    obtain ⟨_,_,rest⟩ := bind_ok ok
    obtain ⟨_,_,last⟩ := bind_ok rest
    split at last
    · contradiction
    cases last
    exact ⟨.simple rfl rfl rfl rfl rfl rfl rfl,⟨fun _ h => h,jobs,fun _ _ => ⟨rfl,rfl⟩⟩,.same rfl rfl⟩
  case vacant =>
    split at ok
    · contradiction
    cases ok
    exact ⟨.simple rfl rfl rfl rfl rfl rfl rfl,.same rfl rfl rfl rfl,
      .add rfl (by simp [Activation.added]) rfl⟩
  case fresh => exact (created (bound.memory_shape ok trivial).2.2.2).1
  case acquire => exact (created (bound.memory_shape ok trivial).2.2.2).2
  case read | create | move | write => exact memory (bound.memory_shape ok trivial).2.2.2
  case free => exact released bound ok
  case set id =>
    obtain ⟨⟨_,_⟩,p,done⟩ := bind_ok ok
    have len := pop_length p
    rw [pop_shape p] at done
    cases done
    refine ⟨⟨?_,fun _ base pass => base (Bool.and_eq_true_iff.mp pass).1,?_,rfl,rfl⟩,
      .same rfl rfl rfl rfl,.insert rfl (by simp [writes]) rfl⟩
    · intro i item
      rw [Std.HashMap.mem_insert]
      rcases item with old|hit
      · exact .inr old
      · simp [writes] at hit
        exact .inl (by simp [hit])
    · simp only [CallStack.height]; omega
  all_goals
    repeat' first
    | contradiction
    | (cases ok; refine .simple rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
       first | rfl | simp only [CallStack.height,List.length_cons] <;> omega)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; cases eq
       have h := waited wait
       exact Cells.change rfl rfl rfl rfl ⟨⟨fun _ m => h.vars m,h.stack,h.result⟩,h.base,h.bundle,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok ok
       clear ok
       first
       | have n := int_length step
         rw [popInt_shape step] at k; try dsimp only at n
         try dsimp only at k
         revert k; intro ok
       | have n := popArgs_count step
         rw [popArgs_shape step] at k; try dsimp only at n
         try dsimp only at k
         revert k; intro ok
       | have n := pop_length step
         rw [pop_shape step] at k; try dsimp only at n
         cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; refine .simple rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
       simp only [CallStack.height,List.length_cons] <;> omega)

end Accord.Run.Entry
