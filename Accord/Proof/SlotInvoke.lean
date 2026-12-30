import Accord.Proof.InputReady
import Accord.Proof.AccessBorrow

/-! 不能把结果写到一个仍有未移交对象的位置。允许把刚 Move 出去的
    名字再次用作结果。前者来自 E，后者由参与核账的实际槽区分。 -/
namespace Accord.Run.Entry
open Acceptance NameBalance Access Physical Projection SHITalgebra

variable {f g a child b : Frame} {args : List Input.Arg} {p : Procedure}
    {t : Token} {target : Option Nat} {fields : Option ReturnCheck.Fields}
    {slots : List Nat} {ms : List Passing} {x s : Nat}

private theorem retained
    (need : Needs f ((args.filterMap Passing.effect).map Replay.eraseHint ++
      (ResultPorts.targets target fields).map born))
    (old : ¬Return.Handed f args s) (atX : f.env x = some s) :
    ¬ Receiver args target fields x := by
  have no : (.taken,x) ∉ args := fun mem => old ⟨.taken,x,mem,rfl,rfl,atX⟩
  have free : x ∉ ResultPorts.targets target fields := by
    intro mem
    obtain ⟨left,right,e⟩ := List.append_of_mem mem
    have h := need ((args.filterMap Passing.effect).map Replay.eraseHint ++ left.map born)
      (born x) (right.map born) (by rw [e]; simp) x 0 rfl
    rw [net_append,erase_net,noConsumption no,net_births] at h
    simp [count,mark,atX] at h
    omega
  rintro (⟨m,mem,hp,ex⟩|single|⟨ty,mem,hp⟩)
  · exact old ⟨m,x,mem,hp,ex,atX⟩
  · exact free (List.mem_append_left _ (by simp [single]))
  exact free (List.mem_append_right _ (List.mem_filterMap.mpr ⟨(x,ty),mem,by simp [hp]⟩))

private theorem safeRoot (permit : Permit ms args target fields) (valid : Valid ms f)
    (atZero : f.env 0 = some 0) : ¬Return.Handed f args 0 := by
  rintro ⟨m,x,hit,heap,_,atX⟩
  exact (permit.arg hit).1 heap (valid.unique Access.zero atZero atX).symm

theorem invoke_covers {u v : Replay.Cursor} {ys}
    (inside : Within f) (valid : Valid ms f)
    (permit : Permit ms args target fields)
    (fit : (Op.invoke t args target fields slots).exactHandoff)
    (aligned : Aligned f u (Op.invoke t args target fields slots).effects)
    (replayed : Replay.run u (Op.invoke t args target fields slots).effects = some (v,ys))
    (entered : enter f args (Cross p args fields) = .ok (a,child))
    (tasks : Tasks child → Tasks b)
    (send : p.output.all (Lower.canExport (args.map Prod.fst)))
    (done : Valid (args.map Prod.fst) b)
    (pass : leave a b args p.output target fields = .ok g)
    (back : Return.Returned a b g args (Cross p args fields)) :
    Covers f g := by
  have need := needs replayed aligned
  simp only [Op.exactHandoff,←ResultPorts.owners_eq] at fit
  rw [fit] at need
  have rest := (enter_mixed entered).1
  rw [rest] at pass back
  by_cases yes : Cross p args fields
  case neg =>
    have localFrame := (back.isolated yes).1
    exact .same localFrame.env (by rw [localFrame.heap]) (by rw [localFrame.heap]) localFrame.tasks
  have hand := back.shared yes
  have bound : Within {f with stack := a.stack} := ⟨inside.names,inside.data,inside.epochs⟩
  have names := (writeback bound send done pass).1
  constructor
  · intro s invisible
    have prior : ¬ (Return.Handed f args s ∨ f.heap.data s = none) := by
      intro must
      obtain ⟨i,atI,_⟩ := hand.unique s invisible.1 must
      exact invisible.2 i atI
    obtain ⟨old,live⟩ := not_or.mp prior
    refine ⟨Option.isSome_iff_ne_none.mpr live,?_⟩
    intro i atI
    have unchanged := names.binding (retained (x := i) need old atI)
    exact invisible.2 i (unchanged.trans atI)
  · intro before
    have input := (enter_mixed entered).2
    have start : Tasks child := before.same (by simp [input.heap,yes]) (by simp [input.pending,yes])
    exact (tasks start).same (by rw [hand.heap]) hand.tasks
  intro _ live
  have old := safeRoot permit valid (Access.root_present entered yes)
  exact ⟨(hand.kept 0 live old).1.symm,hand.stable 0 live old⟩

private theorem guarded {op} (valid : Valid ms f)
    (base : f.env 0 = some 0) (ok : Lower.respects [] [0] op) : Guarded f op := by
  cases op <;> try exact True.intro
  case mem i _ =>
    cases i <;> try exact True.intro
    all_goals
      simp [Lower.respects] at ok
      intro name
      exact ok.2 (valid.unique Access.zero base name).symm

def ChildTasks (code : CheckedProcedures) (n d : Nat) : Prop :=
  ∀ ⦃p a b⦄, Access.Verified code n d p a → executeCode code.items d p.code a = .ok b →
    Tasks a → Tasks b

theorem route_covers {code : CheckedProcedures} {n d op start}
    {u v : Replay.Cursor} {ys} (children : ChildTasks code n (d+1))
    (bound : Tracked start f) (valid : Valid ms f)
    (allowed : Lower.respects ms [] op) (fit : op.exactHandoff)
    (r : Route code.items d (Access.Verified code n (d+1)) f op)
    (ok : step code.items d f op = .ok g)
    (align : ∀ t args target fields slots, op = .invoke t args target fields slots →
      Aligned f u op.effects)
    (replay : Replay.run u op.effects = some (v,ys)) :
    Covers f g (f.env 0 = some 0 ∧ Lower.respects [] [0] op) := by
  unfold step at ok
  cases r with
  | basic plain =>
    exact (basic bound plain ok).store.restrict (fun h => guarded valid h.1 h.2)
  | refused err reject => rw [reject] at ok; contradiction
  | partialApp name args caller popped save =>
    rw [save] at ok
    cases ok
    obtain ⟨_,_,_,split,one,_⟩ := popped
    rw [popArgs_shape split] at one
    rw [pop_shape one]
    exact .same rfl rfl rfl rfl
  | apply pick room read plain called proof handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    have saved := (handoff done g ran res).2
    exact .same saved.env (by rw [saved.heap]) (by rw [saved.heap]) saved.tasks
  | invoke pick room modes entry mix called proof handoff =>
    rw [called] at ok
    obtain ⟨done,ran,ret⟩ := bind_ok ok
    obtain ⟨_,pass,rfl,out⟩ := handoff done g ran ret
    obtain ⟨send,hv⟩ := child_returns proof ran
    rw [←modes] at send hv
    have preserve := children proof ran
    have h := invoke_covers bound.toWithin valid (permit allowed) fit (align _ _ _ _ _ rfl)
      replay entry preserve send hv pass out
    exact ⟨h.hidden,h.jobs,fun _ => h.root trivial⟩

end Accord.Run.Entry
