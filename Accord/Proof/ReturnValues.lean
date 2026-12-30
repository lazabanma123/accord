import Accord.Proof.InputReady
import Accord.Proof.ReturnPaths

/-! 将静态返回布局、普通返回值及写回变量接到实际的子帧出口。
    即使父过程随后归还失败，也能使用这里的结论。 -/
namespace Accord.Run.Entry
open Physical FrameInputs ReturnCheck

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure}
    {a f g : Frame} {xs : List Op} {op : Op} {s t : State}
    {layout : Option Fields}

private def ValuesPresent (f : Frame) :=
  ∀ ⦃i⦄, i ∈ columns (f.bundle.getD []) → i ∈ f.vars

private def OriginOf (f g : Frame) (xs : List Op) (layout : Option Fields) :=
  ResultPorts.compatible g.bundle layout ∨ (provided xs = false ∧ g.bundle = f.bundle)

private theorem change (h : Change f g op) (atOp : Holds s f)
    (ok : require s op) (agree : agrees layout op) (ready : ValuesPresent f) :
    ValuesPresent g ∧ OriginOf f g [op] layout := by
  have eq := h.bundle
  unfold OriginOf ValuesPresent
  rw [eq]
  cases op <;> try exact ⟨fun _ mem => h.vars (.inl (ready mem)),.inr ⟨rfl,rfl⟩⟩
  case gather fields =>
    refine ⟨?_,.inl agree⟩
    intro i mem
    have value := List.all_eq_true.mp (show (columns fields).all s.vars.contains from ok) i mem
    exact h.vars (.inl (atOp.vars (Std.HashSet.contains_iff_mem.mp value)))

private theorem follow {r : Frame} (one : OriginOf f g [op] layout)
    (tail : OriginOf g r xs layout) : OriginOf f r (op::xs) layout := by
  rcases tail with ok|⟨empty,eq⟩
  · exact .inl ok
  rcases one with ok|⟨head,name⟩
  · exact .inl (by rw [eq]; exact ok)
  refine .inr ⟨?_,eq.trans name⟩
  unfold provided at *
  rw [List.any_cons,empty]
  exact head

private theorem values_walk (w : Walk code.items d (Access.Verified code n (d+1)) a f xs g)
    (base : Holds s f) (ready : ValuesPresent f)
    (pass : block s xs = some t) (allOps : ∀ op ∈ xs, agrees layout op) :
    (∀ ⦃i⦄, i ∈ f.vars → i ∈ g.vars) ∧ ValuesPresent g ∧ OriginOf f g xs layout := by
  induction w generalizing s with
  | nil => exact ⟨fun _ h => h,ready,.inr ⟨rfl,rfl⟩⟩
  | clock _ clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock
    exact ih ⟨base.heap,fun _ m => base.vars m⟩ (fun _ m => ready m) pass allOps
  | test _ test _ ih =>
    unfold popCond at test
    obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok test
    cases eq
    rw [popInt_shape hit] at ih
    exact ih ⟨base.heap,fun _ m => base.vars m⟩ (fun _ m => ready m) pass allOps
  | one bound route ran _ ih =>
    rw [block] at pass
    split at pass
    · rename_i ok
      have step := (completed bound route ran).ifPost child_returns
      obtain ⟨now,origin⟩ := change step base ok (allOps _ (.head _)) ready
      obtain ⟨kept,done,trail⟩ := ih (step.holds base) now pass (fun _ m => allOps _ (.tail _ m))
      exact ⟨fun _ m => kept (step.vars (.inl m)),done,follow origin trail⟩
    contradiction

/-- 即使实际结束后 back 报错，这三项也能单独得到。 -/
structure Payload (out : Frame) (args : List Input.Arg) (layout : Option Fields) : Prop where
  types : ResultPorts.compatible out.bundle layout
  update : ∀ ⦃i x⦄, args[i]? = some (.update,x) → ∃ v, out.vars[i+1]? = some v
  scalar : ∀ ⦃i ty⦄, (i,ty) ∈ out.bundle.getD [] → ¬ty.resource → ∃ v, out.vars[i]? = some v

private theorem exported {done : Frame}
    (h : Access.Verified code n d p a) (initial : a.bundle = none)
    (ran : executeCode code.items d p.code a = .ok done) (viewOk : (view p).valid) :
    (∀ ⦃i⦄, i ∈ a.vars → i ∈ done.vars) ∧ ValuesPresent done ∧
      ResultPorts.compatible done.bundle (view p).layout := by
  cases n with
  | zero => rw [Access.Verified] at h; contradiction
  | succ n =>
    obtain ⟨last,ops,_,pre,walk,_,_,_,body⟩ := h.path
    rcases body with ⟨_,ok,eq,path⟩|⟨_,failed,_⟩
    case inr => rw [ran] at failed; contradiction
    rw [ran] at ok
    cases ok
    obtain ⟨_,pass⟩ := FrameInputs.complete (code.inputs _ h.member) path
    have guards : ((view p).layout.isNone || covers false false p.code) ∧
        p.code.allOps (agrees (view p).layout) := Bool.and_eq_true_iff.mp viewOk
    have clean : ValuesPresent a := by simp [ValuesPresent,initial,columns]
    obtain ⟨kept,ready,origin⟩ := values_walk walk.walk h.entry.1.initial clean pass
      (layout := (view p).layout) (pre.allOps guards.2)
    rw [eq]
    refine ⟨fun _ m => kept m,fun _ m => ready m,?_⟩
    change ResultPorts.compatible last.bundle (view p).layout
    rcases origin with ok|⟨empty,shape⟩
    · exact ok
    rw [shape,initial]
    rcases Bool.or_eq_true_iff.mp guards.1 with none|must
    · rw [Option.isNone_iff_eq_none.mp none]; rfl
    have yes := provided_of_covers path must
    rw [empty] at yes
    contradiction

theorem payload {args : List Input.Arg} {caller child done : Frame} {q : Procedure} {pre t dst slots}
    (parent : Access.Verified code (n+1) d p a)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args dst layout slots]))
    (pick : code.items.find? (·.name == t.text) = some q)
    (entry : enter f args (Cross q args layout) = .ok (caller,child))
    (proof : Access.Verified code n (d+1) q (stamp child s!"Call {q.name}"))
    (ran : executeCode code.items (d+1) q.code (stamp child s!"Call {q.name}") = .ok done) :
    Payload done args layout := by
  have seen := next.allOps (code.results _ parent.member) (.invoke t args dst layout slots) (by simp)
  obtain ⟨valid,matchCols⟩ := linked seen pick
  obtain ⟨kept,ready,cols⟩ := exported proof (Access.enter_shape entry).2.1 ran valid
  refine ⟨ReturnCheck.trans cols matchCols,?_,?_⟩
  · intro i x hit
    have atI := (enter_mixed entry).2.binding _ _ hit
    simp only [Input.Bound,Passing.heap,Bool.false_eq_true,↓reduceIte] at atI
    exact Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp (kept atI.2.2))
  · intro i ty mem scalar
    have key : i ∈ columns (done.bundle.getD []) :=
      List.mem_filterMap.mpr ⟨(i,ty),mem,by simp [scalar]⟩
    exact Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp (ready key))

end Accord.Run.Entry
