import Accord.Proof.InputCells
import Accord.Proof.CallRoute
import Accord.IR.ReturnControl

/-! 跟踪变量、默认堆、值栈长度和待交回的字段。只有 gather
    可以替换字段列表。这里不需要标量的具体取值。 -/
namespace Accord.Run.Entry
open SHITalgebra Physical FrameInputs

def bundleAfter (f : Frame) : Op → Option ReturnCheck.Fields
  | .gather xs => some xs
  | _ => f.bundle

structure Change (f g : Frame) (op : Op) : Prop where
  vars : ∀ ⦃i⦄, i ∈ f.vars ∨ i ∈ writes op → i ∈ g.vars
  heap : ∀ b : Bool, (b → f.env 0 = some 0) → root b op → g.env 0 = some 0
  stack : g.stack.length = CallStack.height f.stack.length op
  bundle : g.bundle = bundleAfter f op
  value : g.result.isSome = ReturnControl.result f.result.isSome op

structure LocalChange (f g : Frame) (op : Op) : Prop extends Change f g op where
  store : Covers f g (Guarded f op)
  effect : Changes f g (writes op) (Activation.added f.vacant op)

variable {s : State} {a f g : Frame} {op : Op} {label : String}

theorem Change.simple (noRoot : root false op = false) (noNames : writes op = [])
    (env : g.env = f.env) (vars : g.vars = f.vars)
    (bundle : g.bundle = bundleAfter f op)
    (value : g.result.isSome = ReturnControl.result f.result.isSome op)
    (stack : g.stack.length = CallStack.height f.stack.length op) : Change f g op := by
  refine ⟨by simp [noNames,vars],?_,stack,bundle,value⟩
  rintro (_|_) h ok
  · rw [noRoot] at ok; contradiction
  rw [env]; exact h rfl

theorem LocalChange.simple (noRoot : root false op = false) (noNames : writes op = [])
    (env : g.env = f.env) (vars : g.vars = f.vars) (bundle : g.bundle = bundleAfter f op)
    (value : g.result.isSome = ReturnControl.result f.result.isSome op)
    (data : g.heap.data = f.heap.data) (epochs : g.heap.epoch = f.heap.epoch)
    (jobs : g.pending = f.pending) (vacant : g.vacant = f.vacant)
    (stack : g.stack.length = CallStack.height f.stack.length op) : LocalChange f g op :=
  ⟨Change.simple noRoot noNames env vars bundle value stack,.same env data epochs jobs,.same vars vacant⟩

theorem Cells.change (noRoot : root false op = false)
    (size : CallStack.height f.stack.length op = f.stack.length)
    (keep : bundleAfter f op = f.bundle) (ret : ReturnControl.result f.result.isSome op = f.result.isSome)
    (h : Cells f g (writes op) (Activation.added f.vacant op)) : LocalChange f g op := by
  refine ⟨⟨fun _ m => h.vars m,?_,by rw [h.stack,size],h.bundle.trans keep.symm,by rw [h.result,ret]⟩,
    h.store.restrict (fun _ => trivial),h.effect⟩
  rintro (_|_) base ok
  · rw [noRoot] at ok; contradiction
  exact h.base (base rfl)

theorem memory {i : Owner.Instr} (h : MemoryShape f g i) :
    LocalChange f g (.mem i label) := by
  refine ⟨?_,h.store,⟨by rw [h.vars]; simp,h.holes⟩⟩
  obtain ⟨vars,env,stack,bundle,value,_⟩ := h
  refine ⟨by simp [writes,vars],?_,?_,bundle,by rw [value]; rfl⟩
  · intro b base yes
    cases i with
    | create x slot n =>
      cases x <;> cases slot <;> simp [root,Lower.respects] at yes
      all_goals rw [env]; simp [put]
      all_goals exact base yes.1
    | move x y =>
      simp [root,Lower.respects] at yes
      rcases env with same|move
      · rw [same]; exact base yes.1
      rw [move]
      simp [Owner.transfer,Owner.swap,Ne.symm yes.2.1.2,Ne.symm yes.2.2.2,base yes.1]
    | free x =>
      simp [root,Lower.respects] at yes
      rcases env with same|free
      · rw [same]; exact base yes.1
      rw [free]
      simp [put,Ne.symm yes.2.2,base yes.1]
    | read | write =>
      simp only [root,Bool.and_eq_true] at yes
      rw [env]; exact base yes.1
  · cases i <;> simp only [CallStack.height] at stack ⊢ <;> first | omega | rw [stack]

private theorem create {x slot n} (h : MemoryShape f g (.create x slot n)) :
    (∀ ⦃i⦄, i ∈ f.vars ∨ i ∈ [] → i ∈ g.vars) ∧
    (x ≠ 0 → f.env 0 = some 0 → g.env 0 = some 0) ∧
    g.stack.length = f.stack.length - 1 := by
  obtain ⟨v,e,len,_⟩ := h
  refine ⟨by simp [v],?_,?_⟩
  · intro ne yes; rw [e]; simp [put,Ne.symm ne,yes]
  · exact Nat.eq_sub_of_add_eq len

theorem created {id slot n hint} (h : MemoryShape f g (.create id slot n)) :
    LocalChange f g (.fresh id hint label) ∧ LocalChange f g (.acquire id hint label) := by
  obtain ⟨v,e,t⟩ := create h
  constructor <;> refine ⟨⟨v,?_,t,h.bundle,by rw [h.result]; rfl⟩,h.store,⟨by rw [h.vars]; simp,h.holes⟩⟩
  all_goals
    intro b heap ok
    simp [root,Lower.respects] at ok
    exact e ok.2.2 (heap ok.1)

theorem duplicate {src id label hint fromLabel} (bound : Tracked a f)
    (ok : Run.duplicate f src id label fromLabel = .ok g) :
    LocalChange f g (.duplicate src id hint label fromLabel) := by
  unfold Run.duplicate at ok
  split at ok
  · rename_i mem
    cases ok
    exact ⟨.simple rfl rfl rfl rfl rfl rfl rfl,.same rfl rfl rfl rfl,
      .add rfl (by simp [Activation.added,Activation.inheritFrom,List.contains_iff_mem.mp mem]) rfl⟩
  obtain ⟨r,read,made⟩ := bind_ok ok
  obtain ⟨start,_,_,h⟩ := bound.memory_shape read trivial
  obtain ⟨_,_,_,k⟩ := start.memory_shape made trivial
  obtain ⟨v,e,t⟩ := create k
  refine ⟨⟨?_,?_,?_,k.bundle.trans h.bundle,by rw [k.result,h.result]; rfl⟩,h.store.trans k.store,
    ⟨by rw [k.vars,h.vars]; simp,?_⟩⟩
  · rw [←h.vars]; exact v
  · intro b heap pass
    simp [root,Lower.respects] at pass
    exact e pass.2.2 (by rw [h.env]; exact heap pass.1)
  · rw [t,h.stack]; rfl
  intro i mem
  have old : i ∈ r.vacant := (k.holes mem).resolve_right (by simp [Activation.moved])
  exact .inl ((h.holes old).resolve_right (by simp [Activation.moved]))

theorem released {id} (bound : Tracked a f)
    (done : (do let r ← releaseChildren f id label
                Run.memory r (.free id) label) = .ok g) :
    LocalChange f g (.mem (.free id) label) := by
  obtain ⟨r,first,ok⟩ := bind_ok done
  obtain ⟨start,ready,_⟩ := bound.children_exact first
  have h := memory (label := label) (start.memory_shape ok ready).2.2.2
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  rw [eq] at first
  split at first
  · cases first
    exact ⟨⟨fun _ m => h.vars m,h.heap,h.stack,h.bundle,h.value⟩,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩
  contradiction

end Accord.Run.Entry
