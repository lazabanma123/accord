import Accord.Proof.OperandSafetyFacts

/-! 对照实际弹出的闭包与实参。捕获值位于新实参之前，部分应用只在
    捕获与新增的实参都已知为标量时继续携带对应摘要。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a caller child : Frame}
    {n : Nat} {name : String} {args : List Value} {p : Procedure}

private def Scalars (args : List Value) := ∀ x ∈ args, ∃ j, x = .scalar j

/-- 摘要给的是被调闭包在调用者栈中的位置，顶端只允许零个或一个已知实参。 -/
private theorem loaded_args {m : Mark} (fit : Matches ps t s a)
    (loaded : Route.Loaded a caller n name args)
    (refers : (if n == 0 then s.top else target s n) = m) (known : m ≠ .opaque) :
    Scalars args ∧
      match m with
      | .worker => callback t ps name ∧ args.length = n
      | .closure fnName k => fnName = name ∧ args.length = k + n
      | _ => False := by
  obtain ⟨xs,rest,bound,popargs,popped,rfl⟩ := loaded
  obtain ⟨order,len⟩ := Active.stack_order popargs
  have tail : rest.stack = .closure name bound :: caller.stack := by
    unfold pop at popped
    split at popped
    · cases popped; assumption
    contradiction
  rw [tail] at order
  have inputs : s.stack[n]? = some m ∧ Scalars xs := by
    split at refers
    · rename_i zero
      simp at zero
      rw [zero, List.eq_nil_of_length_eq_zero (len.trans zero)]
      refine ⟨?_,by simp [Scalars]⟩
      unfold Row.top at refers
      cases eq : s.stack <;> simp [eq,List.headD] at refers ⊢ <;> simp_all
    unfold target at refers
    split at refers
    · rename_i shape
      obtain ⟨one,top⟩ := Bool.and_eq_true_iff.mp shape
      have eq := eq_of_beq one
      rw [eq]
      cases atOne : s.stack[1]? with
      | none => simp [atOne] at refers; exact (known refers.symm).elim
      | some value =>
        simp [atOne] at refers
        subst value
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (len.trans eq)
        obtain ⟨k,vs,hit⟩ := fit.scalar (eq_of_beq top)
        simp [order] at hit
        exact ⟨rfl,by simp [Scalars,hit.1]⟩
    exact (known refers.symm).elim
  obtain ⟨v,hit,holds⟩ := fit.stack inputs.1 known
  rw [order,List.getElem?_append_right (by simp [len])] at hit
  simp [len] at hit
  subst v
  cases m with
  | «opaque» => contradiction
  | scalar => obtain ⟨_,bad⟩ := holds; contradiction
  | worker =>
    obtain ⟨fnName,eq,cb⟩ := holds
    cases eq
    simpa using And.intro inputs.2 (And.intro cb len)
  | closure fnName k =>
    obtain ⟨vs,eq,sz,scalars⟩ := holds
    cases eq
    refine ⟨?_,rfl,by simp [sz,len]⟩
    intro v h
    rcases List.mem_append.mp h with left | right
    · exact scalars v left
    exact inputs.2 v right

/-- 直接追踪 spread 写入的值，未给出实际参数的列不能提供任意值。 -/
private theorem spread_scalar {ix} {i : Nat} {v : Value}
    (filled : Route.spread caller args args.length = .ok (child,ix)) (scalars : Scalars args)
    (hit : child.vars[i]? = some v) : ∃ j, v = .scalar j := by
  unfold Route.spread at filled
  suffices ∀ x, child.vars[i]? = some x → ∃ j, x = .scalar j from this v hit
  refine fold_ok (fun z : Frame × Std.Legacy.Range =>
    ∀ x, z.1.vars[i]? = some x → ∃ j, x = .scalar j) (by simp) filled ?_
  intro arg member f h z step
  split at step
  · cases step; exact h
  cases step
  intro x read
  simp only [ForInStep.value,Std.HashMap.getElem?_insert] at read
  split at read
  · cases read; exact scalars _ member
  exact h x read

/-- 只有调用目标的实参承诺参与当前子帧的核对。 -/
theorem indirect {tk ix} (fit : Matches ps t s a)
    (good : ValidSite ps t s (.apply tk n))
    (pick : ps.find? (·.name == name) = some p)
    (loaded : Route.Loaded a caller n name args) (arity : args.length = p.arity)
    (filled : Route.spread caller args p.arity = .ok (child,ix)) :
    Incoming ps t p child := by
  intro i m member v hit
  rw [←arity] at filled
  have use := (good (Array.mem_of_find?_eq_some pick) member).2
  have actual : p.name = name := by simpa using Array.find?_some pick
  simp only [supports] at use
  cases marker : (if n == 0 then s.top else target s n) with
  | «opaque» | scalar => rw [marker] at use; contradiction
  | worker =>
    obtain ⟨scalars,cb,_⟩ := loaded_args fit loaded marker (by decide)
    simp [callback,Accord.OperandSafety.Calls.pick,pick] at cb
    have mark := cb.2 i m member
    change m = Mark.scalar at mark
    subst m
    exact spread_scalar filled scalars hit
  | closure fnName k =>
    obtain ⟨scalars,eq,_⟩ := loaded_args fit loaded marker (by simp)
    rw [marker] at use
    simp [actual,eq] at use
    subst m
    exact spread_scalar filled scalars hit

private theorem target_one {m} (hit : target s n = m) (known : m ≠ .opaque) : n = 1 := by
  unfold target at hit
  split at hit
  · rename_i one
    exact eq_of_beq (Bool.and_eq_true_iff.mp one).1
  exact (known hit.symm).elim

private theorem target_args {m} (fit : Matches ps t s a)
    (loaded : Route.Loaded a caller n name args)
    (hit : target s n = m) (known : m ≠ .opaque) :
    Scalars args ∧
      match m with
      | .worker => callback t ps name ∧ args.length = 1
      | .closure fnName k => fnName = name ∧ args.length = k + 1
      | _ => False := by
  have one := target_one hit known
  subst n
  cases m <;> exact loaded_args fit loaded hit known

private theorem partial_stack {tk d}
    (plain : a.exec.syntaxHost = none) (fit : Matches ps t s a)
    (loaded : Route.Loaded a caller n name args)
    (save : ∀ run, executeOp ps d run a (.apply tk n) =
      .ok {caller with stack := .closure name args :: caller.stack}) :
    Stack ps t [applied ps t s n] (.closure name args :: caller.stack) := by
  apply singleton (f := {caller with stack := .closure name args :: caller.stack})
  intro known
  unfold applied at known ⊢
  cases hit : target s n with
  | «opaque» | scalar => rw [hit] at known; contradiction
  | worker =>
    obtain ⟨_,cb,sz⟩ := target_args fit loaded hit (by decide)
    unfold callback pick at cb
    split at cb
    · rename_i p found
      have lt := partial_arity plain found loaded save
      simp at cb
      omega
    contradiction
  | closure fnName k =>
    obtain ⟨scalars,eq,sz⟩ := target_args fit loaded hit (by simp)
    subst fnName
    rw [hit] at known
    cases found : pick ps name with
    | none => simp [found] at known
    | some p =>
      have lt : k+1 < p.arity := sz ▸ partial_arity plain found loaded save
      simp only [found,lt,↓reduceIte]
      exact ⟨_,_,rfl,args,rfl,sz,scalars⟩

private theorem full_stack {done g : Frame}
    (fit : Matches ps t s a)
    (found : ps.find? (·.name == name) = some p)
    (loaded : Route.Loaded a caller n name args) (arity : args.length = p.arity)
    (back : restore caller done = .ok g)
    (offer : (claim t p.name).scalar → ∃ k, done.result = some (.scalar k)) :
    Stack ps t [applied ps t s n] g.stack := by
  apply singleton (f := g)
  intro known
  suffices applied ps t s n = .scalar ∧ (claim t p.name).scalar by
    rw [this.1]
    obtain ⟨k,vs,eq⟩ := restore_scalar back (offer this.2)
    exact ⟨_,_,eq,k,rfl⟩
  unfold applied at known ⊢
  cases hit : target s n with
  | «opaque» | scalar => rw [hit] at known; contradiction
  | worker =>
    obtain ⟨_,cb,_⟩ := target_args fit loaded hit (by decide)
    simp [callback,pick,found] at cb
    exact ⟨rfl,cb.1.2⟩
  | closure fnName k =>
    obtain ⟨_,eq,sz⟩ := target_args fit loaded hit (by simp)
    subst fnName
    have full : ¬ k+1 < p.arity := by omega
    rw [hit] at known
    simp only [pick,found,full,↓reduceIte] at known ⊢
    split at known
    · rename_i yes
      exact ⟨by rw [ite_eq_left yes],yes⟩
    contradiction

/-- 部分应用保留闭包，完整应用使用实际进入的子过程证明值栈顶。 -/
theorem apply_stack {g : Frame} {tk n d} {sub : ChildProof}
    (plain : a.exec.syntaxHost = none) (offer : Offers ps t d sub) (raw : Raw ps t a) (fit : Matches ps t s a)
    (good : ValidSite ps t s (.apply tk n)) (r : Route ps d sub a (.apply tk n))
    (ok : step ps d a (.apply tk n) = .ok g) :
    Stack ps t (push ps t s (.apply tk n)) g.stack := by
  unfold step at ok
  cases r with
  | basic plain => contradiction
  | refused _ reject => rw [reject] at ok; contradiction
  | partialApp _ _ _ load save =>
    rw [save] at ok
    cases ok
    exact partial_stack plain fit load save
  | apply found _ read _ called proof _ =>
    obtain ⟨args,ix,loaded,arity,filled⟩ := read
    rw [called] at ok
    obtain ⟨done,ran,back⟩ := bind_ok ok
    have inputs := indirect fit good found loaded arity filled
    exact full_stack fit found loaded arity back (offer proof inputs (.closure filled) (raw.closure loaded filled) ran).scalar

end Accord.Run.Entry.Operand.Call
