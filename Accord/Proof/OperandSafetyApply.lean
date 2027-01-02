import Accord.Proof.OperandSafetyCapture

/-! 对照实际弹出的闭包与实参。部分应用把本次实参追加到原有环境。
    只有进入子帧时，才需要将各列与相应的形参摘要匹配。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a caller child : Frame}
    {n : Nat} {name : String} {args : List Value} {p : Procedure}

private def Scalars (args : List Value) := ∀ x ∈ args, ∃ j, x = .scalar j

private theorem loaded_args {m : Mark} (fit : Matches ps t s a)
    (loaded : Route.Loaded a caller n name args)
    (refers : target s n = m) (known : m ≠ .opaque) :
    match m with
    | .worker => callback t ps name ∧ args.length = n ∧ (n = 1 → s.top = .scalar → Scalars args)
    | .closure fnName ms => fnName = name ∧ Captured ps t (ms ++ captures s n) args
    | _ => False := by
  obtain ⟨xs,rest,bound,popargs,popped,rfl⟩ := loaded
  obtain ⟨order,len⟩ := Active.stack_order popargs
  have tail : rest.stack = .closure name bound :: caller.stack := by
    unfold pop at popped
    split at popped
    · cases popped; assumption
    contradiction
  rw [tail] at order
  have pos : s.stack[n]? = some m := by
    unfold target at refers
    cases eq : s.stack[n]? with
    | none => simp [eq] at refers; exact (known refers.symm).elim
    | some v => simp [eq] at refers; rw [refers]
  obtain ⟨v,hit,holds⟩ := fit.stack pos known
  rw [order,List.getElem?_append_right (by simp [len])] at hit
  simp [len] at hit
  subst v
  cases m with
  | «opaque» => contradiction
  | scalar => obtain ⟨_,bad⟩ := holds; contradiction
  | worker =>
    obtain ⟨fnName,eq,cb⟩ := holds
    cases eq
    refine ⟨cb,by simpa using len,?_⟩
    intro one top
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (len.trans one)
    obtain ⟨k,vs,val⟩ := fit.scalar top
    simp [order] at val
    simp [Scalars,val.1]
  | closure fnName ms =>
    obtain ⟨vs,eq,seen⟩ := holds
    cases eq
    have lt := (List.getElem?_eq_some_iff.mp pos).choose
    exact ⟨rfl,seen.append (fit.stack.captures (s := s) (a := a) popargs (Nat.le_of_lt lt))⟩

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

theorem indirect {tk ix} (raw : Raw ps t a) (fit : Matches ps t s a)
    (good : ValidSite ps t s (.apply tk n))
    (pick : ps.find? (·.name == name) = some p)
    (loaded : Route.Loaded a caller n name args) (arity : args.length = p.arity)
    (filled : Route.spread caller args p.arity = .ok (child,ix)) :
    Incoming ps t p child := by
  intro i m member v hit
  rw [←arity] at filled
  have use := (good (Array.mem_of_find?_eq_some pick) member).2
  have actual : p.name = name := by simpa using Array.find?_some pick
  have listed : PortScan.usesEmpty ps name := (Origin.Sourced.loaded raw loaded).1.checked
  simp only [supports,supportsAt,actual,listed,Bool.not_true,Bool.false_or] at use
  cases marker : target s n with
  | «opaque» | scalar => rw [marker] at use; contradiction
  | worker =>
    obtain ⟨cb,_,scalars⟩ := loaded_args fit loaded marker (by decide)
    simp [callback,Accord.OperandSafety.Calls.pick,pick] at cb
    have mark := cb.2 i m member
    change m = Mark.scalar at mark
    subst m
    simp [marker] at use
    exact spread_scalar filled (scalars use.1 use.2) hit
  | closure fnName ms =>
    obtain ⟨eq,known⟩ := loaded_args fit loaded marker (by simp)
    have sz := known.size.trans arity
    rw [marker] at use
    simp only [eq,sz,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at use
    obtain ⟨ne,val⟩ := use
    cases i with
    | zero => contradiction
    | succ j =>
      obtain ⟨k,pos,rfl⟩ := Option.map_eq_some_iff.mp val
      have lt := (List.getElem?_eq_some_iff.mp pos).choose
      have inside : j < args.length := by rw [← known.size]; exact lt
      have get := List.getElem?_eq_getElem inside
      cases Option.some.inj ((spread_column filled get).symm.trans hit)
      exact (known.entry pos get).resume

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
    obtain ⟨cb,sz,_⟩ := loaded_args fit loaded hit (by decide)
    unfold callback pick at cb
    split at cb
    · rename_i p found
      have lt := partial_arity plain found loaded save
      simp at cb
      have ne : n ≠ 1 := by omega
      simp [hit,ne] at known
    contradiction
  | closure fnName ms =>
    obtain ⟨eq,marked⟩ := loaded_args fit loaded hit (by simp)
    subst fnName
    rw [hit] at known
    cases found : pick ps name with
    | none => simp [found] at known
    | some p =>
      have lt : (ms ++ captures s n).length < p.arity := by
        rw [marked.size]
        exact partial_arity plain found loaded save
      simp only [found,lt,↓reduceIte]
      exact ⟨_,_,rfl,args,rfl,marked⟩

private theorem full_stack {done g : Frame}
    (fit : Matches ps t s a)
    (found : ps.find? (·.name == name) = some p)
    (loaded : Route.Loaded a caller n name args) (arity : args.length = p.arity)
    (back : restore caller done = .ok g)
    (offer : Delivered ps t p done) :
    Stack ps t [applied ps t s n] g.stack := by
  apply singleton (f := g)
  intro known
  obtain ⟨v,hv,holds⟩ := offer.result
  refine ⟨v,_,restore_value back hv,?_⟩
  unfold applied at known ⊢
  cases hit : target s n with
  | «opaque» | scalar => rw [hit] at known; contradiction
  | worker =>
    obtain ⟨cb,sz,_⟩ := loaded_args fit loaded hit (by decide)
    simp [callback,pick,found] at cb
    have one : n = 1 := by omega
    simp only [one,beq_self_eq_true,↓reduceIte]
    rwa [cb.1.2] at holds
  | closure fnName ms =>
    obtain ⟨eq,marked⟩ := loaded_args fit loaded hit (by simp)
    subst fnName
    simp only [pick,found,marked.size,arity,Nat.lt_irrefl,↓reduceIte]
    exact holds

-- 当前调用只消费实参与函数本身。栈中在它们下面的外层函数仍在等待。
private theorem awaiting {v : Value} {m : Mark}
    (fit : Matches ps t s a) (loaded : Route.Loaded a caller n name args)
    (top : Stack ps t [m] (v :: caller.stack)) :
    Stack ps t (m :: s.stack.drop (n+1)) (v :: caller.stack) := by
  intro i j hit ne
  cases i with
  | zero => exact top (by simpa using hit) ne
  | succ i =>
    rw [List.getElem?_cons_succ,List.getElem?_drop] at hit
    obtain ⟨xs,rest,bound,popargs,popped,rfl⟩ := loaded
    have tail : rest.stack = .closure name bound :: caller.stack := by
      unfold pop at popped
      split at popped
      · cases popped; assumption
      contradiction
    obtain ⟨order,len⟩ := Active.stack_order popargs
    have saved := fit.stack hit ne
    rw [order,tail,List.getElem?_append_right (by simp [len]; omega)] at saved
    rw [List.getElem?_cons_succ]
    simpa [len,show n+1+i-n = i+1 by omega] using saved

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
    exact awaiting fit load (partial_stack plain fit load save)
  | apply found _ read _ called proof _ =>
    obtain ⟨args,ix,loaded,arity,filled⟩ := read
    rw [called] at ok
    obtain ⟨done,ran,back⟩ := bind_ok ok
    have inputs := indirect raw fit good found loaded arity filled
    have top := full_stack fit found loaded arity back
      (offer proof inputs (.closure filled) (raw.closure loaded filled) ran)
    unfold restore at back
    obtain ⟨v,_,eq⟩ := bind_ok back
    cases eq
    exact awaiting fit loaded top

end Accord.Run.Entry.Operand.Call
