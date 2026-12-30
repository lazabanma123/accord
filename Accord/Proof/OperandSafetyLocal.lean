import Accord.Proof.OperandSafetyCapture

/-! 普通指令保留栈上的函数来源。写回范围之外的局部变量沿用旧标记，
    set 的新标记来自实际弹出的值。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a f g : Frame} {d : Nat} {op : Op}
    {ms : List Mark} {vs : List Value}

theorem Stack.tail (h : Stack ps t ms vs) : Stack ps t ms.tail vs.tail := by
  intro i m hit ne
  rw [List.getElem?_tail] at hit
  simp only [List.getElem?_tail]
  exact h hit ne

private theorem Stack.cons {m v} (h : Stack ps t ms vs) (good : Holds ps t m v) :
    Stack ps t (m::ms) (v::vs) := by
  intro i k hit ne
  cases i with
  | zero => simp at hit; subst k; exact ⟨v,rfl,good⟩
  | succ => rw [List.getElem?_cons_succ] at hit; simpa only [List.getElem?_cons_succ] using h hit ne

private theorem scalars {n} (h : Top n vs) : Stack ps t (List.replicate n .scalar) vs := by
  induction n generalizing vs with
  | zero => simp [Stack]
  | succ n ih =>
    rw [List.replicate_succ]
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases v <;> try contradiction
      exact (ih h).cons ⟨_,rfl⟩

private theorem consumed {i label} (ok : Run.memory f i label = .ok g)
    (uses : match i with | .write .. | .create .. => True | _ => False) :
    g.stack = f.stack.tail := by
  cases i <;> try contradiction
  all_goals
    simp only [Run.memory,pure_bind] at ok
    repeat' first
    | contradiction
    | (obtain ⟨⟨n,r⟩,hit,rest⟩ := bind_ok ok
       have eq : r.stack = f.stack.tail := by
         cases stk : f.stack with
         | nil => simp only [popInt,pop,stk] at hit; contradiction
         | cons v vs =>
           cases v <;> simp only [popInt,pop,stk,pure_bind] at hit <;> try contradiction
           cases hit; rfl
       clear ok
       repeat' first | contradiction | split at rest
       all_goals cases rest; exact eq)
    | (obtain ⟨_,_,rest⟩ := bind_ok ok; clear ok; revert rest; intro ok)
    | split at ok


private theorem int_tail {v} (ok : popInt f = .ok (v,g)) : g.stack = f.stack.tail := by
  cases stk : f.stack with
  | nil => simp only [popInt,pop,stk] at ok; contradiction
  | cons x xs =>
    cases x <;> simp only [popInt,pop,stk,pure_bind] at ok <;> try contradiction
    cases ok; rfl

-- 浮点运算仅在解释器成功时产生标量。操作数下面可能还保留着待调用的函数。
private theorem floating_stack {tk k} (fit : Matches ps t s f)
    (ok : step ps d f (.floating tk k) = .ok g) :
    Stack ps t (push ps t s (.floating tk k)) g.stack := by
  simp only [step,executeOp] at ok
  obtain ⟨⟨x,b⟩,input,res⟩ := bind_ok ok
  have tail := fit.stack.tail
  rw [← int_tail input] at tail
  cases k with
  | binary k =>
    obtain ⟨⟨y,z⟩,second,res⟩ := bind_ok res
    have tail2 := tail.tail
    rw [← int_tail second] at tail2
    obtain ⟨v,ran,eq⟩ := bind_ok res
    cases eq
    have scalar : ∃ j, v = .scalar j := by
      cases k <;> try contradiction
      all_goals cases ran; exact ⟨_,rfl⟩
    simp only [push,show s.stack.drop 2 = s.stack.tail.tail by
      cases s.stack with | nil => rfl | cons _ xs => cases xs <;> rfl]
    exact tail2.cons (m := .scalar) (v := v) scalar
  | toInt =>
    dsimp only at res
    split at res <;> try contradiction
    cases res
    exact tail.cons ⟨_,rfl⟩
  | _ => cases res; exact tail.cons ⟨_,rfl⟩

theorem basic_stack (tracked : Tracked a f) (raw : Raw ps t f) (fit : Matches ps t s f) (plain : ordinary op)
    (ok : step ps d f op = .ok g) : Stack ps t (push ps t s op) g.stack := by
  cases op
  case invoke | apply => contradiction
  case' mem i _ => cases i
  case floating => exact floating_stack fit ok
  all_goals try exact nil
  case field i =>
    rw [push]
    split
    · rename_i selected
      simp only [step,executeOp] at ok
      obtain ⟨⟨v,r⟩,pop,rest⟩ := bind_ok ok
      have val := (Origin.Sourced.popped raw pop).1
      cases val <;> try contradiction
      rename_i arr _ safe
      dsimp only at rest
      split at rest
      · rename_i v hit
        cases rest
        obtain ⟨k,rfl⟩ := safe (List.contains_iff_mem.mp selected) hit
        exact one (f := _) ⟨_,_,rfl⟩
      contradiction
    exact nil
  case storage =>
    simp only [step,executeOp,bind_pure] at ok
    exact scalars (storage_top ok)
  case binary tk k r =>
    have h := scalars (ps := ps) (t := t) (binary_top ok)
    simp only [push]
    split at h <;> split <;> first | contradiction | exact h
  case elements k l =>
    simp only [step,executeOp,bind_pure] at ok
    have h := buffer_top ok
    cases k <;> exact scalars h
  all_goals simp only [step,executeOp,bind_pure] at ok
  case push | available =>
    cases ok
    exact fit.stack.cons ⟨_,rfl⟩
  case get i =>
    split at ok
    · rename_i v hit
      cases ok
      apply fit.stack.cons
      cases eq : s.vars.lookup i with
      | none => trivial
      | some m =>
        obtain ⟨_,_,mem,_⟩ := List.lookup_eq_some_iff.mp eq
        exact fit.vars (by simp [mem]) hit
    contradiction
  case set =>
    cases stk : f.stack with
    | nil => simp only [pop,stk] at ok; contradiction
    | cons v vs =>
      simp only [pop,stk,pure_bind] at ok
      cases ok
      have h := fit.stack.tail
      rw [stk] at h
      exact h
  case function name n =>
    obtain ⟨⟨vs,r⟩,p,done⟩ := bind_ok ok
    cases done
    rw [push]
    split
    · rename_i enough
      exact (fit.stack.remains (s := s) (a := f) p).cons ⟨vs,rfl,fit.stack.captures (s := s) (a := f) p enough⟩
    exact nil
  case worker tk name =>
    cases ok
    rw [push]
    split
    · exact singleton (f := _) (fun _ => ⟨_,_,rfl,name,rfl,by assumption⟩)
    exact nil
  case fresh | acquire | write | create =>
    rw [consumed ok trivial]
    exact fit.stack.tail
  case read =>
    simp only [Run.memory,pure_bind] at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; exact fit.stack.cons ⟨_,rfl⟩
  case free label id =>
    obtain ⟨_,first,mem⟩ := bind_ok ok
    obtain ⟨start,ready,_⟩ := tracked.children_exact first
    rw [show g.stack = _ from (start.memory_shape mem ready).2.2.2.stack]
    obtain ⟨_,eq⟩ := releaseChildren_exact f id label
    rw [eq] at first
    split at first <;> first | contradiction | cases first; exact fit.stack

theorem post_vars {holes : List Nat} (fit : Matches ps t s f) (ok : step ps d f op = .ok g)
    (changed : Changes f g (FrameInputs.touched op) holes) :
    Locals ps t (advance ps t s op).vars g := by
  have kept : Locals ps t (s.vars.filter fun x => !(FrameInputs.touched op).contains x.1) g := by
    intro i m mem v hit
    obtain ⟨old,away⟩ := List.mem_filter.mp mem
    rw [changed.stable (by simpa using away)] at hit
    exact fit.vars old hit
  cases op <;> try exact kept
  case set i =>
    intro j m mem v hit
    rcases List.mem_cons.mp mem with eq | other
    · cases eq
      by_cases ne : s.top = .opaque
      · rw [ne]; trivial
      obtain ⟨u,us,stk,good⟩ := fit.stack.top (s := s) (f := f) rfl ne
      simp only [step,executeOp,pop,stk,pure_bind] at ok
      cases ok
      rw [Std.HashMap.getElem?_insert_self] at hit
      cases hit
      exact good
    exact kept other hit

end Accord.Run.Entry.Operand.Call
