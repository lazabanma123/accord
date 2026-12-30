import Accord.Proof.OperandSafetyFacts

/-! 栈顶 n 项按实参顺序进入闭包环境。已有环境的闭包如果再被捕获，
    其内部细节可以丢弃，不把未知值解释为标量。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a rest : Frame} {n : Nat}
    {ms ns : List CaptureMark} {xs ys : List Value} {v : Value}

theorem CapturedValue.resume {k} (known : CapturedValue ps t k v) : Holds ps t k.resume v := by
  cases k <;> try exact known
  exact ⟨[],known,rfl,by simp⟩

private theorem Holds.capture {m} (known : Holds ps t m v) :
    CapturedValue ps t m.capture v := by
  cases m <;> try exact known
  rename_i fnName ms
  cases ms with
  | nil =>
    obtain ⟨vs,rfl,len,_⟩ := known
    have eq := List.eq_nil_of_length_eq_zero len.symm
    subst vs
    rfl
  | cons => trivial

theorem Captured.append (a : Captured ps t ms xs) (b : Captured ps t ns ys) :
    Captured ps t (ms ++ ns) (xs ++ ys) := by
  refine ⟨by simp [a.size,b.size],?_⟩
  intro i k v m hit
  by_cases first : i < ms.length
  · rw [List.getElem?_append_left first] at m
    rw [List.getElem?_append_left (by rwa [← a.size])] at hit
    exact a.entry m hit
  rw [List.getElem?_append_right (Nat.le_of_not_gt first),a.size] at m
  rw [List.getElem?_append_right (by rw [← a.size]; omega)] at hit
  exact b.entry m hit

theorem Stack.captures (fit : Stack ps t s.stack a.stack)
    (read : popArgs a n = .ok (xs,rest)) (enough : n ≤ s.stack.length) :
    Captured ps t (Accord.OperandSafety.Calls.captures s n) xs := by
  obtain ⟨order,len⟩ := Active.stack_order read
  have sz : (s.stack.take n).length = n := by simp [Nat.min_eq_left enough]
  refine ⟨by simp [Accord.OperandSafety.Calls.captures,len,Nat.min_eq_left enough],?_⟩
  intro i k v mark value
  have lt := List.getElem?_eq_some_iff.mp value |>.choose
  have rng : n-1-i < n := by omega
  simp only [Accord.OperandSafety.Calls.captures,List.getElem?_map,
    List.getElem?_reverse (show i < (s.stack.take n).length by omega),sz,
    List.getElem?_take,rng,↓reduceIte] at mark
  obtain ⟨m,atM,rfl⟩ := Option.map_eq_some_iff.mp mark
  by_cases unknown : m = .opaque
  · subst m; trivial
  obtain ⟨w,atW,holds⟩ := fit atM unknown
  rw [order,List.getElem?_append_left (by simp [len,rng]),
    List.getElem?_reverse' (show n-1-i+i+1 = xs.length by omega),value] at atW
  cases atW
  exact holds.capture

theorem Stack.remains (fit : Stack ps t s.stack a.stack)
    (read : popArgs a n = .ok (xs,rest)) : Stack ps t (s.stack.drop n) rest.stack := by
  obtain ⟨order,len⟩ := Active.stack_order read
  intro i k pos ne
  rw [List.getElem?_drop] at pos
  have hit := fit pos ne
  rw [order,List.getElem?_append_right (by simp [len])] at hit
  simpa [len] using hit

private abbrev Cursor := Frame × Std.Legacy.Range

private def fillArg (v : Value) (z : Cursor) : Check (ForInStep Cursor) :=
  match Std.Stream.next? z.2 with
  | none => pure (.done z)
  | some (i,tail) => pure (.yield ({z.1 with vars := z.1.vars.insert (i+1) v},tail))

private theorem fill_all {i stop : Nat} {z u : Cursor}
    (fit : i + xs.length = stop) (pos : z.2 = [i:stop])
    (done : forIn xs z fillArg = .ok u) :
    (∀ j, j ≤ i → u.1.vars[j]? = z.1.vars[j]?) ∧
    ∀ j v, xs[j]? = some v → u.1.vars[i+j+1]? = some v := by
  induction xs generalizing z i with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    exact ⟨fun _ _ => rfl,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit
    have go : Std.Stream.next? z.2 = some (i,[i+1:stop]) := by
      rw [pos]
      change (if i < stop then _ else _) = _
      rw [ite_eq_left (by omega)]
    rw [List.forIn_cons] at done
    simp only [fillArg,go,pure_bind] at done
    let a : Cursor := ({z.1 with vars := z.1.vars.insert (i+1) x},[i+1:stop])
    obtain ⟨kept,written⟩ := ih (i := i+1) (z := a) (by omega) rfl done
    constructor
    · intro j bound
      rw [kept j (by omega)]
      simp [a,Std.HashMap.getElem?_insert,show i+1 ≠ j by omega]
    intro j v hit
    cases j with
    | zero =>
      cases hit
      rw [Nat.add_zero,kept _ (by omega)]
      simp [a]
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact written _ _ hit

theorem spread_column {f g : Frame} {ix j}
    (filled : Route.spread f xs xs.length = .ok (g,ix)) (hit : xs[j]? = some v) :
    g.vars[j+1]? = some v := by
  have r := fill_all (i := 0) (stop := xs.length)
    (z := (⟨{exec := f.exec},[:xs.length]⟩ : Cursor)) (u := (g,ix)) (by simp) rfl filled
  simpa using r.2 j v hit

end Accord.Run.Entry.Operand.Call
