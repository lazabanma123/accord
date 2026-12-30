import Accord.Proof.ActiveFacts

/-! 对照解释器真实的 popArgs 和 enter。只使用对应参数的实值，
    标量按压栈顺序传入，资源列不占普通值栈的位置。 -/
namespace Accord.Active
open Run Run.Physical Run.Input

variable {f g : Frame} {args : Args} {facts : Facts} {pushed : List Source}

private theorem popList {xs : List Nat} {z u : Frame × List Value}
    (done : forIn xs z (fun _ x => do
      let item ← pop x.1
      pure (ForInStep.yield (item.2,item.1::x.2))) = (.ok u : Check (Frame × List Value))) :
    z.2.reverse ++ z.1.stack = u.2.reverse ++ u.1.stack ∧
      u.2.length = z.2.length + xs.length := by
  induction xs generalizing z with
  | nil => rw [List.forIn_nil] at done; cases done; simp
  | cons hd xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨t,one,rest⟩ := bind_ok done
    obtain ⟨⟨v,r⟩,hit,save⟩ := bind_ok one
    cases save
    have next := ih (z := (r,v::z.2)) rest
    have first : z.1.stack = v::r.stack := by
      unfold pop at hit
      split at hit
      · cases hit; assumption
      contradiction
    simp [first,List.reverse_cons] at next ⊢
    exact ⟨next.1,by omega⟩

theorem stack_order {vs k} (ok : popArgs f k = .ok (vs,g)) :
    f.stack = vs.reverse ++ g.stack ∧ vs.length = k := by
  simp only [popArgs,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨⟨u,xs⟩,fold,rest⟩ := bind_ok ok
  cases rest
  simpa [Std.Legacy.Range.size] using popList fold

theorem Knows.lookup {i n} (known : Knows f facts) (hit : facts.lookup i = some n) :
    f.vars[i]? = some (.scalar n) := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact known (by simp [eq])

theorem stack_value {i n} (known : Knows f facts) (read : Reads f pushed)
    (hit : stackValue facts pushed i = some n) : f.stack[i]? = some (.scalar n) := by
  unfold stackValue at hit
  split at hit
  · rename_i k eq
    exact (read eq).trans (known.lookup hit)
  · rename_i m eq
    cases hit
    exact read eq
  contradiction
private abbrev Cursor := List Value × Frame × List Site × Std.Legacy.Range

private structure Copied (f : Frame) (i : Nat) (m : Passing) (x : Nat) (a b : Cursor) : Prop where
  kept : ∀ j : Nat, j ≤ i → b.2.1.vars[j]? = a.2.1.vars[j]?
  saved : m = .update → b.2.1.vars[i+1]? = f.vars[x]?
  passed : m = .value → ∃ v vs, a.1 = v :: vs ∧ b.1 = vs ∧ b.2.1.vars[i+1]? = some v
  same : m ≠ .value → b.1 = a.1

private theorem transfer {m x i} {a b : Cursor}
    (known : Knows f facts) (read : Reads f pushed) (saved : Copied f i m x a b)
    (stack : ∃ tail, f.stack = a.1.reverse ++ tail) :
    (∃ tail, f.stack = b.1.reverse ++ tail) ∧
    b.1.length = (if m == .value then a.1.length - 1 else a.1.length) ∧
    ∀ n, scalar facts pushed a.1.length m x = some n → b.2.1.vars[i+1]? = some (.scalar n) := by
  obtain ⟨rest,eq⟩ := stack
  by_cases mode : m = .value
  · subst m
    obtain ⟨v,vs,one,left,var⟩ := saved.passed rfl
    simp only [one,List.reverse_cons,List.append_assoc,List.singleton_append] at eq
    refine ⟨⟨v::rest,by rw [left,eq]⟩,by simp [one,left]; rfl,?_⟩
    intro n hit
    have get := stack_value known read (i := a.1.length-1) hit
    rw [eq,one] at get
    simp only [List.length_cons,Nat.add_sub_cancel] at get
    rw [List.getElem?_append_right (by simp)] at get
    simpa [var] using get
  rw [saved.same mode]
  refine ⟨⟨rest,eq⟩,by cases m <;> first | contradiction | rfl,?_⟩
  intro n hit
  cases m <;> try contradiction
  exact (saved.saved rfl).trans (known.lookup hit)

private theorem fill {i stop : Nat} {z u : Cursor} {step : Arg → Cursor → Check (ForInStep Cursor)}
    (known : Knows f facts) (read : Reads f pushed)
    (fit : i + args.length = stop) (pos : z.2.2.2 = [i:stop])
    (stack : ∃ tail, f.stack = z.1.reverse ++ tail) (done : forIn args z step = .ok u)
    (each : ∀ m x (a : Cursor) j, a.2.2.2 = [j:stop] → j < stop →
      ∀ t, step (m,x) a = .ok t → ∃ b, t = .yield b ∧ b.2.2.2 = [j+1:stop] ∧ Copied f j m x a b) :
    (∀ j : Nat, j ≤ i → u.2.1.vars[j]? = z.2.1.vars[j]?) ∧
    Knows u.2.1 (values facts pushed (i+1) z.1.length args) := by
  induction args generalizing z i with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    exact ⟨fun _ _ => rfl,by simp [values,Knows]⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    rw [List.length_cons] at fit
    rw [List.forIn_cons] at done
    obtain ⟨t,one,rest⟩ := bind_ok done
    obtain ⟨b,rfl,next,copied⟩ := each m x z i pos (by omega) _ one
    obtain ⟨top,len,put⟩ := transfer known read copied stack
    obtain ⟨kept,later⟩ := ih (by omega) next top rest
    refine ⟨fun j le => (kept j (by omega)).trans (copied.kept j le),?_⟩
    rw [len] at later
    rw [values]
    split
    · exact later
    rename_i n mem
    intro j v hit
    rcases List.mem_cons.mp hit with eq | h
    · cases eq; exact (kept (i+1) (Nat.le_refl _)).trans (put n mem)
    exact later h

theorem enter_values {a b cross} (known : Knows f facts) (read : Reads f pushed)
    (entered : enter f args cross = .ok (a,b)) :
    Knows b (values facts pushed 1 (args.countP (·.1 == .value)) args) := by
  unfold enter at entered
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := bind_ok entered
  obtain ⟨stk,len⟩ := stack_order pop
  rw [←len]
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨r,fold,eq⟩ := bind_ok more
    cases eq
    refine (fill known read (i := 0) (stop := args.length) (by simp) rfl ⟨_,stk⟩ fold ?_).2
    rintro m x a j pos lt t hit
    dsimp only at hit
    have go : Std.Stream.next? a.2.2.2 = some (j,[j+1:args.length]) := by
      rw [pos]
      change (if j < args.length then _ else _) = _
      rw [ite_eq_left lt]
    simp only [go] at hit
    clear fold more entered
    repeat' first | contradiction | split at hit
    all_goals
      cases hit
      refine ⟨_,rfl,rfl,?_⟩
      constructor
      · intro k le; first | rfl | simp [Std.HashMap.getElem?_insert,show j+1 ≠ k by omega]
      · intro eq; subst m; first | contradiction | simp_all
      · intro eq; subst m; first | contradiction | (simp_all; exact ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩)
      intro ne
      first | rfl | (cases m <;> contradiction)

end Accord.Active
