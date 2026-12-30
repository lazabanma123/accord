import Accord.Proof.ActiveScalars

/-! 普通参数与闭包参数从真实实参表进入子帧。堆参数和写回参数不占用值栈。
    相同位置关系适用于标量、记录与函数值。 -/
namespace Accord.Run.Entry.Operand
open Physical Input

private abbrev Cursor := List Value × Frame × List Site × Std.Legacy.Range

private structure Binding (i : Nat) (m : Passing) (a b : Cursor) : Prop where
  kept : ∀ j, j ≤ i → b.2.1.vars[j]? = a.2.1.vars[j]?
  passed : m = .value → ∃ v, a.1 = v :: b.1 ∧ b.2.1.vars[i+1]? = some v
  skipped : m ≠ .value → b.1 = a.1

-- 下一项普通实参的位置由后面尚未绑定的普通参数个数决定。
private theorem fill {args : List Arg} {i stop : Nat} {z u : Cursor}
    {step : Arg → Cursor → Check (ForInStep Cursor)} {f : Frame}
    (fit : i + args.length = stop) (pos : z.2.2.2 = [i:stop])
    (stack : ∃ tail, f.stack = z.1.reverse ++ tail)
    (len : z.1.length = args.countP (·.1 == .value)) (done : forIn args z step = .ok u)
    (each : ∀ m x (a : Cursor) j, a.2.2.2 = [j:stop] → j < stop →
      ∀ t, step (m,x) a = .ok t → ∃ b, t = .yield b ∧ b.2.2.2 = [j+1:stop] ∧ Binding j m a b) :
    (∀ j, j ≤ i → u.2.1.vars[j]? = z.2.1.vars[j]?) ∧
    ∀ j x, args[j]? = some (.value,x) →
      u.2.1.vars[i+j+1]? = f.stack[(args.drop (j+1)).countP (·.1 == .value)]? := by
  induction args generalizing z i with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    exact ⟨fun _ _ => rfl, by simp⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    rw [List.length_cons] at fit
    rw [List.forIn_cons] at done
    obtain ⟨t,one,rest⟩ := bind_ok done
    obtain ⟨b,rfl,next,copied⟩ := each m x z i pos (by omega) _ one
    rw [List.countP_cons] at len
    have tail : b.1.length = xs.countP (·.1 == .value) ∧ ∃ ys, f.stack = b.1.reverse ++ ys := by
      by_cases mode : m = .value
      · subst m
        obtain ⟨v,eq,_⟩ := copied.passed rfl
        obtain ⟨ys,h⟩ := stack
        exact ⟨by rw [eq,List.length_cons] at len; exact Nat.succ.inj len, v :: ys, by simp [h,eq]⟩
      rw [copied.skipped mode]
      exact ⟨by cases m <;> first | contradiction | exact len, stack⟩
    obtain ⟨kept,later⟩ := ih (by omega) next tail.2 tail.1 rest
    refine ⟨fun j le => (kept j (by omega)).trans (copied.kept j le),?_⟩
    rintro (_|j) y hit
    · cases hit
      obtain ⟨v,eq,saved⟩ := copied.passed rfl
      obtain ⟨ys,h⟩ := stack
      rw [Nat.add_zero,kept _ (by omega),saved,h,eq,List.reverse_cons,List.append_assoc,
        List.drop_succ_cons,List.drop_zero,←tail.1,List.getElem?_append_right (by simp)]
      simp
    rw [show i + (j+1) = i+1+j by omega]
    exact later j y hit

theorem supplied {f a b : Frame} {args : List Arg} {cross i x}
    (entered : enter f args cross = .ok (a,b)) (hit : args[i]? = some (.value,x)) :
    b.vars[i+1]? = f.stack[(args.drop (i+1)).countP (·.1 == .value)]? := by
  unfold enter at entered
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := bind_ok entered
  obtain ⟨stk,len⟩ := Active.stack_order pop
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨r,fold,eq⟩ := bind_ok more
    cases eq
    conv => lhs; rw [←Nat.zero_add i]
    refine (fill (i := 0) (stop := args.length) (by simp) rfl ⟨_,stk⟩ len fold ?_).2 i x hit
    rintro m y a j pos lt t ok
    dsimp only at ok
    have go : Std.Stream.next? a.2.2.2 = some (j,[j+1:args.length]) := by
      rw [pos]
      change (if j < args.length then _ else _) = _
      rw [ite_eq_left lt]
    simp only [go] at ok
    clear fold more entered
    repeat' first | contradiction | split at ok
    all_goals
      cases ok
      refine ⟨_,rfl,rfl,?_⟩
      constructor
      · intro k le; first | rfl | simp [Std.HashMap.getElem?_insert,show j+1 ≠ k by omega]
      · intro eq; subst m; first | contradiction | simp_all
      intro ne
      first | rfl | (cases m <;> contradiction)

private abbrev Spread := Frame × Std.Legacy.Range

private theorem fillSpread {vs : List Value} {k : Value → Spread → Check (ForInStep Spread)}
    {s u : Spread} {i n : Nat} (len : i + vs.length = n) (atI : s.2 = [i:n])
    (done : forIn vs s k = .ok u)
    (one : ∀ v (z : Spread) j, z.2 = [j:n] → j < n →
      k v z = .ok (.yield ({z.1 with vars := z.1.vars.insert (j+1) v},[j+1:n]))) :
    (∀ j, j ≤ i → u.1.vars[j]? = s.1.vars[j]?) ∧
    ∀ j v, vs[j]? = some v → u.1.vars[i+j+1]? = some v := by
  induction vs generalizing s i with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    exact ⟨fun _ _ => rfl, by simp⟩
  | cons v vs ih =>
    rw [List.length_cons] at len
    rw [List.forIn_cons,one v s i atI (by omega)] at done
    obtain ⟨kept,later⟩ := ih (s := ({s.1 with vars := s.1.vars.insert (i+1) v},[i+1:n]))
      (i := i+1) (by omega) rfl done
    constructor
    · intro j le
      rw [kept j (by omega)]
      simp [Std.HashMap.getElem?_insert,show i+1 ≠ j by omega]
    rintro (_|j) x hit
    · cases hit
      rw [Nat.add_zero,kept _ (by omega)]
      exact Std.HashMap.getElem?_insert_self
    rw [show i + (j+1) = i+1+j by omega]
    exact later j x hit

theorem spread_value {a b : Frame} {args : List Value} {ix i v}
    (entered : Route.spread a args args.length = .ok (b,ix)) (hit : args[i]? = some v) :
    b.vars[i+1]? = some v := by
  unfold Route.spread at entered
  rw [←Nat.zero_add i]
  refine (fillSpread (i := 0) (n := args.length) (by simp) rfl entered ?_).2 i v hit
  intro x z j pos lt
  have next : Std.Stream.next? z.2 = some (j,[j+1:args.length]) := by
    rw [pos]; change (if j < args.length then _ else _) = _
    rw [ite_eq_left lt]
  simp only [next]
  rfl

end Accord.Run.Entry.Operand
