import Accord.Proof.ReturnClaims

/-! 对 leave 的形参、返回列两个真实循环分别证明可以完成。
    形参按下标找值，返回列按类型顺序取出，不要求源和目标编号相同。 -/
namespace Accord.Run.Entry
open ExitPorts

namespace Transfer

abbrev Args := Frame × List Nat × List Nat × List Nat × Std.Legacy.Range
abbrev Cols := Frame × List Nat × List Nat × ReturnCheck.Fields

private theorem ok_then {α β} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

variable {b : Frame} {args : List Input.Arg}

theorem assign (P : List Input.Arg → Nat → Args → Prop) {xs : List Input.Arg} {k : Input.Arg → Args → Check (ForInStep Args)}
    {start : Nat} {p : Args} (len : start + xs.length = args.length)
    (idx : p.2.2.2.2 = [start:args.length]) (suffix : args.drop start = xs)
    (initial : P xs start p)
    (one : ∀ m x ys (u : Args) j tail, Std.Stream.next? u.2.2.2.2 = some (j,tail) →
      args[j]? = some (m,x) → args.drop j = (m,x)::ys → P ((m,x)::ys) j u →
      ∃ v : Args, k (m,x) u = .ok (.yield v) ∧ v.2.2.2.2 = tail ∧
        P ys (j+1) v) :
    ∃ r : Args, forIn xs p k = .ok r ∧ P [] args.length r := by
  induction xs generalizing start p with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst start; rw [List.forIn_nil]
    exact ⟨_,rfl,initial⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    have step : Std.Stream.next? p.2.2.2.2 = some (start,[start+1:args.length]) := by
      rw [idx]; change (if start < args.length then _ else _) = _
      rw [ite_eq_left (by simp at len; omega : start < args.length)]
    have here : args[start]? = some (m,x) := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨v,ok,advance,after⟩ := one m x xs p _ _ step here suffix initial
    rw [List.forIn_cons,ok,ok_then]
    exact ih (p := v) (start := start+1) (by simp at len; omega) advance
      (by rw [←List.drop_drop,suffix]; rfl) after

theorem deliver (P : ReturnCheck.Fields → ReturnCheck.Fields → Cols → Prop)
    {xs : ReturnCheck.Fields} {p : Cols}
    {k : Nat × Ty → Cols → Check (ForInStep Cols)}
    (sub : ∀ v ∈ xs, v ∈ b.bundle.getD []) (same : ResultPorts.sameTypes xs p.2.2.2)
    (initial : P xs p.2.2.2 p)
    (one : ∀ src ty ys (u : Cols) dst tail, Std.Stream.next? u.2.2.2 = some ((dst,ty),tail) →
      (src,ty) ∈ b.bundle.getD [] →
      P ((src,ty)::ys) ((dst,ty)::tail) u →
      ∃ v : Cols, k (src,ty) u = .ok (.yield v) ∧ v.2.2.2 = tail ∧
        P ys tail v) :
    ∃ r : Cols, forIn xs p k = .ok r ∧ P [] [] r := by
  induction xs generalizing p with
  | nil =>
    have none : p.2.2.2 = [] := by
      cases e : p.2.2.2
      · rfl
      simp [ResultPorts.sameTypes,e] at same
    rw [none] at initial
    rw [List.forIn_nil]
    exact ⟨_,rfl,initial⟩
  | cons hd xs ih =>
    obtain ⟨src,ty⟩ := hd
    cases e : p.2.2.2 with
    | nil => simp [ResultPorts.sameTypes,e] at same
    | cons field ys =>
      obtain ⟨dst,other⟩ := field
      simp only [ResultPorts.sameTypes,Ty.beq_list_iff,e,List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,eq⟩ := same
      have first : Std.Stream.next? p.2.2.2 = some ((dst,ty),ys) := by rw [e]; rfl
      rw [e] at initial
      obtain ⟨v,ok,tail,after⟩ := one src ty xs p _ _ first (sub _ (.head _)) initial
      rw [List.forIn_cons,ok,ok_then]
      rw [←tail] at after
      exact ih (p := v) (fun v mem => sub v (.tail _ mem))
        (by rw [tail,ResultPorts.sameTypes,Ty.beq_list_iff]; exact eq) after

end Transfer
end Accord.Run.Entry
