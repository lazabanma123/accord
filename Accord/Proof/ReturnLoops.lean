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

variable {b : Frame} {output : Option Nat} {args : List Input.Arg}

theorem assign {xs : List Input.Arg} {k : Input.Arg → Args → Check (ForInStep Args)}
    {start : Nat} {p : Args} (len : start + xs.length = args.length)
    (idx : p.2.2.2.2 = [start:args.length]) (suffix : args.drop start = xs)
    (initial : Pending b (Waiting xs start b output) p.2.1 p.2.2.2.1)
    (one : ∀ m x ys (u : Args) j tail, Std.Stream.next? u.2.2.2.2 = some (j,tail) →
      args[j]? = some (m,x) → Pending b (Waiting ((m,x)::ys) j b output) u.2.1 u.2.2.2.1 →
      ∃ v : Args, k (m,x) u = .ok (.yield v) ∧ v.2.2.2.2 = tail ∧
        Pending b (Waiting ys (j+1) b output) v.2.1 v.2.2.2.1) :
    ∃ r : Args, forIn xs p k = .ok r ∧ Pending b
      (ResultPorts.owners (b.bundle.getD []) ++ output.toList) r.2.1 r.2.2.2.1 := by
  induction xs generalizing start p with
  | nil => rw [List.forIn_nil]; exact ⟨_,rfl,initial⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    have step : Std.Stream.next? p.2.2.2.2 = some (start,[start+1:args.length]) := by
      rw [idx]; change (if start < args.length then _ else _) = _
      rw [ite_eq_left (by simp at len; omega : start < args.length)]
    have here : args[start]? = some (m,x) := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨v,ok,advance,after⟩ := one m x xs p _ _ step here initial
    rw [List.forIn_cons,ok,ok_then]
    exact ih (p := v) (start := start+1) (by simp at len; omega) advance
      (by rw [←List.drop_drop,suffix]; rfl) after

theorem deliver {xs : ReturnCheck.Fields} {p : Cols}
    {k : Nat × Ty → Cols → Check (ForInStep Cols)}
    (sub : ∀ v ∈ xs, v ∈ b.bundle.getD []) (same : ResultPorts.sameTypes xs p.2.2.2)
    (initial : Pending b (ResultPorts.owners xs ++ output.toList) p.2.1 p.2.2.1)
    (one : ∀ src ty ys (u : Cols) dst tail, Std.Stream.next? u.2.2.2 = some ((dst,ty),tail) →
      (src,ty) ∈ b.bundle.getD [] →
      Pending b (ResultPorts.owners ((src,ty)::ys) ++ output.toList) u.2.1 u.2.2.1 →
      ∃ v : Cols, k (src,ty) u = .ok (.yield v) ∧ v.2.2.2 = tail ∧
        Pending b (ResultPorts.owners ys ++ output.toList) v.2.1 v.2.2.1) :
    ∃ r : Cols, forIn xs p k = .ok r ∧ Pending b output.toList r.2.1 r.2.2.1 := by
  induction xs generalizing p with
  | nil => rw [List.forIn_nil]; exact ⟨_,rfl,initial⟩
  | cons hd xs ih =>
    obtain ⟨src,ty⟩ := hd
    cases e : p.2.2.2 with
    | nil => simp [ResultPorts.sameTypes,e] at same
    | cons field ys =>
      obtain ⟨dst,other⟩ := field
      simp only [ResultPorts.sameTypes,Ty.beq_list_iff,e,List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,eq⟩ := same
      have first : Std.Stream.next? p.2.2.2 = some ((dst,ty),ys) := by rw [e]; rfl
      obtain ⟨v,ok,tail,after⟩ := one src ty xs p _ _ first (sub _ (.head _)) initial
      rw [List.forIn_cons,ok,ok_then]
      exact ih (p := v) (fun v mem => sub v (.tail _ mem))
        (by rw [tail,ResultPorts.sameTypes,Ty.beq_list_iff]; exact eq) after

end Transfer
end Accord.Run.Entry
