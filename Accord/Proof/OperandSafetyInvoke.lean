import Accord.Proof.OperandSafetyFacts

/-! 在真实直接调用处核对实参。只有单个普通返回值才会在返回时压入调用者的值栈。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a : Frame}
    {tk : Token} {args : List Input.Arg} {target : Option Nat}
    {outputs : Option (List (Nat × Ty))} {slots : List Nat}

theorem direct {caller child : Frame} {p : Procedure} {cross}
    (fit : Matches ps t s a) (good : ValidSite ps t s (.invoke tk args target outputs slots))
    (pick : ps.find? (·.name == tk.text) = some p)
    (entered : enter a args cross = .ok (caller,child)) (label : String) :
    Incoming ps t p (stamp child label) := by
  intro i m param v hit
  obtain ⟨ne,ok⟩ := good (Array.mem_of_find?_eq_some pick) param
  have name := Array.find?_some pick
  simp only [beq_iff_eq] at name
  have sent_eq : sent s args i = m := by simpa [supports,supportsAt,name] using ok
  cases i with
  | zero => exact False.elim (ne sent_eq.symm)
  | succ j =>
    simp only [sent,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at sent_eq
    split at sent_eq
    · rename_i x arg
      change child.vars[j+1]? = some v at hit
      rw [supplied entered arg] at hit
      cases stk : s.stack[(args.drop (j+1)).countP (·.1 == .value)]? with
      | none => rw [stk] at sent_eq; exact False.elim (ne sent_eq.symm)
      | some mark =>
        rw [stk] at sent_eq
        change mark = m at sent_eq
        subst mark
        obtain ⟨w,eq,h⟩ := fit.stack stk ne
        rw [hit] at eq
        cases eq
        exact h
    exact False.elim (ne sent_eq.symm)

theorem invoke_stack {g : Frame} {d} {sub : ChildProof}
    (offer : Offers ps t d sub) (raw : Raw ps t a) (fit : Matches ps t s a)
    (good : ValidSite ps t s (.invoke tk args target outputs slots))
    (r : Route ps d sub a (.invoke tk args target outputs slots))
    (ok : step ps d a (.invoke tk args target outputs slots) = .ok g) :
    Stack ps t (push ps t s (.invoke tk args target outputs slots)) g.stack := by
  unfold step at ok
  cases r with
  | basic plain => contradiction
  | refused _ reject => rw [reject] at ok; contradiction
  | @invoke _ _ _ _ _ p caller child picked _ _ entered _ call checked handoff =>
    rw [call] at ok
    obtain ⟨done,ran,out⟩ := bind_ok ok
    obtain ⟨landed,back,rfl,_⟩ := handoff _ _ ran out
    simp only [push,returned,pick,picked]
    split
    · rename_i known
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at known
      obtain ⟨rfl,empty⟩ := known
      rw [empty] at back
      have input := direct fit good picked entered s!"Call {p.name}"
      obtain ⟨v,hv,good⟩ := (offer checked input (.direct entered _) (raw.direct entered _) ran).result
      obtain ⟨vs,stk⟩ := leaves_value back hv
      exact singleton (f := landed) fun _ => ⟨v,vs,stk,good⟩
    exact singleton (f := landed) (fun ne => False.elim (ne rfl))

end Accord.Run.Entry.Operand.Call
