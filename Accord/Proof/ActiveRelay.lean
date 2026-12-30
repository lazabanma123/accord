import Accord.Proof.ActiveLocal

/-! 返回布局只给出类型和各列的位置。这里使用实际传递证据，
    保证改用调用方的变量名后，仍是同一行中的标量值和空列。 -/
namespace Accord.Active
open Run Run.Entry FrameInputs Activation

variable {a b f g : Frame} {xs ys : Fields} {cells : List Cell} {row : Row}
    {args : List Input.Arg} {target output : Option Nat} {fields : Option Fields}

theorem rename_ready (moved : Relayed b f g xs ys) (bound : Aligned b xs cells) :
    Knows g (rename ys cells).facts ∧ g.vacant ⊆ f.vacant ++ (rename ys cells).holes := by
  induction moved generalizing cells with
  | nil =>
    cases bound
    exact ⟨by simp [Knows,rename],by simp [rename]⟩
  | @cons start mid x t y last left right step _ after ih =>
    cases bound with
    | @cons _ _ v _ vs value more =>
      obtain ⟨facts,holes⟩ := ih more
      obtain ⟨constant,gap⟩ := v
      by_cases own : t.resource
      · simp only [rename,own,↓reduceIte]
        constructor
        · split <;> exact facts
        intro i mem
        rcases List.mem_append.mp (holes mem) with before|tail
        · rcases step.empty before with old|⟨res,rfl,source⟩
          · exact List.mem_append_left _ old
          have yes : gap := value.1 res source
          simp [yes]
        exact List.mem_append_right _ (by split <;> simp [tail])
      have previous : last.vacant ⊆ start.vacant ++ (rename right vs).holes := by
        intro i mem
        rcases List.mem_append.mp (holes mem) with before|tail
        · exact List.mem_append_left _ ((step.empty before).resolve_right (fun bad => own bad.1))
        exact List.mem_append_right _ tail
      simp only [rename,own]
      cases constant with
      | none => exact ⟨facts,previous⟩
      | some n =>
        by_cases old : y ∈ columns right
        · simpa [old] using And.intro facts previous
        simp only [List.contains_iff_mem,old,↓reduceIte]
        refine ⟨?_,previous⟩
        intro k i mem
        rcases List.mem_cons.mp mem with eq|rest
        · cases eq
          exact (after.stable old).trans ((step.value own).trans (value.2 own rfl))
        exact facts rest

theorem received (ok : leave a b args output target fields = .ok g) (view : Encodes b row) :
    let saved := receive (fields.getD []) row
    Knows g saved.facts ∧ g.vacant ⊆ (returned args ++ a.vacant) ++ saved.holes := by
  obtain ⟨_,_,_,effect,start,last,sub,moved,vars,vac⟩ := leave_effects ok
  cases row with
  | none =>
    refine ⟨by simp [receive,Knows],?_⟩
    intro i hit
    rcases effect.vacant hit with old|added
    · exact List.mem_append_left _ (List.mem_append_right _ old)
    rcases List.mem_append.mp added with a|b
    · exact List.mem_append_left _ (List.mem_append_left _ a)
    exact List.mem_append_right _ b
  | some cells =>
    obtain ⟨know,holes⟩ := rename_ready moved view
    refine ⟨fun i n m => by rw [vars]; exact know m,?_⟩
    rw [vac]
    intro i hit
    rcases List.mem_append.mp (holes hit) with old|tail
    · exact List.mem_append_left _ (List.mem_append.mpr (List.mem_append.mp (sub old)).symm)
    exact List.mem_append_right _ tail

end Accord.Active
