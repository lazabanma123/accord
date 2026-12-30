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

-- 没有精确返回行时，每个实际新增的占位仍须来自资源字段。
private theorem any_row (moved : Relayed b f g xs ys) :
    g.vacant ⊆ f.vacant ++ ResultPorts.owners ys := by
  induction moved with
  | nil => exact fun _ m => List.mem_append_left _ m
  | @cons _ mid _ x t y tail more one _ _ ih =>
    intro i hit
    rcases List.mem_append.mp (ih hit) with old|later
    · rcases one.empty old with prev|⟨res,rfl,_⟩
      · exact List.mem_append_left _ prev
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,.head _,by simp [res]⟩)
    obtain ⟨v,m,h⟩ := List.mem_filterMap.mp later
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨v,.tail _ m,h⟩)

variable {table : Table} {name : String}

/-- 摘要需覆盖每个可能写回的真实位置，未用到的局部变量无需跨帧传播。 -/
def Returned (table : Table) (name : String) (n : Nat) (b : Frame) :=
  ∀ ⦃i⦄, i ∈ b.vacant → i ≤ n → (name,i) ∈ table.writebacks

private theorem written {i m x} (pos : args[i]? = some (m,x)) (how : m = .owned ∨ m = .shared)
    (first : Nat) (mem : (name,i+first) ∈ table.writebacks) :
    x ∈ writebacks table name first args := by
  induction args generalizing first i with
  | nil => simp at pos
  | cons hd args ih =>
    obtain ⟨mode,k⟩ := hd
    cases i with
    | zero =>
      simp at pos
      obtain ⟨rfl,rfl⟩ := pos
      rw [Nat.zero_add] at mem
      rcases how with rfl|rfl <;> simp (config := {ground := true}) [writebacks,mem]
    | succ i =>
      rw [show i+1+first = i+(first+1) by omega] at mem
      have yes := ih (by simpa using pos) (first+1) mem
      rw [writebacks]
      split <;> simp [yes]

theorem received (ok : leave a b args output target fields = .ok g)
    (back : Returned table name args.length b) (view : Encodes b row) :
    let saved := receive (fields.getD []) row
    Knows g saved.facts ∧
      g.vacant ⊆ (writebacks table name 1 args ++ a.vacant) ++ saved.holes := by
  obtain ⟨_,_,_,_,start,last,sub,moved,vars,vac⟩ := leave_effects ok
  have base : start.vacant ⊆ writebacks table name 1 args ++ a.vacant := by
    intro x v
    rcases sub v with old|⟨j,m,pos,how,gap⟩
    · exact List.mem_append_right _ old
    exact List.mem_append_left _ (written pos how 1 (back gap (List.getElem?_eq_some_iff.mp pos).choose))
  have more (xs : List Nat) : start.vacant ++ xs ⊆ (writebacks table name 1 args ++ a.vacant) ++ xs :=
    fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_left fun h => base h)
  rw [vac]
  cases row with
  | none =>
    exact ⟨by simp [receive,Knows],List.Subset.trans (any_row moved)
      (more _)⟩
  | some cells =>
    obtain ⟨know,holes⟩ := rename_ready moved view
    exact ⟨fun i n m => by rw [vars]; exact know m,
      List.Subset.trans holes (more _)⟩

end Accord.Active
