import Accord.Proof.ActiveRelay
import Accord.Proof.ActiveScalars

/-! 调用结束后，只传播实际归还的形参和最后写入的整数。
    返回列和写回列共用调用者的变量空间。 -/
namespace Accord.Active
open Run Run.Entry FrameInputs

local instance : LawfulBEq Passing where
  rfl := by intro m; cases m <;> rfl
  eq_of_beq := by intro m n hit; cases m <;> cases n <;> first | rfl | contradiction

variable {a b f g : Frame} {table : Table} {p : Procedure} {c : Case}
    {args : List Input.Arg} {i x : Nat} {keys : List Nat} {facts : Facts} {s : State}

/-- 同一个可能出口的空列和标签。 -/
def Represents (f : Frame) (c : Case) := Knows f c.facts ∧ f.vacant ⊆ c.holes

def Reply (table : Table) (p : Procedure) (b : Frame) :=
  ∃ c ∈ table.repliesFor p.name, Knows b c.facts ∧
    ∀ i, p.modes[i]? = some .owned → i+1 ∈ b.vacant → i+1 ∈ c.holes

theorem summarized (known : Represents b c)
    (used : summarize p c ∈ table.repliesFor p.name) : Reply table p b := by
  refine ⟨_,used,?_,?_⟩
  · simp only [summarize]
    split
    · simp [Knows]
    exact fun _ _ hit => known.1 (List.mem_filter.mp hit).1
  intro i pos gap
  have mem : i+1 ∈ c.holes.filter (fun j => j != 0 && p.modes[j-1]? == some .owned) := by
    simp [known.2 gap,pos]
  simp only [summarize]
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at mem; contradiction
  exact mem

private theorem hole_at (hit : args[i]? = some (.owned,x)) (first : Nat)
    (gap : i + first ∈ c.holes) :
    x ∈ (updateFields c.holes c.facts keys first args).holes := by
  induction args generalizing first i with
  | nil => simp at hit
  | cons head tail ih =>
    obtain ⟨m,y⟩ := head
    cases i with
    | zero =>
      simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      rw [Nat.zero_add] at gap
      simp (config := {ground := true}) [updateFields,gap]
    | succ i =>
      rw [show i+1+first = i+(first+1) by omega] at gap
      have after := ih (by simpa using hit) (first+1) gap
      rw [updateFields]
      repeat' first | split | (simp [after]; done)

private theorem fact_at {v : Int} (first : Nat)
    (hit : (x,v) ∈ (updateFields c.holes c.facts keys first args).facts) :
    x ∉ keys ∧ ∃ i, args[i]? = some (.update,x) ∧ c.facts.lookup (i+first) = some v ∧
      ∀ j, i < j → args[j]? ≠ some (.update,x) := by
  induction args generalizing first with
  | nil => simp [updateFields] at hit
  | cons head tail ih =>
    obtain ⟨m,y⟩ := head
    suffices (m = .update ∧ y = x ∧ x ∉ keys ∧ x ∉ updates tail ∧ c.facts.lookup first = some v) ∨
        (x,v) ∈ (updateFields c.holes c.facts keys (first+1) tail).facts by
      rcases this with ⟨rfl,rfl,safe,last,val⟩|later
      · refine ⟨safe,0,rfl,by simpa using val,?_⟩
        rintro (_|j) lt pos
        · omega
        have mem : (.update,y) ∈ tail := List.mem_of_getElem? (by simpa using pos : tail[j]? = _)
        exact last (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      obtain ⟨safe,i,pos,val,last⟩ := ih (first+1) later
      refine ⟨safe,i+1,by simpa,?_,?_⟩
      · rw [show i+1+first = i+(first+1) by omega]; exact val
      rintro (_|j) lt taken
      · omega
      exact last j (by omega) (by simpa using taken)
    rw [updateFields] at hit
    split at hit
    · rename_i test
      simp at test
      split at hit
      · rename_i val
        rcases List.mem_cons.mp hit with eq|later
        · cases eq; exact .inl ⟨test.1.1,rfl,test.1.2,test.2,val⟩
        exact .inr later
      exact .inr hit
    split at hit <;> exact .inr hit

theorem adjusted (path : ArgTrace a b args args.length f)
    (bound : ∀ x, (.owned,x) ∈ args → a.vacant.count x ≤ 1)
    (known : Knows b c.facts)
    (cover : ∀ i x, args[i]? = some (.owned,x) → i+1 ∈ b.vacant → i+1 ∈ c.holes)
    {fields} (other : Changes f g (columns fields) (ResultPorts.owners fields)) :
    let part := updateFields c.holes c.facts (columns fields) 1 args
    Knows g part.facts ∧ f.vacant ⊆ (a.vacant.filter fun x => !(touchedOwner args x)) ++ part.holes := by
  constructor
  · intro x v hit
    obtain ⟨safe,i,pos,val,last⟩ := fact_at (c := c) (args := args) (keys := columns fields) 1 hit
    rw [other.stable safe,path.final pos last (List.getElem?_eq_some_iff.mp pos).choose]
    exact known.lookup val
  intro x mem
  by_cases sent : WrittenHole b args x
  · obtain ⟨i,hit,gap⟩ := sent
    exact List.mem_append_right _ (hole_at hit 1 (cover i x hit gap))
  apply List.mem_append_left
  refine List.mem_filter.mpr ⟨(path.source mem).resolve_right sent,?_⟩
  simp [touchedOwner]
  by_cases owns : (.owned,x) ∈ args
  case neg => exact .inl owns
  apply Or.inr
  apply Classical.byContradiction
  intro unique
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp owns
  have h := (path.counts unique sent).2 i (List.getElem?_eq_some_iff.mp pos).choose pos
  have := bound x owns
  have := List.count_pos_iff.mpr mem
  omega

end Accord.Active
