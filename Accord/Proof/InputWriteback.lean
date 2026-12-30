import Accord.Proof.InputLocal

/-! 按实际形参顺序描述 leave 的写回。共享形参只能归还已有的空列。
    独占形参移除旧列后可以归还新占位。标量以最后一次写入为准。 -/
namespace Accord.Run.Entry

inductive ArgTrace (a b : Frame) (args : List Input.Arg) : Nat → Frame → Prop where
  | init : f.vars = a.vars → f.vacant = a.vacant → ArgTrace a b args 0 f
  | value : ArgTrace a b args i f → args[i]? = some (.value,x) →
      g.vars = f.vars → g.vacant = f.vacant → ArgTrace a b args (i+1) g
  | set : ArgTrace a b args i f → args[i]? = some (.update,x) → b.vars[i+1]? = some v →
      g.vars = f.vars.insert x v → g.vacant = f.vacant → ArgTrace a b args (i+1) g
  | clear : ArgTrace a b args i f → args[i]? = some (m,x) → m.heap →
      g.vars = f.vars → g.vacant = f.vacant.erase x → ArgTrace a b args (i+1) g
  | blank : ArgTrace a b args i f → args[i]? = some (m,x) →
      (m = .owned ∧ i+1 ∈ b.vacant ∨ m = .shared ∧ x ∈ a.vacant) →
      g.vars = f.vars → g.vacant = x :: f.vacant.erase x → ArgTrace a b args (i+1) g

variable {a b f : Frame} {args : List Input.Arg} {i j x : Nat}

def WrittenHole (b : Frame) (args : List Input.Arg) (x : Nat) :=
  ∃ i, args[i]? = some (.owned,x) ∧ i+1 ∈ b.vacant

theorem ArgTrace.source (h : ArgTrace a b args j f) (gap : x ∈ f.vacant) :
    x ∈ a.vacant ∨ WrittenHole b args x := by
  induction h with
  | init _ vac => exact .inl (vac ▸ gap)
  | value _ _ _ vac ih | set _ _ _ _ vac ih => exact ih (vac ▸ gap)
  | clear _ _ _ _ vac ih => exact ih (List.mem_of_mem_erase (vac ▸ gap))
  | blank _ pos mode _ vac ih =>
    rw [vac] at gap
    rcases List.mem_cons.mp gap with rfl|old
    · rcases mode with ⟨rfl,hole⟩|⟨_,old⟩
      · exact .inr ⟨_,pos,hole⟩
      exact .inl old
    exact ih (List.mem_of_mem_erase old)

/-- 对没有共享别名且未写回占位的独占实参，原先的占位只被移除，不会重新出现。 -/
theorem ArgTrace.counts (h : ArgTrace a b args j f) (distinct : (.shared,x) ∉ args)
    (clean : ¬ WrittenHole b args x) :
    f.vacant.count x ≤ a.vacant.count x ∧
    ∀ i < j, args[i]? = some (.owned,x) → f.vacant.count x ≤ a.vacant.count x - 1 := by
  induction h with
  | init _ vac => simp [vac]
  | @value j _ _ _ _ pos _ vac ih | @set j _ _ _ _ _ pos _ _ vac ih =>
    rw [vac]
    refine ⟨ih.1,?_⟩
    intro i lt hit
    apply ih.2 i _ hit
    by_cases e : i = j
    · subst i; rw [pos] at hit; cases hit
    omega
  | @clear j f m y g prev pos heap _ vac ih =>
    rw [vac]
    have weak : (f.vacant.erase y).count x ≤ f.vacant.count x := by
      by_cases ne : x = y
      · rw [ne,List.count_erase_self]; omega
      simp [List.count_erase_of_ne ne]
    refine ⟨Nat.le_trans weak ih.1,?_⟩
    intro i lt hit
    by_cases e : i = j
    · subst i
      rw [pos] at hit
      cases hit
      rw [List.count_erase_self]
      exact Nat.sub_le_sub_right ih.1 1
    exact Nat.le_trans weak (ih.2 i (by omega) hit)
  | @blank j f m y g prev pos mode _ vac ih =>
    have ne : x ≠ y := by
      rintro rfl
      rcases mode with ⟨rfl,gap⟩|⟨rfl,_⟩
      · exact clean ⟨_,pos,gap⟩
      exact distinct (List.mem_of_getElem? pos)
    rw [vac,List.count_cons_of_ne (Ne.symm ne),List.count_erase_of_ne ne]
    refine ⟨ih.1,?_⟩
    intro i lt hit
    by_cases e : i = j
    · subst i; rw [pos] at hit; cases hit; contradiction
    exact ih.2 i (by omega) hit

theorem ArgTrace.final (h : ArgTrace a b args j f) (pos : args[i]? = some (.update,x))
    (last : ∀ k, i < k → args[k]? ≠ some (.update,x)) (lt : i < j) :
    f.vars[x]? = b.vars[i+1]? := by
  induction h with
  | init => omega
  | @value j _ _ _ _ hit vars _ ih
  | @clear j _ _ _ _ _ hit _ vars _ ih
  | @blank j _ _ _ _ _ hit _ vars _ ih =>
    rw [vars]
    apply ih
    by_cases eq : i = j
    · subst i; rw [hit] at pos; cases pos <;> simp_all [Passing.heap]
    omega
  | @set j _ y v _ _ hit known vars _ ih =>
    rw [vars]
    by_cases eq : i = j
    · subst i; rw [hit] at pos; cases pos; simp [known]
    have ne : y ≠ x := by rintro rfl; exact last j (by omega) hit
    simp [Std.HashMap.getElem?_insert,ne,ih (by omega)]

end Accord.Run.Entry
