import Accord.Proof.AggregateSafetyShape

/-! 由实际子树移交逐步传递活动度。只在装箱、追加时检查受保护输入，
    拆箱、弹出得到的占位上界从帧内树形状推出。 -/
namespace Accord.Run.StoredShape
open BufferProof AggregateSafety

variable {f g : Frame} {b : Option Nat} {s x i box : Nat} {ty : Ty}
    {v : Stored} {xs : List Stored} {fields : List (Nat × Ty)}

private def Rest (b : Option Nat) (s : Nat) (f : Frame) :=
  ∀ t, t ≠ s → Family b (content f t)

private def Part (b : Option Nat) (i : Nat) : Stored → Prop
  | .value _ => True
  | .vacant => ¬ Protected b i
  | .owned _ kids => Family b kids

private theorem cons : Family b (v :: xs) ↔ Part b xs.length v ∧ Family b xs := by
  constructor
  · intro ok
    cases ok
    case scalar rest => exact ⟨trivial,rest⟩
    all_goals exact ⟨by assumption,by assumption⟩
  · rintro ⟨hd,tail⟩
    cases v
    · exact .scalar tail
    · exact .vacant hd tail
    · exact .object hd tail

private theorem unaltered (same : ∀ j, j ≠ s → f.trees[j]? = g.trees[j]?)
    (old : Rest b s f) : Rest b s g :=
  fun j d => by simpa only [content,same j d] using old j d

private theorem pack (old : Rest b s f) (tr : Packed f g s x ty v)
    (req : Protected b i → ty.resource → x ∉ f.vacant) :
    Rest b s g ∧ Part b i v ∧ g.vacant ⊆ f.vacant := by
  cases tr
  case scalar _ _ _ eq keep =>
    exact ⟨unaltered keep.2.2 old,trivial,eq ▸ List.Subset.refl _⟩
  case vacant own empty erase keep =>
    exact ⟨unaltered keep.2.2 old,fun p => req p own empty,by rw [← erase]; exact List.erase_subset⟩
  case object j n kids own _ eq ne _ _ _ _ removed _ _ rest children =>
    refine ⟨?_,by simpa only [Part,children] using old j ne,by rw [eq]; exact List.Subset.refl _⟩
    intro k d
    by_cases same : k = j
    · simp [same,content,removed]; exact Family.nil
    · simpa only [content,rest k same d] using old k d

private theorem unpack (old : Rest b s f) (tr : Packed g f s x ty v)
    (ok : Part b i v) :
    Rest b s g ∧ ∀ j ∈ g.vacant, j ∈ f.vacant ∨ j = x ∧ ty.resource ∧ ¬ Protected b i := by
  cases tr
  case scalar _ _ _ eq keep =>
    exact ⟨unaltered (fun k d => (keep.2.2 k d).symm) old,fun _ mem => .inl (eq ▸ mem)⟩
  case vacant own empty erase keep =>
    refine ⟨unaltered (fun k d => (keep.2.2 k d).symm) old,?_⟩
    intro j mem
    by_cases same : j = x
    · exact .inr ⟨same,own,ok⟩
    · exact .inl (by rw [← erase,List.mem_erase_of_ne same]; exact mem)
  case object j n kids own _ eq ne _ _ _ _ removed _ _ rest children =>
    refine ⟨?_,fun _ mem => .inl (eq ▸ mem)⟩
    intro k d
    by_cases same : k = j
    · rw [same,children]; exact ok
    · simpa only [content,rest k same d] using old k d

private theorem next_width (p : Protected b i) :
    width b (i+1) = width b i + 1 := by
  rcases b with _|_|n <;> simp [Protected,width] at * <;> omega

private theorem no_width (h : ¬ Protected b i) :
    width b (i+1) = 0 ∧ width b i = 0 := by
  rcases b with _|_|n <;> simp [Protected,width] at * <;> omega

private theorem pack_columns (tr : Columns false s f fields xs g) (old : Rest b s f)
    (req : Inputs b f fields) : Rest b s g ∧ Family b xs := by
  induction tr with
  | nil => exact ⟨old,.nil⟩
  | @step m u x ty part rest parts last v quota _ tail ih =>
    obtain ⟨keeps,hd,less⟩ := pack (i := rest.length) old v (by
      intro guard own
      apply req
      rw [List.length_cons,next_width guard]
      simp [ResultPorts.owners,own])
    have tailReq : Inputs b m rest := by
      intro j name mem
      by_cases p : Protected b rest.length
      · apply req j _ (less mem)
        rw [List.length_cons,next_width p]
        simp only [List.take_succ_cons,ResultPorts.owners,List.filterMap_cons]
        split <;> simp_all [ResultPorts.owners]
      · simp [(no_width p).2,ResultPorts.owners] at name
    obtain ⟨kept,more⟩ := ih keeps tailReq
    rw [tail.size] at hd
    exact ⟨kept,cons.mpr ⟨hd,more⟩⟩

private theorem unpack_columns (tr : Columns true s f fields xs g) (old : Rest b s f)
    (ok : Family b xs) : Rest b s g ∧ Outputs b f g fields := by
  induction tr with
  | nil => exact ⟨old,by simp [Outputs,ResultPorts.owners]⟩
  | @step m u x ty part rest parts last v quota _ tail ih =>
    obtain ⟨hd,more⟩ := cons.mp ok
    rw [← tail.size] at hd
    obtain ⟨keeps,added⟩ := unpack old v hd
    obtain ⟨kept,less⟩ := ih keeps more
    refine ⟨kept,?_⟩
    intro j name
    rw [List.mem_append,List.length_cons]
    rcases List.mem_append.mp (less name) with prior | later
    · rcases added j prior with old | ⟨rfl,own,o⟩
      · exact .inl old
      · right
        rw [(no_width o).1]
        simp [ResultPorts.owners,own]
    · right
      by_cases p : Protected b rest.length
      · rw [next_width p,List.drop_succ_cons]; exact later
      · rw [(no_width p).1,List.drop_zero]
        rw [(no_width p).2,List.drop_zero] at later
        simp only [ResultPorts.owners,List.filterMap_cons]
        split <;> simp_all [ResultPorts.owners]

theorem Trees.sealed (old : Trees b f) (input : Inputs b f fields)
    (tr : Sealed f g box fields) : Trees b g := by
  obtain ⟨s,m,ps,_,_,_,_,cols,rfl⟩ := tr
  obtain ⟨keeps,valid⟩ := pack_columns (b := b) cols (fun j _ => old j)
    input
  intro j
  by_cases same : j = s
  · simpa [Shape,content,same] using valid
  · simpa [Shape,content,Std.HashMap.getElem?_insert,Ne.symm same] using keeps j same

theorem Trees.opened (old : Trees b f) (tr : Opened f g box fields) :
    Trees b g ∧ Outputs b f g fields := by
  obtain ⟨s,parts,_,_,hit,removed,cols⟩ := tr
  have sub : Family b parts.toList := by simpa [Shape,content,hit] using old s
  obtain ⟨kept,less⟩ := unpack_columns cols (fun j _ => old.erase s j) sub
  refine ⟨?_,less⟩
  intro j
  by_cases same : j = s
  · simp [content,same,removed]; exact Family.nil
  · exact kept j same

private theorem replace (old : Family b xs) (j : Nat) (v : Value) :
    Family b (xs.set j (.value v)) := by
  induction xs generalizing j with
  | nil => exact Family.nil
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := cons.mp old
    cases j
    · exact .scalar tl
    · rw [List.set_cons_succ,cons,List.length_set]
      exact ⟨hd,ih tl _⟩

private theorem uniform (all : b = none ∨ b = some 0) :
    Family b xs ↔ ∀ v ∈ xs, Part b 0 v := by
  induction xs with
  | nil => exact iff_of_true .nil (by simp)
  | cons x xs ih =>
    rw [cons,ih,List.forall_mem_cons]
    cases x <;> rcases all with rfl|rfl <;> simp [Part,Protected,width]

private theorem last (all : b = none ∨ b = some 0) :
    Family b (xs ++ [v]) ↔ Family b xs ∧ Part b 0 v := by
  rw [uniform all,uniform all]
  simp [or_imp,forall_and]

def ElementInputs (b : Option Nat) (f : Frame) : ElementOp → Prop
  | .append _ id ty => (b = none ∨ b = some 0) ∧ (b ≠ some 0 → ty.resource → id ∉ f.vacant)
  | .swapLast .. | .take .. => b = none ∨ b = some 0
  | _ => True

def ElementOutputs (b : Option Nat) (f g : Frame) : ElementOp → Prop
  | .take _ id ty _ =>
    if b.isSome && ty.resource then g.vacant ⊆ id :: f.vacant else g.vacant ⊆ f.vacant
  | _ => g.vacant ⊆ f.vacant

private theorem extra (old : Trees b f) (all : b = none ∨ b = some 0)
    (input : b ≠ some 0 → ty.resource → x ∉ f.vacant)
    (tr : InBlock f g box x ty) : Trees b g ∧ g.vacant ⊆ f.vacant := by
  obtain ⟨s,_,_,_,_,added,col⟩ := tr
  obtain ⟨keeps,hd,less⟩ := pack (i := 0) (b := b)
    (fun j _ => old j) col (fun h => input (fun e => by simp [Protected,width,e] at h))
  refine ⟨?_,less⟩
  intro j
  by_cases same : j = s
  · rw [same,added,Shape,last all]; exact ⟨old s,hd⟩
  · exact keeps j same

private theorem removed (old : Trees b f) (all : b = none ∨ b = some 0) (tr : InBlock g f box x ty) :
    Trees b g ∧ (if b.isSome && ty.resource then g.vacant ⊆ x :: f.vacant
      else g.vacant ⊆ f.vacant) := by
  obtain ⟨s,_,_,_,_,eq,col⟩ := tr
  have inside := old s
  rw [eq,Shape,last all] at inside
  obtain ⟨keeps,added⟩ := unpack (fun j _ => old j) col inside.2
  constructor
  · intro j
    by_cases same : j = s
    · rw [same]; exact inside.1
    · exact keeps j same
  · split
    · intro j mem
      simp only [List.mem_cons]
      exact (added j mem).symm.imp And.left id
    · rename_i no
      intro j mem
      rcases added j mem with hd|⟨_,own,unprotected⟩
      · exact hd
      · cases b <;> simp [own,Protected,width] at no unprotected

private theorem changed {p} (old : Trees b f) (tr : ChangedAt f g box p)
    (pres : ∀ xs ys, Family b xs → p xs ys → Family b ys) :
    Trees b g ∧ g.vacant ⊆ f.vacant := by
  obtain ⟨s,_,_,kept,same,_,delta⟩ := tr
  refine ⟨?_,by rw [same]; exact List.Subset.refl _⟩
  intro j
  by_cases eq : j = s
  · rw [eq]; exact pres _ _ (old s) delta
  · exact unaltered (b := b) kept.2.2 (fun k _ => old k) j eq

/-- 容器内部移动不产生占位。弹出只能给指定名字带回占位。
    换位、追加和弹出使用统一的列策略，避免改变末尾距离时扩大保证。 -/
theorem Trees.elements {op} (old : Trees b f) (input : ElementInputs b f op)
    (tr : Effect f g op) : Trees b g ∧ ElementOutputs b f g op := by
  cases op
  case append => exact extra old input.1 input.2 tr
  case take => exact removed old input tr
  case swapLast =>
    refine changed old tr ?_
    intro xs ys ok perm
    exact (uniform input).mpr (fun v mem => (uniform input).mp ok v (perm.mem_iff.mpr mem))
  case set =>
    obtain ⟨i,_,v,_,_,_,effect⟩ := tr
    refine changed old effect ?_
    rintro xs ys ok ⟨_,rfl⟩
    exact replace ok i.toNat v
  case get =>
    obtain ⟨_,_,_,_,_,_,_,_,_,same,_,trees,_⟩ := tr
    exact ⟨old.of_eq trees.symm,by simp [ElementOutputs,same]⟩
  case relocate =>
    obtain ⟨s,t,_,_,_,_,empty,eq,kept,_,same,_⟩ := tr
    refine ⟨?_,by simp [ElementOutputs,same]⟩
    intro j
    by_cases first : j = s
    · simp [content,first,empty]; exact Family.nil
    by_cases second : j = t
    · rw [second,← eq]; exact old s
    · simpa only [content,kept j first second] using old j

end Accord.Run.StoredShape
