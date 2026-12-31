import Accord.Proof.ElementTransfer

/-! 块内换位、下标读写和扩容。普通赋值只能改写 value，
    换位保留每个元素的重数，扩容交出原有的完整有序前缀。 -/
namespace Accord.Run.BufferProof
open Physical

variable {f g : Frame} {block id index dest : Nat} {l : CellLayout}

/-- 换块不会复制子树。两个块必须不同，目标原来没有表项。 -/
def Relocated (f g : Frame) (block dest : Nat) : Prop :=
  ∃ s t, liveSlot f block = .ok s ∧ liveSlot f dest = .ok t ∧ t ≠ s ∧
    f.trees[t]? = none ∧ g.trees[s]? = none ∧ content f s = content g t ∧
    (∀ i, i ≠ s → i ≠ t → f.trees[i]? = g.trees[i]?) ∧
    f.env = g.env ∧ f.vacant = g.vacant ∧ f.heap = g.heap ∧ f.exec.remaining = g.exec.remaining

theorem Relocated.preserved (h : Relocated f g block dest) : Preserved f g block dest := by
  obtain ⟨s,t,x,y,_,_,_,e,_,env,_,heap,_⟩ := h
  intro i j src dst
  have eq : liveSlot g dest = liveSlot f dest := by simp [liveSlot,env,heap]
  rw [Except.ok.inj (src.symm.trans x),Except.ok.inj (dst.symm.trans (eq.trans y))]
  exact e

theorem relocate (ok : elements f (.relocate block dest) l = .ok g) :
    Relocated f g block dest := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,src,rest⟩ := bind_ok ok
  clear ok
  split at rest
  all_goals try contradiction
  obtain ⟨t,dst,tail⟩ := bind_ok rest
  clear rest
  repeat' first | contradiction | split at tail
  rename_i ready
  simp at ready
  have ne : t ≠ s := by grind
  have empty : t ∉ f.trees := by grind
  cases tail
  refine ⟨s,t,src,dst,ne,Std.HashMap.getElem?_eq_none empty,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · simp [ne]
  · simp [content]
  · intro i x y
    simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm x,Ne.symm y]

/-- 仅在容器内部重排，不影响其他对象。 -/
def ChangedAt (f g : Frame) (block : Nat) (p : List Stored → List Stored → Prop) : Prop :=
  ∃ s, liveSlot f block = .ok s ∧ liveSlot g block = .ok s ∧
    Unchanged f g s ∧ f.vacant = g.vacant ∧ f.exec.remaining = g.exec.remaining ∧ p (content f s) (content g s)

theorem swap (ok : elements f (.swapLast block index) l = .ok g) :
    ChangedAt f g block List.Perm := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,src,rest⟩ := bind_ok ok
  clear ok
  repeat' first | contradiction | split at rest
  cases rest
  refine ⟨s,src,src,⟨rfl,rfl,?_⟩,rfl,rfl,?_⟩
  · intro i ne; simp [Std.HashMap.getElem?_insert,Ne.symm ne]
  · simp only [content,Std.HashMap.getElem?_insert]
    simp
    unfold Array.swapIfInBounds
    split
    · split
      · exact (Array.swap_perm _ _).toList.symm
      · exact .refl _
    · exact .refl _

-- 交换的源是对象。如果第一列原来是标量标签，那么交换一定不涉及它。
private theorem keep_first (xs : Array Stored) (i : Nat) (v : Value)
    (idx : i < xs.size) (own : loanPart l xs[i]?) (loan : l.loan)
    (head : xs[0]? = some (.value v)) :
    (xs.swapIfInBounds i (xs.size - 1))[0]? = some (.value v) := by
  have nz : i ≠ 0 := by
    rintro rfl
    simp [loanPart,loan,head] at own
  have last : xs.size - 1 < xs.size := by omega
  have ne : xs.size - 1 ≠ 0 := by omega
  simp [Array.swapIfInBounds,idx,last,Array.getElem?_swap,nz,ne,head]

theorem loan_swap {s v} (loan : l.loan) (ok : elements f (.swapLast block index) l = .ok g)
    (live : liveSlot f block = .ok s)
    (head : (content f s).head? = some (.value v)) :
    (content g s).head? = some (.value v) := by
  unfold elements at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨slot,src,rest⟩ := bind_ok ok
  cases Except.ok.inj (src.symm.trans live)
  repeat' first | contradiction | split at rest
  rename_i _ i _ valid checked
  cases rest
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [List.head?_eq_getElem?,content,Array.getElem?_toList] at head ⊢
  simp only [Std.HashMap.getElem?_insert,beq_self_eq_true,↓reduceIte,Option.getD_some]
  exact keep_first _ _ _ valid.2 checked loan head

def Read (f g : Frame) (block id index : Nat) : Prop :=
  ∃ s i v, liveSlot f block = .ok s ∧ f.vars[index]? = some (.scalar i) ∧ 0 ≤ i ∧
    (content f s)[i.toNat]? = some (.value v) ∧ g.vars[id]? = some v ∧
    f.env = g.env ∧ f.vacant = g.vacant ∧ f.heap = g.heap ∧ f.trees = g.trees ∧ f.exec.remaining = g.exec.remaining

theorem read (ok : elements f (.get block id index) l = .ok g) : Read f g block id index := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,src,rest⟩ := bind_ok ok
  clear ok
  repeat' first | contradiction | split at rest
  rename_i _ i name valid _ v hit
  cases rest
  refine ⟨s,i,v,src,name,?_,by simpa [content] using hit,by simp,rfl,rfl,rfl,rfl,rfl⟩
  simp at valid
  exact valid.1

/-- 写入同一个普通值位置，不改变所有权对象。 -/
def Written (f g : Frame) (block index id : Nat) : Prop :=
  ∃ i old v, f.vars[index]? = some (.scalar i) ∧ 0 ≤ i ∧ f.vars[id]? = some v ∧
    ChangedAt f g block fun xs ys =>
      xs[i.toNat]? = some (.value old) ∧ ys = xs.set i.toNat (.value v)

theorem write (ok : elements f (.set block index id) l = .ok g) : Written f g block index id := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨s,src,rest⟩ := bind_ok ok
  clear ok
  repeat' first | contradiction | split at rest
  rename_i _ i name valid _ old prev _ v hit
  cases rest
  refine ⟨i,old,v,name,valid.1,hit,s,src,src,⟨rfl,rfl,?_⟩,rfl,rfl,?_,?_⟩
  · intro k ne; simp [Std.HashMap.getElem?_insert,Ne.symm ne]
  · simp only [content,Array.getElem?_toList,Array.getElem?_eq_getElem valid.2,prev]
  · simp [content]

theorem objects_perm {xs ys : List Stored} (p : xs.Perm ys) :
    Stored.objects xs = Stored.objects ys := by
  induction p with
  | nil => rfl
  | cons u _ ih => cases u <;> simp [Stored.objects,ih]
  | swap x y => cases x <;> cases y <;> simp [Stored.objects] <;> omega
  | trans _ _ a b => exact a.trans b

theorem objects_set {xs : List Stored} {i : Nat} {old v : Value}
    (plain : xs[i]? = some (.value old)) :
    Stored.objects xs = Stored.objects (xs.set i (.value v)) := by
  induction xs generalizing i with
  | nil => simp at plain
  | cons x xs ih =>
    cases i with
    | zero => simp at plain; subst x; simp [Stored.objects]
    | succ i =>
      rw [List.getElem?_cons_succ] at plain
      cases x <;> simp [Stored.objects,← ih plain]

theorem Written.preserved (h : Written f g block index id) :
    ChangedAt f g block (fun xs ys => Stored.objects xs = Stored.objects ys) := by
  obtain ⟨_,_,_,_,_,_,s,left,right,held,same,quota,plain,eq⟩ := h
  exact ⟨s,left,right,held,same,quota,by rw [eq]; exact objects_set plain⟩

/-- 六条指令的物理后置条件，移入和移出共用一条有方向的关系。 -/
def Effect (f g : Frame) : ElementOp → Prop
  | .append b x ty => InBlock f g b x ty
  | .take b x ty _ => InBlock g f b x ty
  | .relocate b dst => Relocated f g b dst
  | .get b x i => Read f g b x i
  | .set b i x => Written f g b i x
  | .swapLast b _ => ChangedAt f g b List.Perm

theorem effect {root op} (h : Tracked root f) (ok : elements f op l = .ok g) :
    Effect f g op := by
  cases op with
  | append => exact append ok
  | take => exact take h ok
  | relocate => exact relocate ok
  | get => exact read ok
  | set => exact write ok
  | swapLast => exact swap ok

end Accord.Run.BufferProof
