import Accord.Proof.ElementMatch
import Accord.Proof.OpInputs

/-! 把真实装拆循环按列展开。普通字段只对应值，未激活的资源列只对应占位。
    活跃资源移交整棵子树，可以换物理槽。逻辑槽与物理槽无需同号。 -/
namespace Accord.Run.AggregateSafety
open SHITalgebra Physical BufferProof

/-- 每一列沿同一方向交接。Packed 的第一帧是字段在外的一端。 -/
inductive Columns (opening : Bool) (parent : Nat) :
    Frame → List (Nat × Ty) → List Stored → Frame → Prop where
  | nil : Columns opening parent f [] [] f
  | step (part : if opening then Packed g f parent x ty v else Packed f g parent x ty v)
      (quota : f.exec.remaining = g.exec.remaining)
      (stable : if opening then ∀ i, i ≠ x → f.vars[i]? = g.vars[i]? else f.vars = g.vars)
      (tail : Columns opening parent g fields vs h) :
      Columns opening parent f ((x,ty)::fields) (v::vs) h

variable {f g root : Frame} {box s : Nat} {fields : List (Nat × Ty)}

theorem Columns.quota {opening vs} (h : Columns opening s f fields vs g) :
    f.exec.remaining = g.exec.remaining := by
  induction h with
  | nil => rfl
  | step _ q _ _ ih => exact q.trans ih

theorem Columns.size {opening vs} (h : Columns opening s f fields vs g) :
    fields.length = vs.length := by
  induction h <;> simp_all

def Sealed (f g : Frame) (box : Nat) (fields : List (Nat × Ty)) :=
  ∃ (s : Nat) (m : Frame) (parts : Array Stored), liveSlot f box = .ok s ∧ liveSlot g box = .ok s ∧
    f.trees[s]? = none ∧ g.trees[s]? = some parts ∧
    Columns false s f fields parts.toList m ∧ g = {m with trees := m.trees.insert s parts}

def Opened (f g : Frame) (box : Nat) (fields : List (Nat × Ty)) :=
  ∃ (s : Nat) (parts : Array Stored), liveSlot f box = .ok s ∧ liveSlot g box = .ok s ∧
    f.trees[s]? = some parts ∧ g.trees[s]? = none ∧
    Columns true s {f with trees := f.trees.erase s} fields parts.toList g

private theorem packFold
    {step : Nat × Ty → Frame × Array Stored → Check (ForInStep (Frame × Array Stored))}
    {u v : Frame × Array Stored} (src : liveSlot u.1 box = .ok s)
    (ok : forIn fields u step = .ok v)
    (each : ∀ x ty (z : Frame × Array Stored) t, liveSlot z.1 box = .ok s →
      step (x,ty) z = .ok t →
      ∃ m part, t = .yield (m,z.2.push part) ∧ liveSlot m box = .ok s ∧
        z.1.exec.remaining = m.exec.remaining ∧ z.1.vars = m.vars ∧ Packed z.1 m s x ty part) :
    liveSlot v.1 box = .ok s ∧ ∃ ps, v.2.toList = u.2.toList ++ ps ∧ Columns false s u.1 fields ps v.1 := by
  induction fields generalizing u with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact ⟨src,[],by simp,.nil⟩
  | cons field fields ih =>
    obtain ⟨x,ty⟩ := field
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    obtain ⟨m,part,rfl,live,q,same,col⟩ := each x ty u t src one
    obtain ⟨last,ps,eq,tail⟩ := ih live rest
    exact ⟨last,part :: ps,by simpa using eq,.step col q same tail⟩

theorem sealed (ok : sealCell f box fields = .ok g) : Sealed f g box fields := by
  unfold sealCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  rename_i blank
  obtain ⟨⟨b,parts⟩,fold,eq⟩ := bind_ok rest
  cases eq
  refine (fun result => ?_) (packFold (box := box) src fold ?_)
  · obtain ⟨done,ps,eq,cols⟩ := result
    change parts.toList = ps at eq
    subst ps
    exact ⟨s,b,parts,src,done,Std.HashMap.getElem?_eq_none (by simpa using blank),
      by simp,cols,rfl⟩
  rintro x ty ⟨u,xs⟩ t live one
  dsimp only at one live ⊢
  split at one
  · rename_i plain
    simp at plain
    split at one
    · rename_i val read
      cases one
      exact ⟨_,_,rfl,live,rfl,rfl,.scalar val plain read rfl ⟨rfl,rfl,fun _ _ => rfl⟩⟩
    · contradiction
  rename_i own
  simp at own
  split at one
  · rename_i vac
    cases one
    exact ⟨_,_,rfl,live,rfl,rfl,.vacant own (by simpa using vac) rfl ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  rename_i active
  obtain ⟨⟨_,m⟩,part,eq⟩ := bind_ok one
  cases eq
  unfold sealField at part
  obtain ⟨j,atSlot,tail⟩ := bind_ok part
  repeat' first | contradiction | split at tail
  rename_i n data _ diff
  have name := (live_ok atSlot).1
  have ne : j ≠ s := by intro e; simp [e] at diff
  have other : box ≠ x := by
    rintro rfl
    rw [(live_ok live).1] at name
    exact ne (Option.some.inj name.symm)
  cases tail
  refine ⟨_,_,rfl,?_,rfl,rfl,.object j n own (by simpa using active) rfl ne name data
    (by simp [put]) (by simp [put]) (by simp) ?_ ?_ ?_ rfl⟩
  · have held := (live_ok live).2
    simp [liveSlot,put,other,(live_ok live).1,Ne.symm ne,held]
    rfl
  · intro i d; simp [put,d]
  · intro i d; simp [put,d]
  · intro i d _; simp [Std.HashMap.getElem?_erase,Ne.symm d]

-- Stream.next? 实际消费的后缀，直到原数组末尾。
private def suffix (xs : Subarray Stored) := xs.array.toList.drop xs.start

private theorem peel {xs ys : Subarray Stored} {x : Stored}
    (next : Std.Stream.next? xs = some (x,ys)) : suffix xs = x :: suffix ys := by
  simp only [Std.Stream.next?] at next
  split at next
  · rename_i lt
    cases next
    have h : xs.start < xs.array.toList.length := by
      rw [Array.length_toList]
      exact Nat.lt_of_lt_of_le lt xs.stop_le_array_size
    rw [suffix,List.drop_eq_getElem_cons h,Array.getElem_toList]
    rfl
  · contradiction

private structure Vacated (root f : Frame) (box s : Nat) : Prop where
  tracked : Tracked root f
  live : liveSlot f box = .ok s
  empty : f.trees[s]? = none

private theorem openFold
    {step : Nat × Ty → Frame × Subarray Stored → Check (ForInStep (Frame × Subarray Stored))}
    {u v : Frame × Subarray Stored} (src : Vacated root u.1 box s)
    (len : u.2.size = fields.length) (ends : u.2.stop = u.2.array.size)
    (ok : forIn fields u step = .ok v)
    (each : ∀ x ty (z : Frame × Subarray Stored) t part ys, Vacated root z.1 box s →
      Std.Stream.next? z.2 = some (part,ys) → step (x,ty) z = .ok t →
      ∃ m, t = .yield (m,ys) ∧ Vacated root m box s ∧
        z.1.exec.remaining = m.exec.remaining ∧ Packed m z.1 s x ty part ∧
        ∀ i, i ≠ x → z.1.vars[i]? = m.vars[i]?) :
    Vacated root v.1 box s ∧ Columns true s u.1 fields (suffix u.2) v.1 := by
  induction fields generalizing u with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    have eq : suffix v.2 = [] := by
      apply List.drop_eq_nil_of_le
      rw [Array.length_toList,← ends]
      exact Nat.sub_eq_zero_iff_le.mp (by simpa [Subarray.size_eq] using len)
    rw [eq]
    exact ⟨src,.nil⟩
  | cons field fields ih =>
    obtain ⟨x,ty⟩ := field
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    obtain ⟨part,ys,next,size⟩ := NameBalance.next_part u.2 (n := fields.length) len
    obtain ⟨m,rfl,st,q,col,same⟩ := each x ty u t part ys src next one
    have tailEnd : ys.stop = ys.array.size := by
      simp only [Std.Stream.next?] at next
      split at next
      · cases next; exact ends
      · contradiction
    obtain ⟨last,tail⟩ := ih st size tailEnd rest
    rw [peel next]
    exact ⟨last,.step col q same tail⟩

theorem opened (tracked : Tracked root f) (ok : openCell f box fields = .ok g) :
    Opened f g box fields := by
  unfold openCell at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  rename_i parts found len
  obtain ⟨⟨b,tail⟩,loop,eq⟩ := bind_ok rest
  cases eq
  have start : Vacated root {f with trees := f.trees.erase s} box s :=
    ⟨tracked.changeTrees (tracked.attached.erase s) rfl rfl rfl rfl rfl,src,by simp⟩
  refine (fun result => ?_) (openFold (root := root) (box := box) (s := s) start ?_ ?_ loop ?_)
  · obtain ⟨last,cols⟩ := result
    exact ⟨s,parts,src,last.live,found,last.empty,by simpa [suffix,Std.toStream] using cols⟩
  · show (Std.toStream parts : Subarray Stored).size = fields.length
    simp [Std.toStream,Subarray.size_eq,beq_iff_eq.mp len]
  · show (Std.toStream parts : Subarray Stored).stop = _
    simp [Std.toStream]
  rintro x ty ⟨u,xs⟩ t part ys h next one
  dsimp only at next one h ⊢
  rw [next] at one
  dsimp only at one
  cases part <;> dsimp only at one
  all_goals repeat' first | contradiction | split at one
  all_goals
    have free : ¬ ((u.env x).isSome || u.vacant.contains x) = true := by assumption
    simp at free
    first
    | (have mode : (ty.resource == !false) = true := by assumption
       simp at mode)
    | (have mode : (ty.resource == !true) = true := by assumption
       simp at mode)
  case value.isTrue.isFalse =>
    cases one
    refine ⟨_,rfl,⟨h.tracked.same rfl rfl rfl rfl rfl rfl,h.live,h.empty⟩,rfl,?_,?_⟩
    · exact .scalar _ mode (by simp) rfl ⟨rfl,rfl,fun _ _ => rfl⟩
    intro i ne; simp [Std.HashMap.getElem?_insert,Ne.symm ne]
  case vacant.isTrue.isFalse =>
    cases one
    refine ⟨_,rfl,⟨h.tracked.same rfl rfl rfl rfl rfl rfl,h.live,h.empty⟩,rfl,?_,fun _ _ => rfl⟩
    exact .vacant mode (by simp) (by simp) ⟨rfl,rfl,fun _ _ => rfl⟩
  all_goals
    rename_i n kids _ _ _ _ step _
    have blank := (first_free u (h.tracked.data _ (Nat.le_refl _))).1
    have atRoot := (live_ok h.live).1
    have alive := (live_ok h.live).2
    have ne : s ≠ freeSlot u := by
      rintro rfl
      rw [blank] at alive
      contradiction
    have other : box ≠ x := by
      rintro rfl
      rw [atRoot] at free
      simp at free
    simp [Heap.step,blank] at step
    cases step
    cases one
    have erased := h.tracked.attached _ blank
    refine ⟨_,rfl,⟨h.tracked.install (x := x) (s := freeSlot u) rfl rfl rfl ?_ rfl rfl rfl,
      ?_,?_⟩,rfl,.object (freeSlot u) n mode (by simp [free.2]) rfl (Ne.symm ne) ?_ ?_
        free.1 blank erased ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
    · intro i d; first | rfl | simp [Std.HashMap.getElem?_insert,Ne.symm d]
    · simp [liveSlot,put,other,atRoot,ne,alive]; rfl
    · simp [Std.HashMap.getElem?_insert,Ne.symm ne,h.empty]
    · simp [put]
    · simp [put]
    · intro i d; simp [put,d]
    · intro i d; simp [put,d]
    · intro i d _; first | rfl | simp [Std.HashMap.getElem?_insert,Ne.symm d]
    · unfold content
      simp [erased] <;> exact List.isEmpty_iff.mp (by assumption)

end Accord.Run.AggregateSafety
