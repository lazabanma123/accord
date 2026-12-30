import Accord.Proof.AggregateSafetyTransfer

/-! 只在静态验证每个写入点后才使用标签。若记录内出现占位，
    则第一列保存同一个约定值。装箱和拆箱都从实际列转移取得这一关系。 -/
namespace Accord.Run.StoredShape
open BufferProof AggregateSafety

variable {n : Int} {f g : Frame} {s x box : Nat} {ty : Ty}
    {v : Stored} {xs : List Stored} {fields : List (Nat × Ty)}

def Tags (n : Int) (f : Frame) := ∀ s, Tagged n (content f s)

def TagInput (n : Int) (f : Frame) (fields : List (Nat × Ty)) :=
  (∃ x ∈ ResultPorts.owners fields, x ∈ f.vacant) →
    ∃ x ty rest, fields = (x,ty) :: rest ∧ ty.resource = false ∧ f.vars[x]? = some (.scalar n)

def TagOutput (n : Int) (f g : Frame) (fields : List (Nat × Ty)) :=
  ∀ ⦃x ty rest⦄, fields = (x,ty) :: rest → x ∉ rest.map Prod.fst →
    ∀ i ∈ g.vacant, i ∉ f.vacant → g.vars[x]? = some (.scalar n)

private def Others (n : Int) (s : Nat) (f : Frame) :=
  ∀ j, j ≠ s → Tagged n (content f j)

private def Child (n : Int) (v : Stored) :=
  ∀ j ys, v = .owned j ys → Tagged n ys

private def Children (n : Int) (xs : List Stored) :=
  ∀ j ys, Stored.owned j ys ∈ xs → Tagged n ys

private theorem packing (old : Others n s f) (tr : Packed f g s x ty v) :
    Others n s g ∧ Child n v ∧ g.vacant ⊆ f.vacant ∧
      (v = .vacant → ty.resource ∧ x ∈ f.vacant) := by
  cases tr
  case scalar _ _ _ eq keep =>
    exact ⟨fun j d => by simpa [content,keep.2.2 j d] using old j d,
      by simp [Child],by rw [eq]; exact List.Subset.refl _,by simp⟩
  case vacant own empty erase keep =>
    exact ⟨fun j d => by simpa [content,keep.2.2 j d] using old j d,by simp [Child],
      by rw [← erase]; exact List.erase_subset,fun _ => ⟨own,empty⟩⟩
  case object j w kids _ _ eq ne _ _ _ _ removed _ _ rest children =>
    refine ⟨?_,?_,by rw [eq]; exact List.Subset.refl _,by simp⟩
    · intro k d
      by_cases same : k = j
      · simp [same,content,removed]; exact Tagged.empty
      simpa [content,rest k same d] using old k d
    intro a b eqv
    cases eqv
    rw [← children]
    exact old j ne

private theorem unpacking (old : Others n s f) (tr : Packed g f s x ty v)
    (good : Child n v) :
    Others n s g ∧ ∀ i ∈ g.vacant, i ∉ f.vacant → v = .vacant := by
  cases tr
  case scalar _ _ _ eq keep =>
    exact ⟨fun j d => by simpa [content,keep.2.2 j d] using old j d,
      by rw [eq]; simp⟩
  case vacant _ _ _ keep =>
    exact ⟨fun j d => by simpa [content,keep.2.2 j d] using old j d,by simp⟩
  case object j w kids _ _ eq ne _ _ _ _ removed _ _ rest children =>
    refine ⟨?_,by rw [eq]; simp⟩
    intro k d
    by_cases same : k = j
    · rw [same,children]; exact good w _ rfl
    simpa [content,rest k same d] using old k d

private theorem pack_rows (tr : Columns false s f fields xs g) (old : Others n s f) :
    Others n s g ∧ Children n xs ∧
    (Stored.vacant ∈ xs → ∃ i ∈ ResultPorts.owners fields, i ∈ f.vacant) := by
  induction tr with
  | nil => exact ⟨old,by simp [Children],by simp⟩
  | @step m u x ty part rest parts last v quota stable tail ih =>
    obtain ⟨keeps,hd,less,empty⟩ := packing old v
    obtain ⟨after,more,gaps⟩ := ih keeps
    refine ⟨after,?_,?_⟩
    · intro j ys hit
      exact (List.mem_cons.mp hit).elim (fun eq => hd j ys eq.symm) (more j ys)
    intro hit
    rcases List.mem_cons.mp hit with eq|later
    · obtain ⟨owned,gap⟩ := empty eq.symm
      exact ⟨x,by simp [ResultPorts.owners,owned],gap⟩
    obtain ⟨i,name,gap⟩ := gaps later
    refine ⟨i,?_,less gap⟩
    unfold ResultPorts.owners at *
    rw [List.filterMap_cons]
    split <;> simp_all

private theorem unpack_rows (tr : Columns true s f fields xs g) (old : Others n s f)
    (sub : Children n xs) :
    Others n s g ∧ (∀ i ∈ g.vacant, i ∉ f.vacant → Stored.vacant ∈ xs) ∧
      ∀ i ∉ fields.map Prod.fst, f.vars[i]? = g.vars[i]? := by
  induction tr with
  | nil => exact ⟨old,by simp,by simp⟩
  | @step m u x ty part rest parts last v quota stable tail ih =>
    have child : Child n part :=
      fun j ys eq => sub _ _ (List.mem_cons.mpr (.inl eq.symm))
    obtain ⟨keeps,empty⟩ := unpacking old v child
    obtain ⟨after,added,vars⟩ := ih keeps (fun _ _ h => sub _ _ (List.mem_cons_of_mem _ h))
    refine ⟨after,?_,?_⟩
    · intro i hit new
      by_cases early : i ∈ m.vacant
      · exact List.mem_cons.mpr (.inl (empty i early new).symm)
      exact List.mem_cons_of_mem _ (added i hit early)
    intro i miss
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    exact (stable rfl i miss.1).trans (vars i miss.2)

theorem Tags.sealed (old : Tags n f) (input : TagInput n f fields) (tr : Sealed f g box fields) :
    Tags n g := by
  obtain ⟨s,m,ps,_,_,_,_,cols,rfl⟩ := tr
  obtain ⟨keeps,valid,gaps⟩ := pack_rows (n := n) cols (fun j _ => old j)
  intro j
  by_cases same : j = s
  · simp [content,same]
    refine ⟨?_,valid⟩
    intro gap
    obtain ⟨x,ty,rest,rfl,plain,name⟩ := input (gaps gap)
    generalize ps.toList = values at *
    cases cols with
    | step split =>
      simp only [Bool.false_eq_true,↓reduceIte] at split
      cases split
      case scalar value _ read _ _ =>
        rw [name] at read
        cases read
        rfl
      all_goals simp [plain] at *
  simpa [content,Std.HashMap.getElem?_insert,Ne.symm same] using keeps j same

theorem Tags.opened (old : Tags n f) (tr : Opened f g box fields) :
    Tags n g ∧ TagOutput n f g fields := by
  obtain ⟨s,parts,_,_,found,removed,cols⟩ := tr
  have before : Tagged n parts.toList := by simpa [content,found] using old s
  obtain ⟨head,sub⟩ := before
  have left : Others n s {f with trees := f.trees.erase s} := by
    intro j ne
    simpa [content,Std.HashMap.getElem?_erase,Ne.symm ne] using old j
  obtain ⟨after,gaps,_⟩ := unpack_rows cols left sub
  constructor
  · intro j
    by_cases same : j = s
    · simp [content,same,removed]; exact Tagged.empty
    exact after j same
  rintro x ty rest rfl fresh i now absent
  have atHead := head (gaps i now absent)
  generalize parts.toList = values at *
  cases cols with
  | step col _ _ tail =>
    cases Option.some.inj atHead
    have child : Child n (.value (.scalar n)) := by simp [Child]
    obtain ⟨keeps,_⟩ := unpacking left col child
    obtain ⟨_,_,vars⟩ := unpack_rows tail keeps (fun _ _ h => sub _ _ (List.mem_cons_of_mem _ h))
    rw [← vars _ fresh]
    simp only [↓reduceIte] at col
    cases col
    assumption

-- 未证实的覆盖或交换可能破坏标签。逐项追加不能产生新的空列。
def TagElements (f : Frame) : ElementOp → Prop
  | .append _ x ty => ty.resource → x ∉ f.vacant
  | .swapLast .. | .set .. => False
  | _ => True

private theorem snoc (prev : Tagged n xs) (sub : Child n v) (ne : v ≠ .vacant) :
    Tagged n (xs ++ [v]) := by
  obtain ⟨head,kids⟩ := prev
  constructor
  · intro gap
    have was := head ((List.mem_append.mp gap).resolve_right (by simp [Ne.symm ne]))
    cases xs
    · simp at was
    exact was
  intro j ys hit
  rcases List.mem_append.mp hit with left|right
  · exact kids _ _ left
  exact sub _ _ (List.mem_singleton.mp right).symm

private theorem init (prev : Tagged n (xs ++ [v])) : Tagged n xs ∧ Child n v := by
  obtain ⟨head,kids⟩ := prev
  refine ⟨⟨?_,fun _ _ h => kids _ _ (List.mem_append_left _ h)⟩,?_⟩
  · intro gap
    have was := head (List.mem_append_left _ gap)
    cases xs
    · contradiction
    exact was
  intro j ys eq
  exact kids _ _ (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))

theorem Tags.elements {op} (old : Tags n f) (input : TagElements f op)
    (tr : Effect f g op) : Tags n g := by
  cases op
  case swapLast | set => contradiction
  case append =>
    obtain ⟨s,v,_,_,_,added,col⟩ := tr
    obtain ⟨keeps,hd,_,empty⟩ := packing (n := n) (fun j _ => old j) col
    intro j
    by_cases same : j = s
    · rw [same,added]
      exact snoc (old s) hd fun gap => input (empty gap).1 (empty gap).2
    exact keeps j same
  case take =>
    obtain ⟨s,v,_,_,_,eq,col⟩ := tr
    have full := old s
    rw [eq] at full
    obtain ⟨prev,hd⟩ := init full
    obtain ⟨keeps,_⟩ := unpacking (fun j _ => old j) col hd
    intro j
    by_cases same : j = s
    · rw [same]; exact prev
    exact keeps j same
  case get =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,trees,_⟩ := tr
    intro j
    simpa only [content,trees] using old j
  case relocate =>
    obtain ⟨s,t,_,_,_,_,empty,eq,kept,_,_,_⟩ := tr
    intro j
    by_cases first : j = s
    · simp [content,first,empty]; exact Tagged.empty
    by_cases second : j = t
    · rw [second,← eq]; exact old s
    simpa only [content,kept j first second] using old j

theorem Trees.base {b tag} (h : Trees b f tag) : Trees b f := by
  cases tag with
  | none => exact h
  | some n => exact fun j => (show Family b _ ∧ Tagged n _ from h j).1

theorem Trees.tags {b} (h : Trees b f (some n)) : Tags n f :=
  fun j => (show Family b _ ∧ Tagged n _ from h j).2

theorem Trees.withTags {b} (h : Trees b f) (extra : Tags n f) : Trees b f (some n) :=
  fun j => ⟨h j,extra j⟩

end Accord.Run.StoredShape
