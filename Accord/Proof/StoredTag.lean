import Accord.Proof.AggregateSafetyTransfer

/-! 只在静态验证每个写入点后才使用标签。若记录内出现占位，
    则可空区域的第一列保存同一个约定值。装箱和拆箱都从实际列转移取得这一关系。 -/
namespace Accord.Run.StoredShape
open BufferProof AggregateSafety

variable {b : Option Nat} {n : Rule} {f g : Frame} {s x box : Nat} {ty : Ty}
    {v : Stored} {xs : List Stored} {fields : List (Nat × Ty)}

def Tags (b : Option Nat) (n : Rule) (f : Frame) := ∀ s, Tagged b n (content f s)

def TagInput (b : Option Nat) (n : Int) (f : Frame) (fields : List (Nat × Ty)) :=
  (∃ x ∈ ResultPorts.owners fields, x ∈ f.vacant) →
    ∃ x ty rest, tagRegion b fields = (x,ty) :: rest ∧ ty.resource = false ∧ f.vars[x]? = some (.scalar n)

def TagOutput (b : Option Nat) (n : Int) (f g : Frame) (fields : List (Nat × Ty)) :=
  ∀ ⦃x ty rest⦄, tagRegion b fields = (x,ty) :: rest → x ∉ rest.map Prod.fst →
    ∀ i ∈ g.vacant, i ∉ f.vacant → g.vars[x]? = some (.scalar n)

private def Others (b : Option Nat) (n : Rule) (s : Nat) (f : Frame) :=
  ∀ j, j ≠ s → Tagged b n (content f j)

private def Child (b : Option Nat) (n : Rule) (v : Stored) :=
  ∀ j ys, v = .owned j ys → Tagged b n ys

private def Children (b : Option Nat) (n : Rule) (xs : List Stored) :=
  ∀ j ys, Stored.owned j ys ∈ xs → Tagged b n ys

private theorem packing (old : Others b n s f) (tr : Packed f g s x ty v) :
    Others b n s g ∧ Child b n v ∧ g.vacant ⊆ f.vacant ∧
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

private theorem unpacking (old : Others b n s f) (tr : Packed g f s x ty v)
    (good : Child b n v) :
    Others b n s g ∧ ∀ i ∈ g.vacant, i ∉ f.vacant → v = .vacant := by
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

private theorem pack_rows (tr : Columns false s f fields xs g) (old : Others b n s f) :
    Others b n s g ∧ Children b n xs ∧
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

private theorem unpack_rows (tr : Columns true s f fields xs g) (old : Others b n s f)
    (sub : Children b n xs) :
    Others b n s g ∧ (∀ i ∈ g.vacant, i ∉ f.vacant → Stored.vacant ∈ xs) := by
  induction tr with
  | nil => exact ⟨old,by simp⟩
  | @step m u x ty part rest parts last v quota stable tail ih =>
    have child : Child b n part :=
      fun j ys eq => sub _ _ (List.mem_cons.mpr (.inl eq.symm))
    obtain ⟨keeps,empty⟩ := unpacking old v child
    obtain ⟨after,added⟩ := ih keeps (fun _ _ h => sub _ _ (List.mem_cons_of_mem _ h))
    refine ⟨after,?_⟩
    · intro i hit new
      by_cases early : i ∈ m.vacant
      · exact List.mem_cons.mpr (.inl (empty i early new).symm)
      exact List.mem_cons_of_mem _ (added i hit early)

-- 跳过标签之前的字段。装箱只读标量，拆箱可以写同名标量，
-- 因此只要求标签之后没有覆盖它的列。
private theorem at_tag {opening} (tr : Columns opening s f fields xs g) (k : Nat) :
    ∃ m, (opening = false → f.vars = m.vars) ∧
      Columns opening s m (fields.drop k) (xs.drop k) g := by
  induction tr generalizing k with
  | nil => exact ⟨_,fun _ => rfl,by simp; exact .nil⟩
  | @step m u x t v fs vs last part q stable tail ih =>
    cases k with
    | zero => exact ⟨_,fun _ => rfl,.step part q stable tail⟩
    | succ k =>
      obtain ⟨a,names,rest⟩ := ih k
      refine ⟨a,?_,rest⟩
      intro eq
      subst opening
      exact stable.trans (names rfl)

private theorem after_tag (tr : Columns true s f fields xs g) (i : Nat)
    (miss : i ∉ fields.map Prod.fst) : f.vars[i]? = g.vars[i]? := by
  induction tr with
  | nil => rfl
  | step _ _ stable _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    exact (stable i miss.1).trans (ih miss.2)

def SealInput (b : Option Nat) (f : Frame) (fields : List (Nat × Ty)) : Rule → Prop
  | .marker n => TagInput b n f fields
  | .barrier => (∃ x ∈ ResultPorts.owners fields, x ∈ f.vacant) →
      ∃ pre x ty, fields = pre ++ [(x,ty)] ∧ ty.resource = false

private theorem lastValue {pre x t}
    (cols : Columns false s f (pre ++ [(x,t)]) xs g) (plain : t.resource = false) :
    Barrier xs := by
  obtain ⟨_,_,tail⟩ := at_tag cols pre.length
  rw [List.drop_left] at tail
  generalize eq : xs.drop pre.length = last at tail
  cases tail with
  | step part _ _ rest =>
    cases rest
    simp only [Bool.false_eq_true,↓reduceIte] at part
    cases part
    case scalar =>
      have split := List.take_append_drop pre.length xs
      rw [eq] at split
      rw [← split]
      exact Barrier.value _ _
    all_goals simp [plain] at *

theorem Tags.sealed (old : Tags b n f) (input : SealInput b f fields n) (tr : Sealed f g box fields) :
    Tags b n g := by
  obtain ⟨s,m,ps,_,_,_,_,cols,rfl⟩ := tr
  obtain ⟨keeps,valid,gaps⟩ := pack_rows (b := b) (n := n) cols (fun j _ => old j)
  intro j
  by_cases same : j = s
  · simp [content,same]
    refine ⟨?_,valid⟩
    intro gap
    cases n
    case barrier =>
      obtain ⟨pre,x,t,rfl,plain⟩ := input (gaps gap)
      exact lastValue cols plain
    rename_i n
    simp only [Rule.valid]
    obtain ⟨x,ty,rest,fieldsAt,plain,name⟩ := input (gaps gap)
    unfold tagRegion at fieldsAt ⊢
    rw [← cols.size]
    obtain ⟨u,same,remaining⟩ := at_tag cols (width (some (b.getD 0)) fields.length)
    rw [fieldsAt] at remaining
    rw [same rfl] at name
    generalize List.drop _ ps.toList = values at remaining ⊢
    cases remaining with
    | step split =>
      simp only [Bool.false_eq_true,↓reduceIte] at split
      cases split
      case scalar value _ read _ _ =>
        rw [name] at read
        cases read
        rfl
      all_goals simp [plain] at *
  simpa [content,Std.HashMap.getElem?_insert,Ne.symm same] using keeps j same

theorem Tags.opened (old : Tags b n f) (tr : Opened f g box fields) :
    Tags b n g ∧ ∀ k, n = .marker k → TagOutput b k f g fields := by
  obtain ⟨s,parts,_,_,found,removed,cols⟩ := tr
  have before : Tagged b n parts.toList := by simpa [content,found] using old s
  obtain ⟨head,sub⟩ := before
  have left : Others b n s {f with trees := f.trees.erase s} := by
    intro j ne
    simpa [content,Std.HashMap.getElem?_erase,Ne.symm ne] using old j
  obtain ⟨after,gaps⟩ := unpack_rows cols left sub
  constructor
  · intro j
    by_cases same : j = s
    · simp [content,same,removed]; exact Tagged.empty
    exact after j same
  rintro k rfl x ty rest fieldsAt fresh i now absent
  have atHead := head (gaps i now absent)
  simp only [Rule.valid] at atHead
  unfold tagRegion at fieldsAt atHead
  rw [← cols.size] at atHead
  obtain ⟨u,_,remaining⟩ := at_tag cols (width (some (b.getD 0)) fields.length)
  rw [fieldsAt] at remaining
  generalize List.drop _ parts.toList = values at remaining atHead
  cases remaining with
  | step col _ _ tail =>
    cases Option.some.inj atHead
    rw [← after_tag tail _ fresh]
    simp only [↓reduceIte] at col
    cases col
    assumption

-- 未证实的覆盖或交换可能破坏标签。逐项追加不能产生新的空列。
def TagElements (b : Option Nat) (n : Rule) (f g : Frame) : ElementOp → Prop
  | .take _ _ ty _ => n = .barrier → ty.resource
  | .append _ x ty => ty.resource → x ∉ f.vacant
  | .swapLast block _ => ∀ s, liveSlot f block = .ok s →
      Rule.valid b (content f s) n → Rule.valid b (content g s) n
  | .set .. => False
  | _ => True

private theorem snoc (flat : b = none ∨ b = some 0) (prev : Tagged b n xs) (sub : Child b n v) (ne : v ≠ .vacant) :
    Tagged b n (xs ++ [v]) := by
  obtain ⟨head,kids⟩ := prev
  constructor
  · intro gap
    have was := head ((List.mem_append.mp gap).resolve_right (by simp [Ne.symm ne]))
    cases n
    case barrier => exact Barrier.snoc was ne
    rcases flat with rfl|rfl <;> simp [Rule.valid,tagRegion,width] at was ⊢ <;> cases xs <;> simp_all
  intro j ys hit
  rcases List.mem_append.mp hit with left|right
  · exact kids _ _ left
  exact sub _ _ (List.mem_singleton.mp right).symm

private theorem init (flat : b = none ∨ b = some 0) (prev : Tagged b n (xs ++ [v]))
    (owned : n = .barrier → ∀ val, v ≠ .value val) :
    Tagged b n xs ∧ Child b n v ∧ (n = .barrier → v ≠ .vacant) := by
  obtain ⟨head,kids⟩ := prev
  refine ⟨⟨?_,fun _ _ h => kids _ _ (List.mem_append_left _ h)⟩,?_,?_⟩
  · intro gap
    have was := head (List.mem_append_left _ gap)
    cases n
    case barrier => exact (Barrier.pop was (owned rfl)).2
    rcases flat with rfl|rfl <;> simp [Rule.valid,tagRegion,width] at was ⊢ <;> cases xs <;> simp_all
  · intro j ys eq
    exact kids _ _ (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
  rintro rfl gap
  have was := head (List.mem_append_right _ (List.mem_singleton.mpr gap.symm))
  exact (Barrier.pop was (owned rfl)).1 gap

theorem Tags.elements {op} (old : Tags b n f) (safe : ElementInputs b f op) (input : TagElements b n f g op)
    (tr : Effect f g op) : Tags b n g ∧ (n = .barrier → g.vacant ⊆ f.vacant) := by
  cases op
  case set => contradiction
  case swapLast =>
    obtain ⟨s,src,_,keep,same,_,perm⟩ := tr
    refine ⟨?_,fun _ => by rw [same]; exact List.Subset.refl _⟩
    intro j
    by_cases eq : j = s
    · subst j
      obtain ⟨head,kids⟩ := old s
      exact ⟨fun h => input s src (head (perm.mem_iff.mpr h)),
        fun n ys h => kids n ys (perm.mem_iff.mpr h)⟩
    simpa only [content,keep.2.2 j eq] using old j
  case append =>
    obtain ⟨s,v,_,_,_,added,col⟩ := tr
    obtain ⟨keeps,hd,less,empty⟩ := packing (b := b) (n := n) (fun j _ => old j) col
    refine ⟨?_,fun _ => less⟩
    intro j
    by_cases same : j = s
    · rw [same,added]
      exact snoc safe.1 (old s) hd fun gap => input (empty gap).1 (empty gap).2
    exact keeps j same
  case take =>
    obtain ⟨s,v,_,_,_,eq,col⟩ := tr
    have full := old s
    rw [eq] at full
    have own : n = .barrier → ∀ val, v ≠ .value val := by
      rintro rule val rfl
      cases col
      case scalar plain _ _ _ =>
        have yes := input rule
        simp [plain] at yes
    obtain ⟨prev,hd,live⟩ := init safe full own
    obtain ⟨keeps,added⟩ := unpacking (fun j _ => old j) col hd
    refine ⟨?_,fun rule i hit => Classical.byContradiction fun gone => live rule (added i hit gone)⟩
    intro j
    by_cases same : j = s
    · rw [same]; exact prev
    exact keeps j same
  case get =>
    obtain ⟨_,_,_,_,_,_,_,_,_,same,_,trees,_⟩ := tr
    refine ⟨?_,fun _ => by simp [same]⟩
    intro j
    simpa only [content,trees] using old j
  case relocate =>
    obtain ⟨s,t,_,_,_,_,empty,eq,kept,_,same,_⟩ := tr
    refine ⟨?_,fun _ => by simp [same]⟩
    intro j
    by_cases first : j = s
    · simp [content,first,empty]; exact Tagged.empty
    by_cases second : j = t
    · rw [second,← eq]; exact old s
    simpa only [content,kept j first second] using old j

theorem Trees.base {b tag} (h : Trees b f tag) : Trees b f := by
  cases tag with
  | none => exact h
  | some n => exact fun j => (show Family b _ ∧ Tagged b n _ from h j).1

theorem Trees.tags {b} (h : Trees b f (some n)) : Tags b n f :=
  fun j => (show Family b _ ∧ Tagged b n _ from h j).2

theorem Trees.withTags {b} (h : Trees b f) (extra : Tags b n f) : Trees b f (some n) :=
  fun j => ⟨h j,extra j⟩

end Accord.Run.StoredShape
