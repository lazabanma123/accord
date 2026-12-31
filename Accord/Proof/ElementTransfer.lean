import Accord.Proof.FrameStorage

/-! 从解释器实际执行推出元素交接。Packed f g 同时描述压入前后的 f、g，
    以及弹出前后的 g、f。元素可换槽，载荷和整棵嵌套子树必须相同。 -/
namespace Accord.Run.BufferProof
open Physical SHITalgebra

def content (f : Frame) (s : Nat) : List Stored := (f.trees[s]?.getD #[]).toList

/-- 表的变化只允许涉及容器和被接管的对象。普通值和未激活列不占物理槽。 -/
def Unchanged (f g : Frame) (parent : Nat) : Prop :=
  f.env = g.env ∧ f.heap.data = g.heap.data ∧
    ∀ i, i ≠ parent → f.trees[i]? = g.trees[i]?

inductive Packed (f g : Frame) (parent id : Nat) (ty : Ty) : Stored → Prop where
  | scalar (value) (plain : ty.resource = false) (read : f.vars[id]? = some value)
      (same : f.vacant = g.vacant) (kept : Unchanged f g parent) : Packed f g parent id ty (.value value)
  | vacant (owned : ty.resource) (empty : id ∈ f.vacant) (used : f.vacant.erase id = g.vacant)
      (kept : Unchanged f g parent) : Packed f g parent id ty .vacant
  | object (s n) {kids : List Stored} (owned : ty.resource) (active : id ∉ f.vacant)
      (same : f.vacant = g.vacant) (other : s ≠ parent)
      (name : f.env id = some s) (payload : f.heap.data s = some n)
      (vacated : g.env id = none) (free : g.heap.data s = none) (moved : g.trees[s]? = none)
      (names : ∀ i, i ≠ id → f.env i = g.env i)
      (data : ∀ i, i ≠ s → f.heap.data i = g.heap.data i)
      (trees : ∀ i, i ≠ s → i ≠ parent → f.trees[i]? = g.trees[i]?)
      (payloadTree : content f s = kids) : Packed f g parent id ty (.owned n kids)

/-- 可见一端 f 与收在块内的一端 g。根的位置和配额不变，块内多出且仅多出最后一项。 -/
def InBlock (f g : Frame) (block id : Nat) (ty : Ty) : Prop :=
  ∃ s part, liveSlot f block = .ok s ∧ liveSlot g block = .ok s ∧
    f.exec.remaining = g.exec.remaining ∧ content g s = content f s ++ [part] ∧
    Packed f g s id ty part

variable {f g : Frame} {block id s : Nat} {ty : Ty} {l : CellLayout}

private theorem slot_of {x} (name : f.env x = some s) (live : (f.heap.data s).isSome) :
    liveSlot f x = .ok s := by simp [liveSlot,name,live]; rfl

private theorem ok_then {α β} (x : α) (k : α → Check β) : (Except.ok x >>= k) = k x := rfl

private theorem push {r} (src : liveSlot f block = .ok s)
    (packed : sealCell {f with trees := f.trees.erase s} block [(id,ty)] = .ok r) :
    ∃ part, r.trees[s]? = some #[part] ∧
      ∀ log, InBlock f {r with
        trees := r.trees.insert s ((f.trees[s]?.getD #[]).push part)
        exec.events := log} block id ty := by
  have live : liveSlot {f with trees := f.trees.erase s} block = .ok s := src
  simp [sealCell,live,List.forIn_cons,ok_then] at packed
  split at packed
  · split at packed
    · rename_i plain _ v read
      cases packed
      refine ⟨.value v,by simp,fun _ => ⟨s,_,src,src,rfl,?_,.scalar v plain read rfl ?_⟩⟩
      · simp [content]
      · refine ⟨rfl,rfl,?_⟩
        intro i ne
        simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm ne]
    · contradiction
  rename_i owned
  have yes : ty.resource := by simpa using owned
  split at packed
  · rename_i vac
    cases packed
    refine ⟨.vacant,by simp,fun _ => ⟨s,_,src,src,rfl,?_,.vacant yes vac rfl ?_⟩⟩
    · simp [content]
    · refine ⟨rfl,rfl,?_⟩
      intro i ne
      simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm ne]
  generalize op : sealField _ _ _ _ = res at packed
  cases res with
  | error => contradiction
  | ok p =>
    obtain ⟨part,b⟩ := p
    cases packed
    unfold sealField at op
    obtain ⟨t,atSlot,rest⟩ := bind_ok op
    repeat' first | contradiction | split at rest
    rename_i n data _ diff
    have name : f.env id = some t := (live_ok atSlot).1
    have ne : t ≠ s := by intro e; simp [e] at diff
    have other : block ≠ id := by
      rintro rfl
      rw [(live_ok src).1] at name
      exact ne (Option.some.inj name.symm)
    cases rest
    dsimp only
    rw [show (f.trees.erase s)[t]? = f.trees[t]? by simp [Std.HashMap.getElem?_erase,Ne.symm ne]]
    refine ⟨.owned n (content f t),by simp [content],fun _ => ⟨s,_,src,slot_of ?_ ?_,rfl,?_,
      .object t n yes (by assumption) rfl ne name data ?_ ?_ ?_ ?_ ?_ ?_ rfl⟩⟩
    · simp [put,other,(live_ok src).1]
    · simpa [put,Ne.symm ne] using (live_ok src).2
    · simp [content]
    · simp [put]
    · simp [put]
    · simp [Ne.symm ne]
    · intro i d; simp [put,d]
    · intro i d; simp [put,d]
    · intro i d e
      simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm d,Ne.symm e]

theorem append (ok : elements f (.append block id ty) l = .ok g) :
    InBlock f g block id ty := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨slot,src,rest⟩ := bind_ok ok
  clear ok
  repeat' first | contradiction | split at rest
  obtain ⟨r,sealed,eq⟩ := bind_ok rest
  obtain ⟨part,one,hs⟩ := push src sealed
  rw [one] at eq
  cases eq
  exact hs _

private theorem pop {part r} (bound : Within f) (trees : Attached f.heap f.trees)
    (src : liveSlot f block = .ok s)
    (back : (f.trees[s]?.getD #[]).back? = some part)
    (opened : openCell {f with trees := f.trees.insert s #[part]} block [(id,ty)] = .ok r) :
    let rest := (f.trees[s]?.getD #[]).pop
    ∀ log, InBlock {r with
      trees := if rest.isEmpty then r.trees else r.trees.insert s rest
      exec.events := log} f block id ty := by
  have live : liveSlot {f with trees := f.trees.insert s #[part]} block = .ok s := src
  obtain ⟨xs,xs_eq⟩ := Array.back?_eq_some_iff.mp back
  rw [xs_eq,Array.pop_push]
  dsimp only
  intro log
  have nxt : Std.Stream.next? (Std.toStream #[part]) =
      some (part,(#[part].toSubarray.popFront)) := by rfl
  cases part <;> simp [openCell,live,List.forIn_cons,ok_then,nxt] at opened
  all_goals repeat' first | contradiction | split at opened
  · rename_i v plain _
    cases opened
    refine ⟨s,.value v,src,src,rfl,?_,.scalar v plain (by simp) rfl ?_⟩
    · unfold content
      rw [xs_eq]
      split
      · rename_i empty; simp at empty; simp [empty]
      · simp
    · refine ⟨rfl,rfl,?_⟩
      intro i ne
      split <;> simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm ne]
  · rename_i owned _
    cases opened
    refine ⟨s,.vacant,src,src,rfl,?_,.vacant owned (by simp) (by simp) ?_⟩
    · unfold content
      rw [xs_eq]
      split
      · rename_i empty; simp at empty; simp [empty]
      · simp
    · refine ⟨rfl,rfl,?_⟩
      intro i ne
      split <;> simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm ne]
  all_goals
    rename_i n kids owned empty _ _ step size
    have free := (first_free f (bound.data _ (Nat.le_refl _))).1
    have liveBlock := (live_ok src).2
    have ne : s ≠ freeSlot f := by
      rintro rfl
      rw [free] at liveBlock; contradiction
    have clear : f.env id = none := by simpa using (not_or.mp empty).1
    have other : block ≠ id := by
      rintro rfl
      rw [(live_ok src).1] at clear
      contradiction
    have pick : freeSlot {f with trees := (f.trees.insert s #[Stored.owned n kids]).erase s} =
        freeSlot f := by rfl
    rw [pick] at step opened
    simp [Heap.step,free] at step
    cases step
    cases opened
    dsimp only
    refine ⟨s,.owned n kids,slot_of ?_ ?_,src,rfl,?_,
      .object (freeSlot f) n owned (not_or.mp empty).2 rfl (Ne.symm ne) ?_ ?_ clear free (trees _ free) ?_ ?_ ?_ ?_⟩
    · simp [put,other,(live_ok src).1]
    · simpa [put,ne] using liveBlock
    · unfold content
      rw [xs_eq]
      split
      · rename_i emp; simp at emp; simp [emp,Ne.symm ne]
      · simp
    · simp [put]
    · simp [put]
    · intro i d; simp [put,d]
    · intro i d; simp [put,d]
    · intro i d e
      split <;> simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Ne.symm d,Ne.symm e]
    · unfold content
      try subst kids
      split <;> simp only [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,
        trees _ free] <;> simp [ne]

theorem take {hint root} (h : Tracked root f)
    (ok : elements f (.take block id ty hint) l = .ok g) : InBlock g f block id ty := by
  unfold elements at ok
  dsimp only at ok
  split at ok
  all_goals try contradiction
  obtain ⟨slot,src,rest⟩ := bind_ok ok
  clear ok
  split at rest
  all_goals try contradiction
  split at rest
  all_goals try contradiction
  split at rest
  all_goals try contradiction
  obtain ⟨r,opened,eq⟩ := bind_ok rest
  have hs := pop h.toWithin h.attached src (by assumption) opened
  cases eq
  exact hs _

-- 只收回实际拥有的元素。开箱后出现的枚举占位是另一层的字段，
-- 不会让这一次取出的整格变为占位。
theorem loan_take {hint} (checked : l.loan)
    (tr : InBlock g f block id ty) (ok : elements f (.take block id ty hint) l = .ok g) :
    g.vacant = f.vacant := by
  obtain ⟨s,part,_,src,_,last,packed⟩ := tr
  unfold elements at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨slot,live,rest⟩ := bind_ok ok
  cases Except.ok.inj (live.symm.trans src)
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  rename_i v hit
  split at rest <;> try contradiction
  rename_i valid
  have eq := congrArg List.getLast? last
  rw [List.getLast?_concat,content,Array.getLast?_toList,hit] at eq
  cases Option.some.inj eq
  cases packed
  case object => assumption
  all_goals simp [loanPart,checked] at valid

/-- 只度量这次交出的名字。普通值和空列都没有对象清理义务。 -/
def debt (f : Frame) (id : Nat) (ty : Ty) : Nat :=
  if ty.resource ∧ id ∉ f.vacant then
    (f.env id).elim 0 (fun slot => Stored.objects (content f slot) + 1)
  else 0

theorem objects_append (xs ys : List Stored) :
    Stored.objects (xs ++ ys) = Stored.objects xs + Stored.objects ys := by
  induction xs with
  | nil => simp [Stored.objects]
  | cons x xs ih => cases x <;> simp [Stored.objects,ih,Nat.add_assoc]

theorem Packed.cost {part} (h : Packed f g s id ty part) :
    Stored.objects [part] = debt f id ty := by
  cases h with
  | scalar _ plain => simp [debt,plain,Stored.objects]
  | vacant _ empty => simp [debt,empty,Stored.objects]
  | object _ _ owned active _ _ name _ _ _ _ _ _ _ tree =>
    simp [debt,owned,active,name,tree,Stored.objects]

theorem InBlock.balance (h : InBlock f g block id ty) :
    ∃ s, liveSlot f block = .ok s ∧ liveSlot g block = .ok s ∧
      f.exec.remaining = g.exec.remaining ∧
      Stored.objects (content g s) = Stored.objects (content f s) + debt f id ty := by
  obtain ⟨s,_,left,right,quota,last,p⟩ := h
  exact ⟨s,left,right,quota,by rw [last,objects_append,p.cost]⟩

/-- 两次访问之间可以有其他步骤，含换块扩容。只需有相同内容。 -/
def Preserved (f g : Frame) (x y : Nat) : Prop :=
  ∀ s t, liveSlot f x = .ok s → liveSlot g y = .ok t → content f s = content g t

theorem Preserved.refl : Preserved f f block block := by
  intro _ _ a b
  rw [Except.ok.inj (a.symm.trans b)]

/-- 压入再弹出，原前缀和最后一个元素完全相同。名字、物理槽与世代均可变化。 -/
theorem InBlock.roundtrip {r m toBlock x} (into : InBlock f g block id ty)
    (same : Preserved g m block toBlock) (out : InBlock r m toBlock x ty) :
    ∃ s t part, liveSlot f block = .ok s ∧ liveSlot r toBlock = .ok t ∧
      content f s = content r t ∧ Packed f g s id ty part ∧ Packed r m t x ty part := by
  obtain ⟨s,a,src,u,_,onA,p⟩ := into
  obtain ⟨t,b,dst,v,_,onB,q⟩ := out
  have eq := onA.symm.trans ((same s t u v).trans onB)
  have ab : a = b := List.cons.inj (List.append_inj_right' eq rfl) |>.1
  subst b
  exact ⟨s,t,a,src,dst,List.append_cancel_right eq,p,q⟩

theorem InBlock.recover {r m toBlock x t n} (into : InBlock f g block id ty)
    (same : Preserved g m block toBlock) (out : InBlock r m toBlock x ty)
    (owned : ty.resource) (active : id ∉ f.vacant)
    (name : f.env id = some t) (datum : f.heap.data t = some n) :
    ∃ u, r.env x = some u ∧ r.heap.data u = some n ∧ content r u = content f t ∧
      g.env id = none ∧ g.heap.data t = none ∧ g.trees[t]? = none := by
  obtain ⟨_,_,_,_,_,_,p,q⟩ := into.roundtrip same out
  cases p with
  | scalar _ off => rw [off] at owned; contradiction
  | vacant _ empty => exact (active empty).elim
  | object i v _ _ _ _ here data gone erased tree _ _ _ parts =>
    cases Option.some.inj (name.symm.trans here)
    cases Option.some.inj (datum.symm.trans data)
    cases q with
    | object j _ _ _ _ _ hit got _ _ _ _ _ _ same =>
      exact ⟨j,hit,got,same.trans parts.symm,gone,erased,tree⟩

end Accord.Run.BufferProof
