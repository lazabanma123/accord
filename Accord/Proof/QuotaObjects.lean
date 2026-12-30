import Accord.Proof.QuotaBase
import Accord.Proof.AggregateSafety
import Accord.IR.ResourceCheck

/-! 计算移交前后真正占用的份额。在打包的中间步骤，原槽消失而父对象还没
    登记子树，因此先单独计算父槽以外的变化，最后一次性合并。 -/
namespace Accord.Run.Quota
open BufferProof AggregateSafety

variable {f g h : Frame} {s x y k m : Nat} {ty : Ty} {fields : List (Nat × Ty)}
    {v : Stored} {vs : List Stored}

private def outside (f : Frame) (s i : Nat) : Nat := if i = s then 0 else unitCost f i

private theorem splitAt (f : Frame) {n} (lt : s < n) :
    sum (unitCost f) n = sum (outside f s) n + unitCost f s := by
  have a := sum_change (u := unitCost f) (v := outside f s)
    (fun i ne => by simp [outside,ne]) lt
  simpa [outside] using a

private structure Shift (f g : Frame) (s k : Nat) : Prop where
  base : f.env 0 = g.env 0
  parent : f.heap.data s = g.heap.data s
  rest : ∃ cut, ∀ n ≥ cut, sum (outside f s) n = sum (outside g s) n + k

private theorem Shift.same (h : Unchanged f g s) : Shift f g s 0 := by
  have eq : outside f s = outside g s := by
    funext i
    by_cases atParent : i = s
    · simp [outside,atParent]
    simp [outside,unitCost,atParent,h.2.1,h.2.2 _ atParent]
  exact ⟨by rw [h.1],by rw [h.2.1],0,fun _ _ => by rw [eq,Nat.add_zero]⟩

private theorem Shift.trans (a : Shift f g s k) (b : Shift g h s m) :
    Shift f h s (k+m) := by
  obtain ⟨i,left⟩ := a.rest
  obtain ⟨j,right⟩ := b.rest
  refine ⟨a.base.trans b.base,a.parent.trans b.parent,max i j,fun n big => ?_⟩
  rw [left _ (by omega),right _ (by omega)]
  omega

private theorem Shift.done (h : Shift f g s k) (quota : f.exec.remaining = g.exec.remaining)
    (children : Stored.objects (content g s) = Stored.objects (content f s) + k) : Balance f g := by
  obtain ⟨i,eq⟩ := h.rest
  refine .of_sum h.base.symm quota.symm ⟨max i (s+1),fun n big => ?_⟩
  have lt : s < n := by omega
  rw [splitAt f lt, splitAt g lt,eq _ (by omega),unitCost,unitCost,h.parent]
  unfold content at children
  omega

private theorem packed (h : Packed f g s x ty v) (safe : ty.resource → x ≠ 0) :
    Shift f g s (Stored.objects [v]) := by
  cases h with
  | scalar _ _ _ _ kept | vacant _ _ _ kept =>
    simp only [Stored.objects]
    exact .same kept
  | object i val pay _ _ ne _ payload _ free moved names data trees tree =>
    refine ⟨names 0 (Ne.symm (safe pay)),data _ (Ne.symm ne),i+1,fun n big => ?_⟩
    have eq := sum_change (u := outside f s) (v := outside g s) (s := i)
      (fun j diff => by
        by_cases sj : j = s
        · simp [outside,sj]
        simp [outside,sj,unitCost,data j diff,trees j diff sj]) (n := n) big
    change (f.trees[i]?.getD #[]).toList = _ at tree
    simp [outside,ne,unitCost,tree,payload,free,moved,Stored.objects] at eq
    simp [Stored.objects]
    omega

private theorem columns {opening} (h : Columns opening s f fields vs g)
    (safe : 0 ∉ ResultPorts.owners fields) :
    if opening then Shift g f s (Stored.objects vs) else Shift f g s (Stored.objects vs) := by
  induction h with
  | nil =>
    simp only [Stored.objects,ite_self]
    exact .same ⟨rfl,rfl,fun _ _ => rfl⟩
  | @step f g x ty v fields vs z part _ _ _ ih =>
    have sep : (ty.resource → x ≠ 0) ∧ 0 ∉ ResultPorts.owners fields := by
      cases vty : ty.resource <;> simp [ResultPorts.owners,vty] at safe ⊢ <;> grind
    have d : Stored.objects (v :: vs) = Stored.objects [v] + Stored.objects vs :=
      objects_append [v] vs
    specialize ih sep.2
    cases opening <;> simp only [Bool.false_eq_true,↓reduceIte,d] at part ih ⊢
    · exact (packed part sep.1).trans ih
    rw [Nat.add_comm]
    exact ih.trans (packed part sep.1)


theorem seal_balance {box} (h : Sealed f g box fields)
    (safe : 0 ∉ ResultPorts.owners fields) : Balance f g := by
  obtain ⟨s,m,parts,_,_,free,_,partsOK,rfl⟩ := h
  have a : Shift f m s (Stored.objects parts.toList) := columns partsOK safe
  have b : Shift m {m with trees := m.trees.insert s parts} s 0 :=
    .same ⟨rfl,rfl,fun i ne => by simp [Std.HashMap.getElem?_insert,Ne.symm ne]⟩
  exact (a.trans b).done partsOK.quota (by simp [content,free,Stored.objects])

theorem open_balance {box} (h : Opened f g box fields)
    (safe : 0 ∉ ResultPorts.owners fields) : Balance f g := by
  obtain ⟨s,parts,_,_,full,free,partsOK⟩ := h
  have a : Shift g {f with trees := f.trees.erase s} s (Stored.objects parts.toList) :=
    columns partsOK safe
  have b : Shift {f with trees := f.trees.erase s} f s 0 :=
    .same ⟨rfl,rfl,fun i ne => by simp [Std.HashMap.getElem?_erase,Ne.symm ne]⟩
  exact ((a.trans b).done partsOK.quota.symm (by simp [content,full,free,Stored.objects])).symm

private theorem inBlock {box} (h : InBlock f g box x ty)
    (safe : ty.resource → x ≠ 0) : Balance f g := by
  obtain ⟨s,v,_,_,quota,more,part⟩ := h
  exact (packed part safe).done quota (by rw [more,objects_append])

private theorem changed {box} (h : ChangedAt f g box (fun xs ys =>
    Stored.objects xs = Stored.objects ys)) : Balance f g := by
  obtain ⟨s,_,_,same,_,quota,eq⟩ := h
  exact (Shift.same same).done quota eq.symm

private theorem moved {src dst} (h : Relocated f g src dst) : Balance f g := by
  obtain ⟨s,t,_,_,ne,free,vac,transfer,trees,env,_,heap,quota⟩ := h
  refine Balance.of_sum (by rw [env]) quota.symm ⟨max s t + 1,fun n big => ?_⟩
  have eq := sum_change (u := outside f s) (v := outside g s) (s := t) (fun i nt => by
    by_cases ns : i = s
    · simp [outside,ns]
    simp [outside,ns,unitCost,trees i ns nt,heap]) (n := n) (by omega)
  rw [splitAt f (show s < n by omega),splitAt g (show s < n by omega)]
  unfold content at transfer
  simp only [outside,ne,↓reduceIte,unitCost,heap,free,Stored.objects,
    Option.getD_none,Array.toList_empty] at eq
  simp only [unitCost,heap,vac,Stored.objects,Option.getD_none,Array.toList_empty,transfer]
  omega

theorem transfer {a b : Projection.Replay.Cursor} {op}
    (h : Transfer f g a b op) (ok : ResourceCheck.reserved op) : Balance f g := by
  cases op <;> try contradiction
  case «seal» => exact seal_balance h (by simpa [ResourceCheck.reserved] using ok)
  case openCell => exact open_balance h (by simpa [ResourceCheck.reserved] using ok)
  case elements k _ =>
    have e : Effect f g k := h.1
    cases k with
    | append => exact inBlock e (by simp [ResourceCheck.reserved] at ok; grind)
    | take => exact (inBlock e (by simp [ResourceCheck.reserved] at ok; grind)).symm
    | relocate => exact moved e
    | set => exact changed (Written.preserved e)
    | swapLast =>
      obtain ⟨s,l,r,u,v,q,p⟩ := e
      exact changed ⟨s,l,r,u,v,q,objects_perm p⟩
    | get =>
      obtain ⟨_,_,_,_,_,_,_,_,env,_,heap,trees,paid⟩ := e
      exact .same (by rw [env]) (by rw [heap]) trees.symm paid.symm

end Accord.Run.Quota
