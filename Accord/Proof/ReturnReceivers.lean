import Accord.Proof.ReturnPosition

/-! 实际返回名允许复用 Move 掉的位置，不能落到独占写回位。
    只用调用点本来就有的 E 回放与实参权限。 -/
namespace Accord.Run.Entry.Transfer
open Access Projection NameBalance

variable {a b f : Frame} {args xs : ArgsList} {m k : Passing} {i x s : Nat}
    {target : Option Nat} {fields : Option ReturnCheck.Fields} {dest : List Nat}

def destinations (target : Option Nat) (fields : Option ReturnCheck.Fields) :=
  ResultPorts.owners (fields.getD []) ++ target.toList

structure Receivers (args : ArgsList) (dest : List Nat) : Prop where
  separate : args.Pairwise CallCheck.Separate
  distinct : dest.Nodup
  retained : ∀ ⦃x⦄, (.owned,x) ∈ args → x ∉ dest

theorem Receivers.remaining (h : Receivers args dest)
    (split : args.drop i = (.owned,x)::xs) : ¬Held xs x := by
  have rest := List.Pairwise.drop (i := i) h.separate
  rw [split] at rest
  rintro ⟨m,mem,hp⟩
  have eq : Passing.owned.exclusive = false :=
    ((List.pairwise_cons.mp rest).1 (m,x) mem rfl hp rfl).1
  contradiction

private theorem final_ids {u v : Replay.Cursor} {ys ids slots}
    (eq : (ResultPorts.creates ids slots).map Replay.eraseHint = ids.map born)
    (ok : Replay.run u (ResultPorts.creates ids slots) = some (v,ys)) :
    ids.Nodup ∧ ∀ x ∈ ids, mark u.frame.env x = 0 := by
  let plain : Frame := {(Acceptance.initial false 0 none []) with env := u.frame.env, vacant := []}
  have fit (x) : count plain x = mark u.frame.env x := by simp [plain,count]
  have ready := needs (f := plain) ok (fun i _ => fit i)
  rw [eq] at ready
  simpa only [fit] using ready.receivers

private theorem exclusive (h : args.Pairwise CallCheck.Separate)
    (left : (m,x) ∈ args) (right : (k,x) ∈ args)
    (ne : m ≠ k) (hm : m.heap) (hk : k.heap) (ex : m.exclusive) : False := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem left
  obtain ⟨j,hj⟩ := List.getElem?_of_mem right
  obtain ⟨il,ie⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨jl,je⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have p := List.pairwise_iff_getElem.mp h i j il jl lt
    rw [ie,je] at p
    exact Bool.noConfusion (ex.symm.trans (p hm hk rfl).1)
  · subst j; rw [ie] at je; cases je; contradiction
  have p := List.pairwise_iff_getElem.mp h j i jl il gt
  rw [je,ie] at p
  exact Bool.noConfusion (ex.symm.trans (p hk hm rfl).2)

theorem Receivers.disjoint (h : Receivers args dest)
    (shared : (.shared,x) ∈ args) (mem : (m,x) ∈ args) (heap : m.heap) (ex : m.exclusive) : False :=
  exclusive h.separate mem shared (by rintro rfl; contradiction) heap rfl ex

theorem receivers {code : CheckedProcedures} {p : Procedure} {pre t slots}
    (member : p ∈ code.items)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots])) :
    Receivers args (destinations target fields) := by
  have seen := next.allOps (code.calls _ member) (.invoke t args target fields slots) (by simp)
  have separate : args.Pairwise CallCheck.Separate := by
    simp only [CallCheck.check] at seen
    split at seen
    · contradiction
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp seen).2
  have fit := CheckedProcedures.handoff_prefix member next (.invoke t args target fields slots)
    (by simp)
  let ids := ResultPorts.targets target fields
  have eq : (ResultPorts.creates ids slots).map Replay.eraseHint = ids.map born := by
    unfold ids ResultPorts.targets
    simp only [Op.exactHandoff,Op.effects,List.map_append,List.append_cancel_left_eq,
      ←ResultPorts.owners_eq] at fit
    rw [List.map_append]; exact fit
  obtain ⟨_,_,ran,_⟩ := next.safe (code.projected _ member)
  rw [List.flatMap_append,List.flatMap_singleton] at ran
  obtain ⟨u,_,_,_,invoke,_⟩ := Replay.cut ran
  simp only [Op.effects] at invoke
  obtain ⟨v,_,_,left,right,_⟩ := Replay.cut invoke
  have order : ids.Perm (destinations target fields) := List.perm_append_comm
  obtain ⟨unique,free⟩ := final_ids eq right
  refine ⟨separate,order.nodup_iff.mp unique,?_⟩
  intro x owns out
  have busy : (.taken,x) ∉ args :=
    fun m => exclusive separate owns m (by intro h; cases h) rfl rfl rfl
  have first := replay left x
  rw [noConsumption busy,Int.add_zero] at first
  have zero := free x (order.mem_iff.mpr out)
  obtain ⟨l,r,e⟩ := List.append_of_mem owns
  have lzero : (.taken,x) ∉ l := fun m => busy (by rw [e]; simp [m])
  rw [e,List.filterMap_append,List.filterMap_cons] at left
  obtain ⟨mid,_,_,before,after,_⟩ := Replay.cut left
  have count := replay before x
  rw [noConsumption lzero,Int.add_zero,←first,zero] at count
  change Replay.run mid (.write x 0 :: _) = _ at after
  rw [Replay.run] at after
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp after
  have use := SHITalgebra.Owner.Frame.advance_iff.mp hit
  unfold SHITalgebra.Owner.evalWith at use
  cases name : mid.frame.env x <;>
    simp [mark,name,Replay.select,SHITalgebra.Owner.lower,SHITalgebra.Owner.resolve] at count use

end Accord.Run.Entry.Transfer
