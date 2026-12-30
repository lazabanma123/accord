import Accord.Proof.AccessBorrow

/-! E 的活槽表示具名责任。实际对象由槽号和本次占用的世代确定。
    占位没有物理对象，两个只读形参可以对应同一个物理对象。 -/
namespace Accord.Run.Access
open Lower Projection NameBalance Acceptance SHITalgebra

variable {ms : List Passing} {f g : Frame} {a : Replay.Cursor} {x y u v s : Nat}

def identityAt (f : Frame) (x : Nat) : Option (Nat × Nat) :=
  (f.env x).map (fun s => (s,f.heap.epoch s))

/-- 只在端口差额归零的名字上解释 E 的槽。none 是恰好一份未激活的占位。 -/
def Image (a : Replay.Cursor) (f : Frame) (u : Nat) (obj : Option (Nat × Nat)) : Prop :=
  ∃ x, a.frame.env x = some u ∧ Reflects f a x ∧ identityAt f x = obj

theorem Image.unique {left right} (one : Image a f u left) (two : Image a f u right) :
    left = right := by
  obtain ⟨i,l,_,rfl⟩ := one
  obtain ⟨j,r,_,rfl⟩ := two
  rw [a.frame.owns.unique l r]

theorem Image.vacant (h : Image a f u none) :
    ∃ i, a.frame.env i = some u ∧ f.env i = none ∧ f.vacant.count i = 1 := by
  obtain ⟨i,hit,matchName,empty⟩ := h
  have missing : f.env i = none := by simpa [identityAt] using empty
  exact ⟨i,hit,missing,by simpa [Reflects,hit,missing] using matchName⟩

theorem Image.active {epoch} (h : Image a f u (some (s,epoch))) (ok : Valid ms f) :
    (f.heap.data s).isSome ∧ f.heap.epoch s = epoch ∧
      ∃ i, a.frame.env i = some u ∧ f.env i = some s ∧ i ∉ f.vacant := by
  obtain ⟨i,hit,matchName,full⟩ := h
  cases bound : f.env i with
  | none => simp [identityAt,bound] at full
  | some j =>
    simp [identityAt,bound] at full
    obtain ⟨rfl,rfl⟩ := full
    exact ⟨ok.live bound,rfl,i,hit,bound,by simpa [Reflects,hit,bound] using matchName⟩

theorem readonly {i} (r : canWrite ms i = false) :
    i ≠ 0 ∧ ms[i-1]? = some .shared := by
  cases i with
  | zero => simp [canWrite] at r
  | succ i =>
    have hit : ms[i]? = some .shared := by
      cases e : ms[i]? with
      | none => simp [canWrite,e] at r; contradiction
      | some m =>
        by_cases same : m = .shared
        · rw [same]
        · exact (Bool.ne_false_of_eq_true ((formal e).mpr same) r).elim
    exact ⟨Nat.succ_ne_zero _,hit⟩

/-- 同一帧内，不同的逻辑责任只能通过共享形参落在同一个物理槽上。
    一旦重叠，整个槽在余下的执行段中受保护。 -/
theorem Image.alias {k l} (one : Image a f u (some (s,k))) (two : Image a f v (some (s,l)))
    (ne : u ≠ v) (ok : Valid ms f) (later : Keeps ms f g) :
    k = l ∧ SameCell f g s ∧ ∃ i j, i ≠ j ∧ a.frame.env i = some u ∧ a.frame.env j = some v ∧
      ms[i-1]? = some .shared ∧ ms[j-1]? = some .shared ∧
      f.env i = some s ∧ f.env j = some s ∧ g.env i = some s ∧ g.env j = some s := by
  obtain ⟨_,e,i,atU,left,_⟩ := one.active ok
  obtain ⟨_,e',j,atV,right,_⟩ := two.active ok
  have diff : i ≠ j := by rintro rfl; rw [atU] at atV; cases atV; contradiction
  have l := Bool.eq_false_iff.mpr (fun w => diff (ok.unique w left right))
  have r := Bool.eq_false_iff.mpr (fun w => diff (ok.unique w right left).symm)
  exact ⟨e.symm.trans e',(later.borrow ok l left).2,i,j,diff,atU,atV,(readonly l).2,
    (readonly r).2,left,right,(later.borrow ok l left).1,(later.borrow ok r right).1⟩

variable {code : CheckedProcedures} {d n : Nat} {p : Procedure} {root last : Frame}
    {ops pre post : List Op} {ys : List Owner.Instr}

/-- 任意成功前缀，包括中断之前。在同一个切分点同时给出物理权限、名字守恒、
    E 的安全前缀和逻辑槽到物理身份的对应。 -/
theorem boundary (h : Verified code (n+1) d p root) (path : ExecutionPrefix p.code ops)
    (run : Paired code.items d (Verified code n (d+1)) root last ops ys)
    (cut : ops = pre ++ post) :
    ∃ f a zs, Walk code.items d (Verified code n (d+1)) root root pre f ∧
      Walk code.items d (Verified code n (d+1)) root f post last ∧
      Replay.run {} (pre.flatMap Op.effects) = some (a,zs) ∧ zs <+: ys ∧ Owner.SafeRun zs ∧
      Keeps p.modes root f ∧ Keeps p.modes f last ∧
      ∀ i, count f i = mark a.frame.env i + offset root {} pre i ∧
        (offset root {} pre i = 0 → Reflects f a i ∧
          ∀ u, a.frame.env i = some u → a.frame.table.live u ∧ Image a f u (identityAt f i)) := by
  have ready := h.entry.1.prepared.ready path
  obtain ⟨mid,c,zs,left,right,_,replay,part,safe,counts,agree⟩ := run.names cut (ready.front cut)
  have permitted := path.allOps (allowed h.member)
  rw [cut] at permitted
  have before := (walk reuse left h.entry.2.1 (fun _ m => permitted _ (List.mem_append_left _ m))).2
  have after := (walk reuse right before.valid (fun _ m => permitted _ (List.mem_append_right _ m))).2
  refine ⟨mid,c,zs,left,right,replay,part,safe,before,after,fun i => ⟨counts i,?_⟩⟩
  intro eq
  exact ⟨agree i eq,fun u name => ⟨(c.frame.owns.cover u).mpr ⟨i,name⟩,i,name,agree i eq,rfl⟩⟩

end Accord.Run.Access
