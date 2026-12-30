import Accord.Proof.AccessWrites

/-! 对调用前已经存活且没有交出的槽，单凭出口的逐槽计数不足以排除
    新别名。利用入口的实际绑定、子过程的写权限和返回列的来源补上这一点。 -/
namespace Accord.Run.Access
open Lower

variable {ms : List Passing} {a b f g done : Frame} {args : List Input.Arg}
    {target : Option Nat} {outputs : Option (List (Nat × Ty))} {p : Procedure}

/-- 子帧没有写权限的对象不能作为所有者移出。默认堆也不能从其他列冒名返回。 -/
theorem cannot_export {s cross} (mix : MixedInputs f b args cross) (yes : cross)
    (run : Keeps (args.map Prod.fst) b done) (root : done.env 0 = some 0)
    (live : (f.heap.data s).isSome) (old : ¬Return.Handed f args s) : ¬Export args done s := by
  rintro ⟨i,send,atI⟩
  obtain ⟨nz,write⟩ := Bool.and_eq_true _ _ |>.mp send
  by_cases zeroSlot : s = 0
  · subst s
    have eq := run.valid.unique write atI root
    simp [eq] at nz
  obtain ⟨entry,_⟩ := hidden mix yes live old zeroSlot
  rw [(run.stable entry).1.readonly atI] at write
  contradiction

theorem returned (ha : Within f) (valid : Valid ms f) (allow : Permit ms args target outputs)
    (entry : enter f args (Cross p args outputs) = .ok (a,b))
    (send : p.output.all (canExport (args.map Prod.fst)))
    (run : Keeps (args.map Prod.fst) b done)
    (ok : leave a done args p.output target outputs = .ok g)
    (out : Return.Returned a done g args (Cross p args outputs)) :
    Keeps ms f g := by
  obtain ⟨rest,mix⟩ := enter_mixed entry
  rw [rest] at ok out
  have limits : Within {f with stack := a.stack} := ⟨ha.names,ha.data,ha.epochs⟩
  obtain ⟨writes,root⟩ := writeback limits send run.valid ok
  by_cases cross : Cross p args outputs
  case neg =>
    have localFrame := (out.isolated cross).1
    exact valid.same localFrame.env localFrame.heap localFrame.trees writes.bundle
  have shared := out.shared cross
  have oldName {i s} (live : (f.heap.data s).isSome) (old : ¬Return.Handed f args s)
      (atI : g.env i = some s) : f.env i = some s :=
    (writes.origin atI).resolve_right (cannot_export mix cross run (root cross) live old)
  refine ⟨⟨fun x s => shared.live x s,?_,?_⟩,?_,?_⟩
  · intro i j s w left right
    by_cases take : Return.Handed f args s ∨ f.heap.data s = none
    · obtain ⟨k,_,unique⟩ := shared.unique s (shared.live _ _ left) take
      exact (unique i left).symm.trans (unique j right)
    have old := not_or.mp take
    have live : (f.heap.data s).isSome := Option.isSome_iff_ne_none.mpr old.2
    exact valid.unique w (oldName live old.1 left) (oldName live old.1 right)
  · rw [writes.bundle]; exact valid.outputs
  · intro x read
    exact writes.binding (fun toX => Bool.noConfusion (read.symm.trans (allow.write toX)))
  · intro s start
    have old := allow.unhanded start
    have nz := start.ne zero (root_present entry cross)
    obtain ⟨first,cell⟩ := hidden mix cross start.live old nz
    have saved := (run.stable first).2
    have final : SameCell done g s := by
      constructor <;> first | rw [shared.heap] | rw [shared.treeTable]
    have intact := cell.trans (saved.trans final)
    exact ⟨⟨by rw [intact.data]; exact start.live,
      fun _ atX => start.readonly (oldName start.live old atX)⟩,intact⟩

end Accord.Run.Access
