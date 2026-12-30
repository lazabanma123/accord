import Accord.Proof.OpInputs

/-! 对实际调用之前的执行前缀推理。即使最后的调用失败，投影仍能回放到
    这条指令。所有堆实参在入口都恰好有一份责任，独占位置没有物理别名。 -/
namespace Accord.Run.Entry
open SHITalgebra Projection Acceptance NameBalance Input

variable {code : CheckedProcedures} {p : Procedure} {root f : Frame} {n d : Nat}
    {args : List Arg} {pre : List Op} {t : Token} {target : Option Nat}
    {fields : Option (List (Nat × Ty))} {slots : List Nat}

def Available (f : Frame) (args : List Arg) : Prop :=
  ∀ ⦃m x⦄, (m,x) ∈ args → m.heap → count f x = 1

private theorem costs (args : List Arg) (i : Nat) : net i (args.filterMap Passing.effect) ≤ 0 := by
  induction args with
  | nil => simp [net]
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    cases m <;> first | exact ih | simp [Passing.effect,net_cons,change,NameBalance.unit] <;> first | assumption | split <;> omega

private theorem available {a b ys}
    (ran : Replay.run a (Op.invoke t args target fields slots).effects = some (b,ys))
    (align : Aligned f a (Op.invoke t args target fields slots).effects) : Available f args := by
  have ready := needs ran align
  simp only [Op.effects,List.map_append] at ready
  have need := ready.left
  intro m x mem heap
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  obtain ⟨op,eff,want⟩ : ∃ op, Passing.effect (m,x) = some op ∧ requiresName op = some (x,1) := by
    cases m <;> first | contradiction | exact ⟨_,rfl,rfl⟩
  have used : touches (Op.invoke t args target fields slots).effects x :=
    ⟨op,List.mem_append_left _ (List.mem_filterMap.mpr ⟨(m,x),mem,eff⟩),1,want⟩
  have atMost : count f x ≤ 1 := by rw [align x used]; unfold mark; split <;> decide
  have ask : requiresName (Replay.eraseHint op) = some (x,1) := by cases op <;> exact want
  have one := need ((l.filterMap Passing.effect).map Replay.eraseHint) (Replay.eraseHint op)
    ((r.filterMap Passing.effect).map Replay.eraseHint) (by simp [eq,eff]) x 1 ask
  rw [erase_net] at one
  have := costs l x
  omega

private theorem physical {m x s}
    (hit : site f (m,x) = some s) : m.heap ∧ f.env x = some s.1 ∧ s.2 = m := by
  unfold site at hit
  split at hit
  · rename_i yes
    obtain ⟨j,atX,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨(Bool.and_eq_true_iff.mp yes).1,atX,rfl⟩
  contradiction

/-- 同名冲突由调用点核对排除。不同名字是否同槽，需使用本帧的写权限。 -/
theorem separated {ms} (valid : Access.Valid ms f) (ok : Access.Permit ms args target fields)
    (distinct : args.Pairwise CallCheck.Separate) :
    (args.filterMap (site f)).Pairwise Compatible := by
  apply List.pairwise_filterMap.mpr
  refine distinct.imp_of_mem ?_
  rintro ⟨m,x⟩ ⟨k,y⟩ left right ne u a v b eq
  obtain ⟨hm,nameX,p1⟩ := physical a
  obtain ⟨hk,nameY,p2⟩ := physical b
  rw [p1,p2]
  by_cases same : x = y
  · exact ne hm hk same
  rw [←eq] at nameY
  exact ⟨Bool.eq_false_iff.mpr fun ex => same (valid.unique ((ok.arg left).2 ex) nameX nameY),
    Bool.eq_false_iff.mpr fun ex => same (valid.unique ((ok.arg right).2 ex) nameY nameX).symm⟩

/-- 只要求这一步确实可能紧随已经走完的前缀。不假定调用能进入或返回。 -/
theorem prepare (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    (∃ q, code.items.find? (·.name == t.text) = some q ∧
      (args.map Prod.fst == q.modes && target.isSome == q.output.isSome) = true) ∧
      Available f args ∧ (args.filterMap (site f)).Pairwise Compatible := by
  have seen := next.allOps (code.calls _ h.member) (.invoke t args target fields slots) (by simp)
  have allow := next.allOps (Access.allowed h.member)
  have auth := Access.permit (allow (.invoke t args target fields slots) (by simp))
  obtain ⟨valid,_,_,_,invoke,counts⟩ := at_action h next before
  have live := available (f := f) invoke (fun i hit => by
    obtain ⟨act,mem,n,e⟩ := hit
    exact counts i (List.mem_map.mpr ⟨(i,n),List.mem_filterMap.mpr ⟨act,mem,e⟩,rfl⟩))
  simp only [CallCheck.check] at seen
  split at seen
  · contradiction
  rename_i q hit
  obtain ⟨sig,ok⟩ := Bool.and_eq_true_iff.mp seen
  exact ⟨⟨q,hit,sig⟩,live,separated valid auth (of_decide_eq_true ok)⟩

end Accord.Run.Entry
