import Accord.Proof.ReturnClaims
import Accord.Proof.SlotWalk

/-! 对需要共享堆的直接调用，保持实际的 0 号绑定。端口摘要只给出名字重数，
    区分活服务与空占位还需要操作对默认堆的权限。 -/
namespace Accord.Run.Entry
open ExitPorts NameBalance Physical

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure}
    {a f g : Frame} {args : List Input.Arg} {layout : Option ReturnCheck.Fields}

structure Preserved (a b : Frame) : Prop where
  name : b.env 0 = some 0
  data : b.heap.data 0 = a.heap.data 0
  fresh : 0 ∉ b.released

private theorem requires {q : Procedure} (modes : args.map Prod.fst = q.modes)
    (ports : ResultPorts.compatible (ReturnCheck.view q).layout layout)
    (cross : Cross q args layout) : crosses q := by
  have present : (ReturnCheck.first q.code).isSome = layout.isSome := by
    change ResultPorts.compatible (ReturnCheck.first q.code) layout = true at ports
    cases shape : ReturnCheck.first q.code <;> rw [shape] at ports <;>
      cases layout <;> first | contradiction | rfl
  rw [crosses,←modes,present,List.any_map]
  change (q.output.isSome || args.any (·.1.heap) || layout.isSome) = true
  rw [Bool.or_comm,←Bool.or_assoc]
  exact cross

theorem service {caller child done : Frame} {q : Procedure} {pre t dst slots}
    (parent : Access.Verified code (n+1) d p a)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args dst layout slots]))
    (pick : code.items.find? (·.name == t.text) = some q)
    (modes : args.map Prod.fst = q.modes)
    (entry : enter f args (Cross q args layout) = .ok (caller,child))
    (proof : Access.Verified code n (d+1) q (stamp child s!"Call {q.name}"))
    (ran : executeCode code.items (d+1) q.code (stamp child s!"Call {q.name}") = .ok done)
    (cross : Cross q args layout) : Preserved caller done := by
  have seen := next.allOps (code.results _ parent.member) (.invoke t args dst layout slots) (by simp)
  have base := (enter_mixed entry).2.root
  rw [ite_eq_left cross] at base
  have uses := requires modes (ReturnCheck.linked seen pick).2 cross
  have protect := (Bool.and_eq_true_iff.mp (code.exits _ proof.member)).1
  rw [protects,uses,Bool.not_true,Bool.false_or] at protect
  obtain ⟨tracked,_,_,stable⟩ := coverage proof ran
  obtain ⟨name,data,epoch⟩ := stable base protect
  obtain ⟨rest,mix⟩ := enter_mixed entry
  refine ⟨name,?_,(tracked.kept 0).mpr epoch⟩
  have eq : child.heap = caller.heap := by rw [rest,mix.heap,ite_eq_left cross]
  exact data.trans (congrArg (fun h => h.data 0) eq)

theorem root_present {cross : Bool} {output : Option Nat}
    (names : Exact args output cross g)
    (zero : 0 ∉ claims args output g) (base : cross → g.env 0 = some 0) :
    0 ∉ g.vacant := by
  have live := names.counts 0
  rw [List.count_eq_zero_of_not_mem zero] at live
  cases cross
  · exact (count_zero (show count g 0 = 0 from live)).2
  · obtain real|missing := count_one (show count g 0 = 1 from live)
    · exact real.2
    have eq := missing.1
    rw [base rfl] at eq
    contradiction

end Accord.Run.Entry
