import Accord.Proof.BeforeWalk

/-! 任务交接需要检查调用处的独占参数和接收列。 -/
namespace Accord.TaskSafety
open SHITalgebra Projection Run Run.Physical Acceptance NameBalance

export Run.Before (located verified_site tracked route handoff site)

variable {t : Token} {args : List (Passing × Nat)} {target : Option Nat}
    {outputs : Option (List (Nat × Ty))} {slots : List Nat} {x : Nat}

theorem exclusive_mentioned {m : Passing} (hit : (m,x) ∈ args) (heap : m.heap) (ex : m.exclusive) :
    x ∈ PortScan.mentioned (.invoke t args target outputs slots) := by
  simp only [PortScan.mentioned,Op.effects]
  cases m <;> first | contradiction | skip
  · exact List.mem_map.mpr ⟨(x,1),List.mem_filterMap.mpr ⟨.write x 0,
      List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hit,rfl⟩),rfl⟩,rfl⟩
  · exact List.mem_map.mpr ⟨(x,1),List.mem_filterMap.mpr ⟨.free x,
      List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hit,rfl⟩),rfl⟩,rfl⟩

theorem target_mentioned (name : x ∈ ResultPorts.targets target outputs)
    (fit : (Op.invoke t args target outputs slots).exactHandoff) :
    x ∈ PortScan.mentioned (.invoke t args target outputs slots) := by
  have creates : Owner.Instr.create x 0 0 ∈
      (Op.invoke t args target outputs slots).effects.map Replay.eraseHint := by
    simp only [Op.exactHandoff] at fit
    rw [fit]
    apply List.mem_append_right
    simp only [ResultPorts.targets,ResultPorts.owners_eq] at name
    exact List.mem_map.mpr ⟨x,name,rfl⟩
  obtain ⟨act,hit,eq⟩ := List.mem_map.mp creates
  simp only [PortScan.mentioned]
  refine List.mem_map.mpr ⟨(x,0),List.mem_filterMap.mpr ⟨act,hit,?_⟩,rfl⟩
  cases act <;> simp [Replay.eraseHint] at eq
  simp [requiresName,eq]

end Accord.TaskSafety
