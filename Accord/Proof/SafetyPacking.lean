import Accord.Proof.SafetyEntry
import Accord.Proof.AggregateSafetyReady

/-! 在任何受检装入点，普通字段已初始化，可写资源与外层容器、
    默认堆槽和等待任务分离。结论在下一条指令执行之前成立。 -/
namespace Accord.Run.Safety
open Acceptance Entry AggregateSafety

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f : Frame} {d : Nat} {op : Op}

def Packing (f : Frame) : Op → Prop
  | .seal box fields => ∀ s, f.env box = some s → ∀ z ∈ fields, CanPack f s z.1 z.2
  | .elements (.append box x t) _ => ∀ s, f.env box = some s → CanPack f s x t
  | _ => True

private theorem field_ready {ms : List Passing} {box s x : Nat} {ty : Ty}
    (valid : Access.Valid ms f) (dst : f.env box = some s)
    (known : if ty.resource then f.env 0 = some 0 else (f.vars[x]?).isSome)
    (resource : ty.resource → Lower.canWrite ms x ∧ x ≠ box ∧ x ≠ 0 ∧ Memory.Idle f x false) :
    CanPack f s x ty := by
  unfold CanPack
  split <;> rename_i kind
  · obtain ⟨write,apart,nonzero,idle⟩ := resource kind
    rw [ite_eq_left kind] at known
    intro j found
    refine ⟨?_,?_,TaskSafety.clear idle found⟩
    · rintro rfl
      exact apart (valid.unique write found dst)
    rintro rfl
    exact nonzero (valid.unique write found known)
  rwa [ite_eq_right kind] at known

theorem Entered.packing (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f)
    (distinct : Presence.valid op)
    (tasks : TaskSafety.Allowed (TaskSafety.infer program.code.items) f op) :
    Packing f op := by
  have h := entered.checked
  obtain ⟨pre,next,walk,route,permit,keeps⟩ := Before.verified_site h.verified here
  have valid := (Before.site h.verified h.depth here).1
  have reserved := next.allOps (program.safety.roots p h.verified.member) op (by simp)
  cases op <;> try exact True.intro
  case «seal» box fields =>
    have inputs := pack_inputs (fields := fields) h.verified next walk (fun _ => rfl)
    simp [Lower.respects,Presence.valid,ResourceCheck.reserved] at permit distinct reserved
    intro s dst
    rintro ⟨x,t⟩ atField
    refine field_ready valid dst (inputs (x,t) atField) ?_
    intro owner
    have mem : x ∈ ResultPorts.owners fields :=
      List.mem_filterMap.mpr ⟨(x,t),atField,by simp [owner]⟩
    exact ⟨permit.2 x mem,fun e => distinct.2 (e ▸ mem),
      fun e => reserved (e ▸ mem),tasks x mem⟩
  case elements o l =>
    cases o <;> try exact True.intro
    rename_i box x ty
    have inputs := pack_inputs (fields := [(x,ty)]) h.verified next walk (fun _ => rfl)
    intro s dst
    refine field_ready valid dst (inputs (x,ty) (.head _)) ?_
    intro owner
    simp [Lower.respects,Presence.valid,ResourceCheck.reserved,owner] at permit distinct reserved
    exact ⟨permit.2,Ne.symm distinct.2,reserved,tasks owner⟩

end Accord.Run.Safety
