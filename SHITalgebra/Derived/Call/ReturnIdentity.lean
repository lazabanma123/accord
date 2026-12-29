import SHITalgebra.Derived.Call.WriteSet
import SHITalgebra.Derived.Algebra.Inverse
import SHITalgebra.Core.E.Program

/-! 同槽重建可以恢复整槽检查的入口，却不能提供原实例归还契约。 -/
namespace SHITalgebra.Owner.ReturnIdentity
open Observation
open Algebra (denote)

private theorem back {f : Frame []} {xs : List Instr} (path : Path f.env xs f.env) :
    f.advance xs = some f := by
  obtain ⟨t,ran⟩ := (path_iff f.owns xs).mp path
  let g : Frame [] := ⟨f.env,t,f.owns.after_eval ran,fun a _ =>
    (frame_effect ran).2 a (f.covers a (by simp))⟩
  have eq : g = f := Frame.same_frame rfl (by simp)
  exact (show f.advance xs = some g from Frame.advance_iff.mpr ran).trans (congrArg some eq)

-- 任意整槽后段（包括分支、循环和调用）的接受条件不变。
theorem sameTail {f g : Frame []} {x : Name} {s : Slot} (bound : f.env x = some s)
    (v : Nat) (tail : E.Program) :
    E.Member f (.seq (.branch (.block [.write x v])
      (.block [.free x,.create x s v])) tail) g ↔ E.Member f tail g := by
  let before : Algebra.State := ⟨f.env, f.table, f.owns⟩
  have freed : Step f.env (.free x) (put f.env x none) := ⟨by simp [bound],rfl⟩
  obtain ⟨t,ran⟩ := (step_iff f.owns _).mp freed
  let gap : Algebra.State := ⟨_,t,f.owns.after_eval ran⟩
  have forward : (denote [.free x]).graph before gap := ⟨_,freed,rfl⟩
  have restore := (Algebra.create_converse gap before x s v).mpr ⟨forward,bound⟩
  have replace : f.advance [.free x,.create x s v] = some f := back ⟨_,freed,restore⟩
  have write : f.advance [.write x v] = some f := back ⟨_,⟨by simp [bound],rfl⟩,rfl⟩
  rw [E.seq_iff]
  simp [E.Member,E.build,write,replace,E.same]

-- 只要发生同槽重建，即使数据与槽号都相同，扩大可写集合也补不回原实例。
theorem replaced {f : Frame []} {p : RecursiveCall.Site} {s : Slot} {h k : Heap}
    {e : Env} {v : Nat} (bound : f.env p.name = some s)
    (ran : evalWith Heap.step f.env h [.free p.name,.create p.name s v] = some (e,k)) :
    k.epoch s = h.epoch s + 1 ∧ ¬SameReturn.Returned f p s h k ∧
      ∀ slots, ¬WriteSet.Bound f slots h k := by
  have next : k.epoch s = h.epoch s + 1 := by
    cases hit : h.data s <;>
      simp [evalWith,lower,resolve,bound,execute,Heap.step,Heap.lookup,hit,Heap.applyAt,put] at ran
    rw [← ran.2]
    simp [put]
  have changed : k.epoch s ≠ h.epoch s := by omega
  exact ⟨next,fun ok => changed ok.identity,
    fun _ ok => changed (ok.identity s ((f.owns.cover s).mpr ⟨_,bound⟩))⟩

end SHITalgebra.Owner.ReturnIdentity
