import Accord.Proof.AccessCells
import Accord.Proof.CallRoute
import Accord.Proof.BufferBalance

/-! L1 的逐步归纳。控制流测试只取走一个值，宿主调用只讨论解释器的模型。 -/
namespace Accord.Run
open Physical NameBalance

namespace Tracked
variable {root f g : Frame}

theorem clock (h : Tracked root f) (step : tick f = .ok g) : Tracked root g := by
  unfold tick at step
  split at step
  · contradiction
  cases step
  exact h.same rfl rfl rfl rfl rfl rfl

theorem test {c} (h : Tracked root f) (step : popCond f = .ok (c,g)) : Tracked root g := by
  unfold popCond at step
  obtain ⟨⟨n,u⟩,pop,eq⟩ := bind_ok step
  cases eq
  rw [popInt_shape pop]
  exact h.same rfl rfl rfl rfl rfl rfl

private theorem spawned {id src} (h : Tracked root f) (ok : launch f id src = .ok g) :
    Tracked root g ∧ Steps f g [] ∧
      (∀ ⦃ms⦄, Access.Valid ms f → Access.Keeps ms f g) := by
  unfold launch at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨_,_,last⟩ := bind_ok rest
  split at last
  · contradiction
  cases last
  exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl,fun _ hv => hv.same rfl rfl rfl rfl⟩

private theorem waited {id} (h : Tracked root f) (ok : waitTask f id = .ok g) :
    Tracked root g ∧ Steps f g [] ∧
      (∀ ⦃ms⦄, Access.Valid ms f → Access.Keeps ms f g) := by
  simp only [waitTask] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl,fun _ hv => hv.same rfl rfl rfl rfl⟩

theorem local_access {ps d op} {run : Evaluator} (h : Tracked root f)
    (localOp : ordinary op) (ok : executeOp ps d run f op = .ok g) :
    Tracked root g ∧ NameBalance.Local f g op ∧
      (∀ ⦃ms⦄, Access.Valid ms f → Lower.respects ms [] op → Access.Keeps ms f g) := by
  cases op
  case apply | invoke => contradiction
  case' text op => cases op
  case' mem i _ => cases i
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage =>
    obtain ⟨rootOK,step,k⟩ := h.storage_access ok
    exact ⟨rootOK,fun _ => step,fun _ hv _ => k hv⟩
  case elements => exact ⟨h.elements ok,fun _ => NameBalance.elements h ok,
    fun _ hv w => hv.elements w ok⟩
  case duplicate _ _ hint _ _ =>
    have hit := h.duplicate_exact ok hint
    exact ⟨hit.1,fun _ => hit.2,fun _ hv w => hv.duplicate h (by simpa [Lower.respects] using w) ok⟩
  case «seal» =>
    refine ⟨h.packCell ok,fun fit => Steps.ofHints fit (packed ok),?_⟩
    intro ms hv allow
    simp [Lower.respects] at allow
    exact hv.packed allow.1 (List.all_eq_true.mpr allow.2) ok
  case openCell =>
    refine ⟨h.unpackCell ok,fun fit => Steps.ofHints fit (unpacked ok),?_⟩
    intro ms hv allow
    simp [Lower.respects] at allow
    exact hv.unpack allow.1 (List.all_eq_true.mpr allow.2) ok
  case launch =>
    obtain ⟨rootOK,step,k⟩ := h.spawned ok
    exact ⟨rootOK,fun _ => step,fun _ hv _ => k hv⟩
  case fresh | acquire =>
    obtain ⟨valid,step,mem⟩ := h.memory_access ok trivial
    exact ⟨valid,(fun _ => by intro i; simpa [resident,Op.effects,net,change] using step i),
      fun _ hv w => mem hv (by simpa [Lower.respects,Access.Allowed] using w)⟩
  case read =>
    obtain ⟨valid,step,mem⟩ := h.memory_access ok trivial
    exact ⟨valid,fun _ => step.single,fun _ hv _ => mem hv trivial⟩
  case create | move | write =>
    obtain ⟨valid,step,mem⟩ := h.memory_access ok trivial
    exact ⟨valid,fun _ => step.single,fun _ hv w =>
      mem hv (by simpa [Lower.respects,Access.Allowed] using w)⟩
  case free =>
    obtain ⟨_,children,mem⟩ := bind_ok ok
    obtain ⟨valid,ready,empty⟩ := h.children_exact children
    obtain ⟨done,step,k⟩ := valid.memory_access mem ready
    refine ⟨done,fun _ => empty.append step.single,?_⟩
    intro ms hv w
    simp [Lower.respects] at w
    have first := hv.children w children
    exact first.trans (k first.valid w)
  case gather =>
    cases ok
    refine ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => .same rfl rfl,?_⟩
    intro ms hv w
    exact hv.untouched rfl (Access.fields w) (fun _ yes => yes) (fun _ _ => ⟨rfl,rfl,rfl⟩)
  case vacant =>
    split at ok
    · contradiction
    cases ok
    refine ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => Delta.single ?_,fun _ hv _ => hv.same rfl rfl rfl rfl⟩
    apply vacant_new <;> rfl
  all_goals
    repeat' first
    | contradiction
    | (cases ok; exact ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => .same rfl rfl,fun _ hv _ => hv.same rfl rfl rfl rfl⟩)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; cases eq
       exact ⟨(h.waited wait).1.same rfl rfl rfl rfl rfl rfl,fun _ => (h.waited wait).2.1,
         fun _ hv _ => let p := (h.waited wait).2.2 hv
                       p.trans (p.valid.same rfl rfl rfl rfl)⟩)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok ok
       clear ok
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; exact ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => .same rfl rfl,fun _ hv _ => hv.same rfl rfl rfl rfl⟩)

theorem local_exact {ps d op} {run : Evaluator} (h : Tracked root f)
    (localOp : ordinary op) (ok : executeOp ps d run f op = .ok g) :
    Tracked root g ∧ NameBalance.Local f g op :=
  let k := h.local_access localOp ok
  ⟨k.1,k.2.1⟩

theorem local_step {ps d op} {run : Evaluator} (h : Tracked root f)
    (localOp : ordinary op) (ok : executeOp ps d run f op = .ok g) :
    Tracked root g := (h.local_exact localOp ok).1

end Tracked

/-- 检查当前指令真正到达的子调用。失败的指令也会给出 Route，
    但只有成功的指令才提供供下一步使用的帧。 -/
theorem inspect_step {ps d sub root f} (op : Op) (h : Tracked root f)
    (next : Route.Children ps d sub) :
    Route ps d sub f op ∧ Keeps root (Acceptance.step ps d f op) := by
  cases op
  case invoke => exact Route.invoke_step h next
  case apply => exact Route.apply_step h next
  all_goals exact ⟨.basic rfl,fun _ => h.local_step rfl⟩

end Accord.Run
