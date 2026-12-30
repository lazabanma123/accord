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
    Tracked root g ∧ Steps f g [] := by
  unfold launch at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨_,_,last⟩ := bind_ok rest
  split at last
  · contradiction
  cases last
  exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl⟩

private theorem waited {id} (h : Tracked root f) (ok : waitTask f id = .ok g) :
    Tracked root g ∧ Steps f g [] := by
  simp only [waitTask] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; exact ⟨h.same rfl rfl rfl rfl rfl rfl,.same rfl rfl⟩

theorem local_exact {ps d op} {run : Evaluator} (h : Tracked root f)
    (localOp : ordinary op) (ok : executeOp ps d run f op = .ok g) :
    Tracked root g ∧ NameBalance.Local f g op := by
  cases op
  case apply | invoke => contradiction
  case' text op => cases op
  case' mem i _ => cases i
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage => exact ⟨(h.storage_exact ok).1,fun _ => (h.storage_exact ok).2⟩
  case elements => exact ⟨h.elements ok,fun _ => NameBalance.elements h ok⟩
  case duplicate _ _ hint _ _ =>
    have hit := h.duplicate_exact ok hint
    exact ⟨hit.1,fun _ => hit.2⟩
  case «seal» =>
    exact ⟨h.packCell ok,fun fit => Steps.ofHints fit (packed ok)⟩
  case openCell =>
    exact ⟨h.unpackCell ok,fun fit => Steps.ofHints fit (unpacked ok)⟩
  case launch => exact ⟨(h.spawned ok).1,fun _ => (h.spawned ok).2⟩
  case fresh | acquire =>
    obtain ⟨valid,step⟩ := h.memory_exact ok trivial
    exact ⟨valid,fun _ => by intro i; simpa [resident,Op.effects,net,change] using step i⟩
  case create | move | read | write =>
    obtain ⟨valid,step⟩ := h.memory_exact ok trivial
    exact ⟨valid,fun _ => step.single⟩
  case free =>
    obtain ⟨_,children,mem⟩ := bind_ok ok
    obtain ⟨valid,ready,empty⟩ := h.children_exact children
    obtain ⟨done,step⟩ := valid.memory_exact mem ready
    exact ⟨done,fun _ => empty.append step.single⟩
  case vacant =>
    split at ok
    · contradiction
    cases ok
    refine ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => Delta.single ?_⟩
    apply vacant_new <;> rfl
  all_goals
    repeat' first
    | contradiction
    | (cases ok; exact ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => .same rfl rfl⟩)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; cases eq
       exact ⟨(h.waited wait).1.same rfl rfl rfl rfl rfl rfl,fun _ => (h.waited wait).2⟩)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok ok
       clear ok
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; exact ⟨h.same rfl rfl rfl rfl rfl rfl,fun _ => .same rfl rfl⟩)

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