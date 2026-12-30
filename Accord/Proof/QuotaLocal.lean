import Accord.Proof.QuotaObjects
import Accord.Proof.StorageSafety

/-! 从一条实际指令的资源证书推出分配额度守恒。子树的额度只在
    releaseChildren 完成时退还，之后才轮到根槽本身。 -/
namespace Accord.Run.Quota
open Physical Acceptance StorageSafety

variable {f g root : Frame} {ps : Array Procedure} {d : Nat} {op : Op}

private theorem refund {s parts} (child : f.trees[s]? = some parts)
    (env : g.env = f.env) (data : g.heap.data = f.heap.data)
    (trees : g.trees = f.trees.erase s)
    (paid : g.exec.remaining = f.exec.remaining.map (· + Stored.objects parts.toList)) :
    Balance f g := by
  refine ⟨s+1,fun n big => ?_⟩
  have eq := sum_change (u := unitCost f) (v := unitCost g) (s := s) (fun i ne => by
    simp [unitCost,trees,data,Std.HashMap.getElem?_erase,Ne.symm ne]) (n := n) big
  have count : sum (unitCost f) n = sum (unitCost g) n + Stored.objects parts.toList := by
    rw [unitCost,unitCost,trees,data,child] at eq
    simp [Stored.objects] at eq
    omega
  rw [total,total,paid,env,count]
  cases f.exec.remaining <;> simp <;> omega

theorem children {id label} (ok : releaseChildren f id label = .ok g) : Balance f g := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  cases bind : f.env id with
  | none =>
    simp [bind,Stored.objects] at eq
    rw [eq] at ok
    cases ok
    exact .same rfl rfl rfl rfl
  | some s =>
    cases parts : f.trees[s]? with
    | none =>
      simp [bind,parts,Stored.objects] at eq
      rw [eq] at ok
      cases ok
      exact .same rfl rfl rfl rfl
    | some xs =>
      simp only [bind,parts,Option.bind_some] at eq
      rw [eq] at ok
      split at ok
      · cases ok; exact refund parts rfl rfl rfl rfl
      contradiction

private theorem duplicate {src id label fromLabel} (bound : Tracked root f)
    (ok : Run.duplicate f src id label fromLabel = .ok g) : Balance f g := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok; exact .same rfl rfl rfl rfl
  obtain ⟨r,read,made⟩ := bind_ok ok
  obtain ⟨start,_,_,h⟩ := bound.memory_shape read trivial
  obtain ⟨_,_,_,k⟩ := start.memory_shape made trivial
  exact (h.balance trivial).trans (k.balance trivial)

theorem local_frame (same : Return.Local f g) (paid : g.exec.remaining = f.exec.remaining) :
    Balance f g := .same (by rw [same.env]) (by rw [same.heap]) same.trees paid

private theorem stable {xs} (h : Stable f g xs) : Balance f g :=
  local_frame h.toLocal h.remaining

private theorem schedule (h : Scheduling f g) : Balance f g := by
  rw [h.1]
  exact .same rfl rfl rfl rfl

theorem ordinary_step {a b : Projection.Replay.Cursor}
    (bound : Tracked root f) (plain : ordinary op) (reserved : ResourceCheck.reserved op)
    (effects : Effects f g op)
    (objects : AggregateSafety.Relevant op → AggregateSafety.Transfer f g a b op)
    (ok : step ps d f op = .ok g) : Balance f g := by
  cases op
  case apply | invoke => contradiction
  case elements | «seal» | openCell => exact transfer (objects trivial) reserved
  case storage => exact stable effects.1.1
  case launch | host => exact schedule effects.1
  case text t => cases t <;> first | exact stable effects | exact stable effects.1
  all_goals try exact stable effects
  case' mem i _ => cases i
  all_goals simp only [step,executeOp,bind_pure] at ok
  case vacant =>
    split at ok
    · contradiction
    cases ok
    exact .same rfl rfl rfl rfl
  case duplicate => exact duplicate bound ok
  case free =>
    obtain ⟨r,first,last⟩ := bind_ok ok
    obtain ⟨start,ready⟩ := bound.children first
    exact (children first).trans ((start.memory_shape last ready).2.2.2.balance trivial)
  case move =>
    apply (bound.memory_shape ok trivial).2.2.2.balance
    simpa [Permitted,ResourceCheck.reserved] using reserved
  all_goals exact (bound.memory_shape ok trivial).2.2.2.balance trivial

end Accord.Run.Quota
