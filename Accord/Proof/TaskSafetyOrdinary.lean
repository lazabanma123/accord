import Accord.Proof.TaskSafetyLocal

/-! 将每个实际等待项和普通指令执行后的静态候选配对。
    只有移动能改写已有句柄，同步完成或证实句柄所在分支未激活后才能删掉候选。 -/
namespace Accord.TaskSafety
open Run Run.Physical Acceptance

variable {a f g : Frame} {ms : List Passing} {P : Outside} {s : State} {op : Op}
    {table : Table} {k : Nat} {dep : Option Nat} {e : Link}

private theorem source_safe (plain : ordinary op) (safe : e.permits table op) :
    e.loan.all (keepName op) := by
  cases op
  case apply | invoke => contradiction
  case' mem i _ => cases i
  case write => cases e.loan <;> rfl
  all_goals simp only [Link.permits,Bool.and_eq_true] at safe; exact safe.2

private theorem handle_step (plain : ordinary op) (safe : e.permits table op)
    (survives : Survives f k op) (v : Visible P ms f k dep e)
    (empty : ∀ ids, op = .inactive ids → ∀ i ∈ ids, i ∈ f.vacant) :
    (Link.step table op e = some e ∧ keepName op e.handle) ∨
      ∃ y label, op = .mem (.move e.handle y) label := by
  cases op
  case apply | invoke => contradiction
  case' mem i _ => cases i
  case write => exact .inl ⟨rfl,rfl⟩
  case move label x y =>
    by_cases src : x = e.handle
    · exact .inr ⟨y,label,by rw [src]⟩
    simp [Link.permits] at safe
    exact .inl ⟨by simp [Link.step,src],by simp [keepName,Ne.symm src,safe.1]⟩
  case inactive ids =>
    refine .inl ⟨?_,rfl⟩
    rw [Link.step]
    split
    · rename_i test
      obtain ⟨active,mem⟩ := Bool.and_eq_true_iff.mp test
      exact (v.active active (empty ids rfl _ (List.contains_iff_mem.mp mem))).elim
    rfl
  case host spec active =>
    refine .inl ⟨?_,rfl⟩
    rw [Link.step]
    split
    · rename_i sync
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at sync
      obtain ⟨⟨yes,same⟩,present⟩ := sync
      have skip := survives yes (same.symm ▸ v.name)
      cases active with
      | none => contradiction
      | some x =>
        change x = e.handle at same
        simp [same] at skip
        exact (v.active (by simpa using present) skip).elim
    rfl
  all_goals simp only [Link.permits,Bool.and_eq_true] at safe; exact .inl ⟨rfl,safe.1⟩

private theorem existing {ps d run} (bound : Tracked a f) (plain : ordinary op)
    (pass : permits table s op) (ok : executeOp ps d run f op = .ok g)
    (stable : Access.Keeps ms f g) (counted : ∀ i ∈ PortScan.mentioned op, NameBalance.count f i ≤ 1)
    (hit : e ∈ s) (v : Visible P ms f k dep e) (survives : Survives f k op) :
    ∃ next, Link.step table op e = some next ∧ Visible P ms g k dep next := by
  have safe := permit_each pass hit
  have source := v.source.keep stable (source_safe plain safe)
    (fun _ keep => (local_kept bound plain keep ok).1)
  have inactive : ∀ ids, op = .inactive ids → ∀ i ∈ ids, i ∈ f.vacant := by
    rintro ids rfl
    simp only [executeOp] at ok
    split at ok
    · rename_i pass
      exact fun i hit => List.contains_iff_mem.mp (List.all_eq_true.mp pass i hit)
    contradiction
  rcases handle_step plain safe survives v inactive with ⟨step,keep⟩ | ⟨y,label,rfl⟩
  · obtain ⟨same,live⟩ := local_kept bound plain keep ok
    exact ⟨e,step,v.positive,same.trans v.name,fun use => live (v.active use),source,v.origin⟩
  have live := notVacant v.name (counted e.handle (by
    simp [PortScan.mentioned,Op.effects,PortScan.operands]))
  obtain ⟨name,noHole⟩ := local_move bound ok v.name live
  exact ⟨{e with handle := y, active := true},by simp [Link.step],
    by simpa using (Bool.and_eq_true_iff.mp pass).2,name,fun _ => noHole,source,v.origin⟩

theorem local_advance {ps d run} (h : Fits P ms s f) (bound : Tracked a f)
    (plain : ordinary op) (pass : permits table s op) (ok : executeOp ps d run f op = .ok g)
    (stable : Access.Keeps ms f g) (counted : ∀ i ∈ PortScan.mentioned op, NameBalance.count f i ≤ 1) :
    Fits P ms (advance table s op) g := by
  intro k dep m
  rcases basic (P := P) (ms := ms) pass plain ok m with ⟨old,survives⟩ | ⟨e,hit,v⟩
  · rcases h old with ⟨outside,shield,inputs⟩ | ⟨e,hit,v⟩
    · exact .inl ⟨outside,(stable.stable shield).1,fun _ eq => (stable.stable (inputs eq)).1⟩
    obtain ⟨next,step,vis⟩ := existing bound plain pass ok stable counted hit v survives
    exact .inr ⟨next,List.mem_append_left _ (List.mem_filterMap.mpr ⟨e,hit,step⟩),vis⟩
  exact .inr ⟨e,List.mem_append_right _ hit,v⟩

end Accord.TaskSafety
