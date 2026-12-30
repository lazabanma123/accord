import Accord.IR.TaskSafety
import Accord.Proof.InputLocal

/-! 等待项携带的名字必须继续指向原来的实际槽。占位沿用每步已有的
    Activation 上界。活跃的移动则用名字责任差排除占位移动的分支。 -/
namespace Accord.TaskSafety
open Run Run.Entry Run.Physical Acceptance

variable {a f g : Frame} {x : Nat} {op : Op}

private theorem single {y : Nat} {ty : Ty} (h : (!ty.resource || x != y) = true) :
    x ∉ ResultPorts.owners [(y,ty)] := by
  cases hr : ty.resource <;> simp [ResultPorts.owners,hr] at h ⊢
  exact h

private theorem notAdded (plain : ordinary op) (allowed : keepName op x) (holes : List Nat) :
    x ∉ Activation.added holes op := by
  cases op
  case apply | invoke => contradiction
  case' mem i _ => cases i
  case' elements i _ => cases i
  all_goals try exact single allowed
  all_goals simp [Activation.added,Activation.moved,Activation.inheritFrom,keepName] at allowed ⊢
  all_goals grind

private theorem skipped {fs : List (Nat × Ty)} {y ty}
    (miss : x ∉ ResultPorts.owners fs) (mem : (y,ty) ∈ fs) (res : ty.resource) : x ≠ y := by
  rintro rfl
  exact miss (List.mem_filterMap.mpr ⟨(x,ty),mem,by simp [res]⟩)

def Preserves (f g : Frame) (keep : Nat → Prop) :=
  g.pending = f.pending ∧ ∀ x, keep x → g.env x = f.env x

theorem Preserves.same {keep} (jobs : g.pending = f.pending) (env : g.env = f.env) :
    Preserves f g keep := ⟨jobs,fun x _ => congrFun env x⟩

theorem storage_preserved {op} (ok : storageOp f op = .ok g) : g.pending = f.pending ∧ g.env = f.env := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  rw [pop_shape one] at rest
  clear ok
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; exact ⟨rfl,rfl⟩)
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro rest
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k; exact ⟨rfl,rfl⟩)
    | split at rest

theorem packed_preserved {root fields}
    (ok : sealCell f root fields = .ok g) : Preserves f g (· ∉ ResultPorts.owners fields) := by
  unfold sealCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,_⟩,fold,eq⟩ := bind_ok rest
  cases eq
  change Preserves f b (· ∉ ResultPorts.owners fields)
  refine fold_ok (fun z : Frame × Array Stored => Preserves f z.1 (· ∉ ResultPorts.owners fields)) (.same rfl rfl) fold ?_
  rintro ⟨id,ty⟩ mem ⟨b,parts⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · cases one; exact hb
    · contradiction
  rename_i owns
  split at one
  · cases one; exact hb
  obtain ⟨⟨_,_⟩,part,eq⟩ := bind_ok one
  cases eq
  unfold sealField at part
  obtain ⟨_,_,k⟩ := bind_ok part
  repeat' first | contradiction | split at k
  cases k
  refine ⟨hb.1,fun y miss => ?_⟩
  have ne := skipped miss mem (by simpa using owns)
  exact Eq.trans (by simp [SHITalgebra.put,ne]) (hb.2 y miss)

theorem unpacked_preserved {root fields}
    (ok : openCell f root fields = .ok g) : Preserves f g (· ∉ ResultPorts.owners fields) := by
  unfold openCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  obtain ⟨⟨b,_⟩,fold,eq⟩ := bind_ok rest
  cases eq
  change Preserves f b (· ∉ ResultPorts.owners fields)
  refine fold_ok (fun z : Frame × Subarray Stored => Preserves f z.1 (· ∉ ResultPorts.owners fields)) (.same rfl rfl) fold ?_
  rintro ⟨id,ty⟩ mem ⟨b,parts⟩ hb t one
  dsimp only at one
  repeat' first | contradiction | split at one
  all_goals cases one; try exact hb
  all_goals
    refine ⟨hb.1,fun y miss => ?_⟩
    have ne := skipped miss mem (by grind)
    exact Eq.trans (by simp [SHITalgebra.put,ne]) (hb.2 y miss)

theorem elements_preserved {op l}
    (ok : Run.elements f op l = .ok g) : Preserves f g (fun x => keepName (.elements op l) x) := by
  unfold Run.elements at ok
  split at ok
  rename_i block offset what
  split at ok
  all_goals try contradiction
  obtain ⟨i,src,rest⟩ := bind_ok ok
  clear ok
  cases op <;> dsimp only at rest what <;> cases what
  case relocate.refl =>
    split at rest
    all_goals try contradiction
    obtain ⟨_,_,eq⟩ := bind_ok rest
    repeat' first | contradiction | split at eq
    cases eq; exact .same rfl rfl
  case get.refl | set.refl | swapLast.refl =>
    repeat' first | contradiction | split at rest
    cases rest; exact .same rfl rfl
  case append.refl =>
    repeat' first | contradiction | split at rest
    obtain ⟨b,one,eq⟩ := bind_ok rest
    cases bs : b.trees[i]? with
    | none => rw [bs] at eq; contradiction
    | some xs =>
      rw [bs] at eq
      obtain ⟨_|⟨_,_|_⟩⟩ := xs
      · contradiction
      · cases eq
        have prev := packed_preserved one
        exact ⟨prev.1,fun i ok => prev.2 i (single ok)⟩
      · contradiction
  case take.refl =>
    repeat' first | contradiction | split at rest
    all_goals
      obtain ⟨b,one,eq⟩ := bind_ok rest
      cases eq
      have prev := unpacked_preserved one
      exact ⟨prev.1,fun i ok => prev.2 i (single ok)⟩

private theorem waited {id} (ok : waitTask f id = .ok g) : g.env = f.env := by
  simp only [waitTask] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals cases rest; rfl

private theorem stable {ps d run} (bound : Tracked a f) (plain : ordinary op)
    (allowed : keepName op x) (ok : executeOp ps d run f op = .ok g) : g.env x = f.env x := by
  cases op
  case apply | invoke => contradiction
  case' text op => cases op
  case' mem i _ => cases i
  case' floating _ op => cases op
  all_goals try simp only [executeOp,bind_pure] at ok
  case storage => rw [(storage_preserved ok).2]
  case elements => exact (elements_preserved ok).2 _ allowed
  case «seal» => exact (packed_preserved ok).2 _ (by simpa [keepName] using allowed)
  case openCell => exact (unpacked_preserved ok).2 _ (by simpa [keepName] using allowed)
  case launch =>
    unfold launch at ok
    obtain ⟨_,_,rest⟩ := bind_ok ok
    obtain ⟨_,_,last⟩ := bind_ok rest
    split at last
    · contradiction
    cases last; rfl
  case duplicate =>
    unfold Run.duplicate at ok
    split at ok
    · cases ok; rfl
    obtain ⟨r,read,made⟩ := bind_ok ok
    obtain ⟨start,_,_,h⟩ := bound.memory_shape read trivial
    obtain ⟨_,_,_,k⟩ := start.memory_shape made trivial
    simp [keepName] at allowed
    rw [k.env,h.env]
    simp [SHITalgebra.put,allowed]
  case fresh | acquire | create =>
    rw [(bound.memory_shape ok trivial).2.2.2.env]
    simp [keepName] at allowed
    simp [SHITalgebra.put,allowed]
  case read | write => rw [(bound.memory_shape ok trivial).2.2.2.env]
  case move =>
    simp [keepName] at allowed
    rcases (bound.memory_shape ok trivial).2.2.2.env with same|moved
    · rw [same]
    simp [moved,SHITalgebra.Owner.transfer,SHITalgebra.Owner.swap,allowed.1,allowed.2]
  case free label id =>
    obtain ⟨_,first,m⟩ := bind_ok ok
    obtain ⟨start,ready,_⟩ := bound.children_exact first
    have shape := (start.memory_shape m ready).2.2.2
    obtain ⟨_,eq⟩ := releaseChildren_exact f id label
    rw [eq] at first
    split at first
    · cases first
      rcases shape.env with same|freed
      · rw [same]
      simp [keepName] at allowed
      simp [freed,SHITalgebra.put,allowed]
    contradiction
  all_goals
    repeat' first
    | contradiction
    | (cases ok; rfl)
    | (obtain ⟨_,wait,eq⟩ := bind_ok ok; cases eq; exact congrFun (waited wait) x)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok ok
       clear ok
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; rfl)

theorem local_kept {ps d run} (bound : Tracked a f) (plain : ordinary op)
    (allowed : keepName op x) (ok : executeOp ps d run f op = .ok g) :
    g.env x = f.env x ∧ (x ∉ f.vacant → x ∉ g.vacant) := by
  refine ⟨stable bound plain allowed ok,?_⟩
  intro live m
  exact ((Entry.basic bound plain ok).effect.vacant m).elim live (notAdded plain allowed _)

theorem local_move {ps d run y k label} (bound : Tracked a f)
    (ok : executeOp ps d run f (.mem (.move x y) label) = .ok g)
    (name : f.env x = some k) (live : x ∉ f.vacant) :
    g.env y = some k ∧ y ∉ g.vacant := by
  simp only [executeOp,bind_pure] at ok
  obtain ⟨_,delta,_,shape⟩ := bound.memory_shape ok trivial
  have dest : y ∉ f.vacant := by
    intro m
    simp only [Run.memory,List.contains_iff_mem.mpr m,↓reduceIte] at ok
    contradiction
  have active : y ∉ g.vacant := by
    intro m
    have new := (shape.holes m).resolve_left dest
    simp [Activation.moved,Activation.inheritFrom,live] at new
  refine ⟨?_,active⟩
  rcases shape.env with same|moved
  · by_cases eq : y = x
    · rw [same,eq,name]
    have hi := delta y
    simp [NameBalance.count,same,List.count_eq_zero_of_not_mem active,
      List.count_eq_zero_of_not_mem dest,NameBalance.change,NameBalance.unit,eq] at hi
    omega
  by_cases eq : y = x <;> simp [moved,SHITalgebra.Owner.transfer,SHITalgebra.Owner.swap,eq,name]

end Accord.TaskSafety
