import Accord.Proof.FrameState

/-! 实际帧上的权限。按物理槽比较身份，不要求共享形参使用相同的回放槽号。
    借读和对本帧不可见的对象都没有写者。其载荷、世代和子树必须同时保留。 -/
namespace Accord.Run.Access
open SHITalgebra Lower

variable {ms : List Passing} {f g r : Frame} {x y s : Nat}

theorem zero : canWrite ms 0 := by simp [canWrite]

theorem formal {m : Passing} {i} (pos : ms[i]? = some m) :
    canWrite ms (i+1) = true ↔ m ≠ .shared := by
  cases m <;> simp [canWrite,pos] <;> decide

def Fields (ms : List Passing) (xs : List (Nat × Ty)) : Prop :=
  ∀ ⦃x ty⦄, (x,ty) ∈ xs → ty.resource → canExport ms x

theorem fields {xs} (allowed : (ResultPorts.owners xs).all (canExport ms)) : Fields ms xs := by
  intro id ty mem yes
  exact List.all_eq_true.mp allowed id (List.mem_filterMap.mpr ⟨(id,ty),mem,by simp [yes]⟩)

/-- 每个有效名字指向活槽。可写名是该槽唯一可见的名字。
    函数返回列不能接管默认堆或共享形参。 -/
structure Valid (ms : List Passing) (f : Frame) : Prop where
  live : ∀ ⦃x s⦄, f.env x = some s → (f.heap.data s).isSome
  unique : ∀ ⦃x y s⦄, canWrite ms x → f.env x = some s → f.env y = some s → x = y
  outputs : Fields ms (f.bundle.getD [])

structure Protected (ms : List Passing) (f : Frame) (s : Nat) : Prop where
  live : (f.heap.data s).isSome
  readonly : ∀ ⦃x⦄, f.env x = some s → canWrite ms x = false

theorem Protected.ne (p : Protected ms f s) (writer : canWrite ms x) (atX : f.env x = some y) :
    s ≠ y := by
  rintro rfl
  rw [p.readonly atX] at writer
  contradiction

theorem Valid.protect (h : Valid ms f) (read : canWrite ms x = false) (name : f.env x = some s) :
    Protected ms f s := by
  refine ⟨h.live name,?_⟩
  intro y atY
  cases ex : canWrite ms y
  · rfl
  · have eq := h.unique ex atY name
    rw [eq,read] at ex; contradiction

structure SameCell (f g : Frame) (s : Nat) : Prop where
  data : g.heap.data s = f.heap.data s
  epoch : g.heap.epoch s = f.heap.epoch s
  children : g.trees[s]? = f.trees[s]?

theorem SameCell.trans (a : SameCell f g s) (b : SameCell g r s) : SameCell f r s :=
  ⟨b.data.trans a.data,b.epoch.trans a.epoch,b.children.trans a.children⟩

structure Keeps (ms : List Passing) (f g : Frame) : Prop where
  valid : Valid ms g
  binding : ∀ ⦃x⦄, canWrite ms x = false → g.env x = f.env x
  stable : ∀ ⦃s⦄, Protected ms f s → Protected ms g s ∧ SameCell f g s

theorem Keeps.trans (a : Keeps ms f g) (b : Keeps ms g r) : Keeps ms f r := by
  refine ⟨b.valid,fun _ rd => (b.binding rd).trans (a.binding rd),?_⟩
  intro s start
  obtain ⟨mid,left⟩ := a.stable start
  obtain ⟨done,right⟩ := b.stable mid
  exact ⟨done,left.trans right⟩

theorem Keeps.borrow (step : Keeps ms f g) (h : Valid ms f) (read : canWrite ms x = false)
    (name : f.env x = some s) : g.env x = some s ∧ SameCell f g s :=
  ⟨(step.binding read).trans name,(step.stable (h.protect read name)).2⟩

namespace Valid

theorem untouched (h : Valid ms f) (env : g.env = f.env) (outputs : Fields ms (g.bundle.getD []))
    (live : ∀ ⦃s⦄, (f.heap.data s).isSome → (g.heap.data s).isSome)
    (fixed : ∀ ⦃s⦄, Protected ms f s → SameCell f g s) : Keeps ms f g := by
  refine ⟨⟨?_,?_,outputs⟩,?_,?_⟩
  · rw [env]; exact fun _ _ atX => live (h.live atX)
  · rw [env]; exact h.unique
  · rw [env]; exact fun _ _ => rfl
  · intro s p
    exact ⟨⟨live p.live,by rw [env]; exact p.readonly⟩,fixed p⟩

theorem same (h : Valid ms f) (env : g.env = f.env) (heap : g.heap = f.heap)
    (trees : g.trees = f.trees) (bundle : g.bundle = f.bundle) : Keeps ms f g := by
  refine h.untouched env (bundle ▸ h.outputs) (by rw [heap]; exact fun _ x => x) ?_
  intro s _
  exact ⟨by rw [heap],by rw [heap],by rw [trees]⟩

theorem edit (h : Valid ms f) (w : canWrite ms x) (src : f.env x = some s)
    (env : g.env = f.env) (heap : g.heap = f.heap) (bundle : g.bundle = f.bundle)
    (elsewhere : ∀ i, i ≠ s → g.trees[i]? = f.trees[i]?) : Keeps ms f g := by
  refine h.untouched env (bundle ▸ h.outputs) (by rw [heap]; exact fun _ x => x) ?_
  intro i p
  exact ⟨by rw [heap],by rw [heap],elsewhere i (p.ne w src)⟩

theorem install {n : Nat} (h : Valid ms f) (w : canWrite ms x) (fresh : f.heap.data s = none)
    (env : g.env = put f.env x (some s)) (data : g.heap.data = put f.heap.data s (some n))
    (epoch : g.heap.epoch = f.heap.epoch) (bundle : g.bundle = f.bundle)
    (trees : ∀ i, i ≠ s → g.trees[i]? = f.trees[i]?) : Keeps ms f g := by
  have distinct {i j : Nat} (atI : f.env i = some j) : j ≠ s := by
    rintro rfl
    have live := h.live atI
    rw [fresh] at live; contradiction
  refine ⟨⟨?_,?_,bundle ▸ h.outputs⟩,?_,?_⟩
  · intro i j atI
    by_cases same : i = x
    · simp [same,env,put] at atI
      simp [data,put,← atI]
    simp [env,put,same] at atI
    simpa [data,put,distinct atI] using h.live atI
  · intro i j t write atI atJ
    rw [env] at atI atJ
    simp only [put] at atI atJ
    split at atI <;> split at atJ
    · exact ‹i = x›.trans ‹j = x›.symm
    · cases atI; exact False.elim (distinct atJ rfl)
    · cases atJ; exact False.elim (distinct atI rfl)
    · exact h.unique write atI atJ
  · intro i read
    have ne : i ≠ x := by rintro rfl; simp_all
    simp [env,put,ne]
  · intro i p
    have ne : i ≠ s := by
      rintro rfl
      have live := p.live
      rw [fresh] at live; contradiction
    have stable : SameCell f g i := ⟨by simp [data,put,ne],by rw [epoch],trees i ne⟩
    refine ⟨⟨by rw [stable.data]; exact p.live,?_⟩,stable⟩
    intro j atJ
    rw [env] at atJ
    by_cases written : j = x
    · simp [written,put,Ne.symm ne] at atJ
    exact p.readonly (by simpa [put,written] using atJ)

theorem retire (h : Valid ms f) (w : canWrite ms x) (src : f.env x = some s)
    (env : g.env = put f.env x none) (data : g.heap.data = put f.heap.data s none)
    (epoch : ∀ i, i ≠ s → g.heap.epoch i = f.heap.epoch i) (bundle : g.bundle = f.bundle)
    (trees : ∀ i, i ≠ s → g.trees[i]? = f.trees[i]?) : Keeps ms f g := by
  have old {i j} (atI : g.env i = some j) : f.env i = some j ∧ i ≠ x := by
    rw [env] at atI
    simp only [put] at atI
    split at atI
    · contradiction
    · exact ⟨atI,by assumption⟩
  refine ⟨⟨?_,?_,bundle ▸ h.outputs⟩,?_,?_⟩
  · intro i j atI
    obtain ⟨prev,other⟩ := old atI
    have ne : j ≠ s := by rintro rfl; exact other (h.unique w src prev).symm
    simpa [data,put,ne] using h.live prev
  · exact fun _ _ _ write one two => h.unique write (old one).1 (old two).1
  · intro i read
    have ne : i ≠ x := by rintro rfl; simp_all
    simp [env,put,ne]
  · intro i p
    have ne := p.ne w src
    have stable : SameCell f g i := ⟨by simp [data,put,ne],epoch i ne,trees i ne⟩
    exact ⟨⟨by rw [stable.data]; exact p.live,fun _ atI => p.readonly (old atI).1⟩,stable⟩

theorem move (h : Valid ms f) (wx : canWrite ms x) (wy : canWrite ms y)
    (env : g.env = Owner.transfer f.env x y) (heap : g.heap = f.heap)
    (trees : g.trees = f.trees) (bundle : g.bundle = f.bundle) : Keeps ms f g := by
  have write (i) : canWrite ms (Owner.swap x y i) = canWrite ms i := by
    unfold Owner.swap
    split <;> (try split) <;> grind
  have inv (i) : Owner.swap x y (Owner.swap x y i) = i := by
    simp only [Owner.swap]; split <;> split <;> grind
  rw [show Owner.transfer f.env x y = fun i => f.env (Owner.swap x y i) from rfl] at env
  refine ⟨⟨?_,?_,bundle ▸ h.outputs⟩,?_,?_⟩
  · rw [env,heap]; exact fun _ _ hit => h.live hit
  · rw [env]
    intro i j t allowed a b
    have eq := h.unique ((write i).trans allowed) a b
    exact (inv i).symm.trans ((congrArg (Owner.swap x y) eq).trans (inv j))
  · rw [env]
    intro i read
    simp only [Owner.swap]
    split <;> (try split) <;> grind
  · intro i p
    refine ⟨⟨by rw [heap]; exact p.live,?_⟩,⟨by rw [heap],by rw [heap],by rw [trees]⟩⟩
    rw [env]
    intro j hit
    exact (write j).symm.trans (p.readonly hit)

end Valid
end Accord.Run.Access
