import Accord.Proof.ElementAccess
import Accord.Interpreter.Memory
import Accord.Proof.StepSite

/-! 对照同一次容器操作前后的物理名字与 E 的责任。当前帧名字无物理别名时，
    六种操作都保持 Matches。配额、嵌套对象以及空列的物理证据来自实际执行。 -/
namespace Accord.Run.BufferProof
open SHITalgebra Projection

variable {p q : E.State} {f g : Frame} {block id : Nat} {ty : Ty}

/-- p 对应对象在帧中，q 对应对象在块中。两方向都不要求槽号相同。 -/
def Shift (p q : E.State) (id : Nat) (ty : Ty) : Prop :=
  if ty.resource then
    domain p id = true ∧ domain q id = false ∧ ∀ i, i ≠ id → p.env i = q.env i
  else p = q

theorem Shift.free (own : ty.resource) (step : p.advance [.free id] = some q) :
    Shift p q id ty := by
  obtain ⟨present,eq⟩ := free_names step
  simp only [Shift,own,ite_true]
  exact ⟨present,by simp [domain,eq,put],by intro i ne; simp [eq,put,ne]⟩

theorem Shift.create {s} (own : ty.resource) (step : q.advance [.create id s 0] = some p) :
    Shift p q id ty := by
  obtain ⟨absent,eq⟩ := create_names step
  simp only [Shift,own,ite_true]
  exact ⟨by simp [domain,eq,put],by simp [domain,absent],by intro i ne; simp [eq,put,ne]⟩

private theorem unchanged (h : Matches f p) (w : Within g) (env : f.env = g.env)
    (data : f.heap.data = g.heap.data) (vacant : f.vacant = g.vacant) : Matches g p :=
  ⟨w,by rw [← env,← vacant]; exact h.namesAgree,
    by rw [← vacant]; exact h.vacantUnique,by rw [← env,← vacant]; exact h.vacantOnly,
    by rw [← env,← data]; exact h.valid,by rw [← env]; exact h.unique⟩

private theorem other {i} (own : ty.resource) (sh : Shift p q id ty) (ne : i ≠ id) :
    domain p i = domain q i := by
  simp only [Shift,own,ite_true] at sh
  rw [domain,domain,sh.2.2 i ne]

private theorem vacancy (h : Matches f p) (w : Within g) (own : ty.resource)
    (sh : Shift p q id ty) (empty : id ∈ f.vacant) (used : f.vacant.erase id = g.vacant)
    (keep : Unchanged f g block) : Matches g q := by
  obtain ⟨env,data,_⟩ := keep
  have nodup := (List.perm_cons_erase empty).nodup_iff.mp h.vacantUnique
  rw [used,List.nodup_cons] at nodup
  refine ⟨w,?_,nodup.2,?_,by rw [← env,← data]; exact h.valid,by rw [← env]; exact h.unique⟩
  · intro i
    rw [← env]
    by_cases ne : i = id
    · subst i
      simp only [Shift,own,ite_true] at sh
      simp [sh.2.1,h.vacantOnly id empty,nodup.1]
    · rw [← other own sh ne,h.namesAgree,← used]
      simp [List.mem_erase_of_ne ne]
  · intro i mem
    rw [← env]
    rw [← used] at mem
    exact h.vacantOnly i (List.erase_subset mem)

private theorem unvacate (h : Matches g q) (w : Within f) (own : ty.resource)
    (sh : Shift p q id ty) (empty : id ∈ f.vacant) (used : f.vacant.erase id = g.vacant)
    (keep : Unchanged f g block) : Matches f p := by
  obtain ⟨env,data,_⟩ := keep
  have shift := sh
  simp only [Shift,own,ite_true] at shift
  have old := h.namesAgree id
  simp [shift.2.1] at old
  refine ⟨w,?_,?_,?_,by rw [env,data]; exact h.valid,by rw [env]; exact h.unique⟩
  · intro i
    rw [env]
    by_cases ne : i = id
    · subst i; simp [shift.1,empty]
    · rw [other own sh ne,h.namesAgree,← used]
      simp [List.mem_erase_of_ne ne]
  · rw [(List.perm_cons_erase empty).nodup_iff,used]
    exact List.nodup_cons.mpr ⟨old.2,h.vacantUnique⟩
  · intro i mem
    rw [env]
    by_cases ne : i = id
    · subst i; exact old.1
    exact h.vacantOnly i (used ▸ (List.mem_erase_of_ne ne).mpr mem : i ∈ g.vacant)

theorem InBlock.hide (into : InBlock f g block id ty) (sh : Shift p q id ty)
    (h : Matches f p) (w : Within g) : Matches g q := by
  obtain ⟨_,_,_,_,_,_,packed⟩ := into
  cases packed with
  | scalar _ plain _ same keep =>
    simp [Shift,plain] at sh
    subst q
    exact unchanged h w keep.1 keep.2.1 same
  | vacant own empty used keep => exact vacancy h w own sh empty used keep
  | object s _ own active same _ name _ gone _ _ names data _ _ =>
    have lift (i t) (hit : g.env i = some t) : i ≠ id ∧ f.env i = some t := by
      have ne : i ≠ id := by rintro rfl; rw [gone] at hit; contradiction
      exact ⟨ne,(names _ ne).trans hit⟩
    refine ⟨w,?_,by rw [← same]; exact h.vacantUnique,?_,?_,?_⟩
    · intro i
      rw [← same]
      by_cases eq : i = id
      · subst i
        simp only [Shift,own,ite_true] at sh
        simp [sh.2.1,gone,active]
      rw [← other own sh eq,h.namesAgree,names i eq]
    · intro i mem
      rw [← same] at mem
      have ne : i ≠ id := by rintro rfl; contradiction
      exact (names i ne).symm.trans (h.vacantOnly i mem)
    · intro i t hit
      obtain ⟨ne,old⟩ := lift i t hit
      have diff : t ≠ s := by rintro rfl; exact ne (h.unique i id t old name)
      rw [← data t diff]
      exact h.valid i t old
    · exact fun i j t a b => h.unique i j t (lift i t a).2 (lift j t b).2

theorem InBlock.restore (out : InBlock f g block id ty) (sh : Shift p q id ty)
    (h : Matches g q) (w : Within f) : Matches f p := by
  obtain ⟨_,_,_,_,_,_,packed⟩ := out
  cases packed with
  | scalar _ plain _ same keep =>
    simp [Shift,plain] at sh
    subst p
    exact unchanged h w keep.1.symm keep.2.1.symm same.symm
  | vacant own empty used keep => exact unvacate h w own sh empty used keep
  | object s _ own active same _ name payload _ free _ names data _ _ =>
    have lift (i t) (hit : f.env i = some t) (ne : i ≠ id) : t ≠ s ∧ g.env i = some t := by
      have old := (names i ne).symm.trans hit
      have live := h.valid i t old
      exact ⟨by rintro rfl; rw [free] at live; contradiction,old⟩
    refine ⟨w,?_,by rw [same]; exact h.vacantUnique,?_,?_,?_⟩
    · intro i
      by_cases eq : i = id
      · subst i
        simp only [Shift,own,ite_true] at sh
        simp [sh.1,name]
      rw [other own sh eq,h.namesAgree,names i eq,same]
    · intro i mem
      have ne : i ≠ id := by rintro rfl; contradiction
      rw [names i ne]
      exact h.vacantOnly i (same ▸ mem)
    · intro i t hit
      by_cases eq : i = id
      · subst i; cases Option.some.inj (hit.symm.trans name); simp [payload]
      obtain ⟨ne,old⟩ := lift i t hit eq
      rw [data t ne]
      exact h.valid i t old
    · intro i j t a b
      by_cases x : i = id <;> by_cases y : j = id
      · exact x.trans y.symm
      · subst i; exact ((lift j t b y).1 (Option.some.inj (a.symm.trans name))).elim
      · subst j; exact ((lift i t a x).1 (Option.some.inj (b.symm.trans name))).elim
      exact h.unique i j t (lift i t a x).2 (lift j t b y).2

def Projected (p q : E.State) : ElementOp → Prop
  | .append _ x ty => Shift p q x ty
  | .take _ x ty _ => Shift q p x ty
  | _ => p = q

private theorem empty {a b : Replay.Cursor} {xs}
    (ran : Replay.run a [] = some (b,xs)) : a.frame = b.frame := by
  rw [Replay.run] at ran
  cases ran
  rfl

theorem projected {a b : Replay.Cursor} {op l xs}
    (ran : Replay.run a (Op.elements op l).effects = some (b,xs)) :
    Projected a.frame b.frame op := by
  cases op
  case append block x ty =>
    by_cases own : ty.resource
    · simp only [Op.effects,own,ite_true] at ran
      unfold Replay.run at ran
      obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp ran
      simp [Replay.run] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact Shift.free own step
    · simp only [Op.effects,own] at ran
      simpa [Projected,Shift,own] using empty ran
  case take block x ty hint =>
    by_cases own : ty.resource
    · simp only [Op.effects,own,ite_true] at ran
      unfold Replay.run at ran
      obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp ran
      simp [Replay.run] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact Shift.create own step
    · simp only [Op.effects,own] at ran
      simpa [Projected,Shift,own] using (empty ran).symm
  all_goals exact empty ran

theorem Effect.matches {op} (ran : Effect f g op) (sh : Projected p q op)
    (h : Matches f p) (w : Within g) : Matches g q := by
  cases op
  case append => exact InBlock.hide ran sh h w
  case take => exact InBlock.restore ran sh h w
  all_goals change p = q at sh; subst q
  case relocate =>
    obtain ⟨_,_,_,_,_,_,_,_,_,env,vac,heap,_⟩ := ran
    exact unchanged h w env (by rw [heap]) vac
  case get =>
    obtain ⟨_,_,_,_,_,_,_,_,env,vac,heap,_⟩ := ran
    exact unchanged h w env (by rw [heap]) vac
  case set =>
    obtain ⟨_,_,_,_,_,_,_,_,_,held,same,_⟩ := ran
    exact unchanged h w held.1 held.2.1 same
  case swapLast =>
    obtain ⟨_,_,_,held,same,_⟩ := ran
    exact unchanged h w held.1 held.2.1 same

end Accord.Run.BufferProof

namespace Accord.Acceptance
open Run BufferProof

/-- 任意一次已完成的容器操作同时满足物理和静态后置条件。
    只有最后的 Matches 保持需要步前无别名匹配。 -/
theorem Site.elements {ps d sub root last pre op l post ys f g a b}
    (atOp : Site ps d sub root last pre (.elements op l) post ys f g a b) :
    Effect f g op ∧ Projected a.frame b.frame op ∧ (Matches f a.frame → Matches g b.frame) := by
  obtain ⟨_,_,_,ran,_⟩ := atOp.replay
  have actual := atOp.ran
  simp only [step,executeOp,bind_pure] at actual
  have concrete := effect atOp.left.last actual
  have abstract := projected ran
  exact ⟨concrete,abstract,fun before => concrete.matches abstract before atOp.right.first.toWithin⟩

end Accord.Acceptance