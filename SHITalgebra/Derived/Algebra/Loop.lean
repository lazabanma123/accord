import SHITalgebra.Derived.Algebra.Obligations
import SHITalgebra.Derived.Algebra.Join

/-! 固定所有者帧后，依赖越多、分配资格越少，检查入口越保守。
本模块只试验循环入口的选择，不更改 Flow.build。 -/
namespace SHITalgebra.E.Dep.Flow
open Renew (Cursor OK)

def obligations (s : Cursor) : Obligations Slot :=
  Obligations.ofLists s.links s.allocators

variable {s u v l r t : Cursor} {p : Code}

theorem obligations_le :
    obligations s ≤ obligations u ↔
      (∀ e ∈ s.links, e ∈ u.links) ∧ (∀ x ∈ u.allocators, x ∈ s.allocators) :=
  Obligations.le_iff

theorem balanced_iff : Balanced s u ↔ s.frame = u.frame ∧ obligations s = obligations u := by
  have eq : obligations s = obligations u ↔ _ := le_antisymm_iff
  rw [eq,obligations_le,obligations_le]
  unfold Balanced
  grind

theorem joined_iff : Joined s l r ↔
    s.frame = l.frame ∧ s.frame = r.frame ∧ obligations s = obligations l ⊔ obligations r := by
  unfold obligations
  rw [Obligations.sup_iff]
  exact ⟨fun h => ⟨h.left,h.right,h.books.edge,h.books.provider⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem obligations_join (eq : l.frame = r.frame) :
    obligations (join l r) = obligations l ⊔ obligations r :=
  (joined_iff.mp (joined eq)).2.2

theorem join_le (eq : l.frame = r.frame) :
    obligations (join l r) ≤ obligations s ↔
      obligations l ≤ obligations s ∧ obligations r ≤ obligations s := by
  rw [obligations_join eq,sup_le_iff]

-- 现有回边要求严格不动点。两个满足它的入口合并后仍满足它。
theorem loop_join (left : OK l) (right : OK r) (eq : l.frame = r.frame)
    (one : build l (.loop p) = some l) (two : build r (.loop p) = some r) :
    build (join l r) (.loop p) = some (join l r) := by
  obtain ⟨t,pass,_⟩ := join_forward left right eq one two
  rw [((loop_iff (join_ok left right eq)).mp pass).1] at pass
  exact pass

-- 两次检查都成功时，相同帧上更保守的入口得到更保守的出口。
-- 含循环时不能从一侧成功推出另一侧成功。
theorem build_order (initial : OK s) (other : OK t) (eq : s.frame = t.frame)
    (le : obligations s ≤ obligations t)
    (one : build s p = some u) (two : build t p = some v) :
    u.frame = v.frame ∧ obligations u ≤ obligations v := by
  have h : Joined t s t := joined_iff.mpr ⟨eq.symm,rfl,(sup_eq_right.mpr le).symm⟩
  obtain ⟨z,pass,out⟩ := h.forward other initial other one two
  have same := Option.some.inj (pass.symm.trans two)
  subst z
  exact ⟨out.left.symm,sup_eq_right.mp (joined_iff.mp out).2.2.symm⟩

-- 循环入口必须覆盖零轮和每次回跳。出口回到入口帧，允许其义务更少。
structure Invariant (s : Cursor) (p : Code) (t : Cursor) : Prop where
  good : OK t
  frame : s.frame = t.frame
  entry : obligations s ≤ obligations t
  back : ∃ v, build t p = some v ∧ v.frame = t.frame ∧ obligations v ≤ obligations t

-- 复用为更保守入口 t 证明的结论。实际入口 s 的绑定相同，旧依赖均在 t 中。
theorem Safe.restrict {q : Plan} (pass : Safe t u q) (eq : s.frame = t.frame)
    (le : obligations s ≤ obligations t) : Safe s u q := by
  intro heap ops done wf entry seen
  obtain ⟨m,last,result,post⟩ := pass wf (entry.trans (congrArg _ eq)) seen
  refine ⟨m,last,⟨⟨?_,?_⟩,?_,result.proj,result.safe,result.good⟩,post⟩
  · rw [eq]; exact result.advance
  · intro c parent edge
    rw [eq]
    exact result.kept ((obligations_le.mp le).1 _ edge)
  · rw [eq]; exact result.ran

theorem Invariant.safe (h : Invariant s p t) : Safe s t (.loop p.plan) := by
  obtain ⟨out,body,eq,le⟩ := h.back
  have round := (sound h.good body).widen h.good eq
    (fun _ _ e => (obligations_le.mp le).1 _ e)
  exact (round.loop h.good).restrict h.frame h.entry

theorem strict_invariant (initial : OK s) (pass : build s (.loop p) = some s) :
    Invariant s p s := by
  obtain ⟨_,out,body,balanced⟩ := (loop_iff initial).mp pass
  obtain ⟨eq,same⟩ := balanced_iff.mp balanced
  exact ⟨initial,rfl,le_rfl,out,body,eq.symm,same.ge⟩

-- 若从原入口能完整检查一轮，任何合法循环入口都至少要覆盖这两个状态。
theorem Invariant.lower_bound (h : Invariant s p t) (initial : OK s)
    (first : build s p = some u) :
    s.frame = u.frame ∧ obligations (join s u) ≤ obligations t := by
  obtain ⟨v,body,eq,le⟩ := h.back
  obtain ⟨frames,order⟩ := build_order initial h.good h.frame h.entry first body
  have same := h.frame.trans (frames.trans eq).symm
  exact ⟨same,(join_le same).mpr ⟨h.entry,order.trans le⟩⟩

-- 两个能覆盖同一入口的循环不变量，其汇合仍能覆盖这个入口和回边。
theorem Invariant.join (a : Invariant s p l) (b : Invariant s p r) :
    Invariant s p (Flow.join l r) := by
  have eq := a.frame.symm.trans b.frame
  obtain ⟨u,one,left,leA⟩ := a.back
  obtain ⟨v,two,right,leB⟩ := b.back
  obtain ⟨w,pass,out⟩ := join_forward a.good b.good eq one two
  obtain ⟨frames,sets⟩ := balanced_iff.mp out
  refine ⟨join_ok a.good b.good eq,a.frame,?_,w,pass,frames.trans left,?_⟩
  · rw [obligations_join eq]
    exact a.entry.trans le_sup_left
  · rw [sets,obligations_join (left.trans (eq.trans right.symm)),obligations_join eq]
    exact sup_le_sup leA leB

-- 只读已生成的有限清单。检查出口的边是否都被入口覆盖，入口资格是否仍可用。
def included (s t : Cursor) : Bool :=
  s.links.all t.links.contains && t.allocators.all s.allocators.contains

theorem included_iff : included s t = true ↔ obligations s ≤ obligations t := by
  simp only [included,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,obligations_le]

def returnsWithin (t v : Cursor) (p : Code) : Bool :=
  same t.frame v.frame (names p.program) && included v t

theorem returnsWithin_iff (ok : OK t) (pass : build t p = some v) :
    returnsWithin t v p = true ↔ v.frame = t.frame ∧ obligations v ≤ obligations t := by
  simp only [returnsWithin,Bool.and_eq_true,unchanged (E.verified (verified ok pass).2).1,
    included_iff]
  rw [eq_comm (a := t.frame)]

-- 证明实验。原规则能通过时直接沿用，其他情况至多再检查一次循环体。
def tryLoop (s : Cursor) (p : Code) : Option Cursor := do
  let u ← build s p
  if stable s u p then return s
  guard (same s.frame u.frame (names p.program))
  let t := join s u
  let v ← build t p
  guard (returnsWithin t v p)
  return t

theorem tryLoop_preserves (pass : build s (.loop p) = some t) : tryLoop s p = some t := by
  rw [build] at pass
  obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp pass
  split at rest
  · rename_i stable
    simpa [tryLoop,first,stable] using rest
  · contradiction

-- 返回的入口可用于零轮、任意多轮以及中途截断。最小性只在同一套入口条件下比较。
theorem tryLoop_least (initial : OK s) (pass : tryLoop s p = some t) :
    Invariant s p t ∧ ∀ w, Invariant s p w → obligations t ≤ obligations w := by
  obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp pass
  have base := (verified initial first).2
  split at rest
  · rename_i stable
    cases rest
    exact ⟨strict_invariant initial ((loop_iff initial).mpr
      ⟨rfl,u,first,(stable_iff base).mp stable⟩),fun _ h => h.entry⟩
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp rest
  have eq := (unchanged (E.verified base).1).mp (by simpa [guard] using gate)
  have ok := join_ok initial (verified initial first).1 eq
  obtain ⟨v,second,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  have back := (returnsWithin_iff ok second).mp (by simpa [guard] using gate)
  refine ⟨⟨ok,rfl,?_,v,second,back⟩,fun w h => (h.lower_bound initial first).2⟩
  rw [obligations_join eq]
  exact le_sup_left

theorem tryLoop_safe (initial : OK s) (pass : tryLoop s p = some t) :
    Safe s t (.loop p.plan) :=
  (tryLoop_least initial pass).1.safe

end SHITalgebra.E.Dep.Flow
