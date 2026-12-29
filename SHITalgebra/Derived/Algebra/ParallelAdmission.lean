import SHITalgebra.Derived.Algebra.CheckEquivalence
import SHITalgebra.Core.E.Check

/-! 有限读写臂、交错与宿主授权的检查等价。只比较判决，不替换执行轨迹。 -/
namespace SHITalgebra.E.Dep.Flow.Parallel
open Owner
open Renew (Cursor OK)
open Storage
open Split (Event)
open Storage.SplitCommute (Tagged event)
open Storage.Interleave (Cross Shuffle)

def touch (a : List Event) : Set Name := {x | ∃ p ∈ a, p.addr = x}
def writes (a : List Event) : Set Name := {x | ∃ p ∈ a, p.addr = x ∧ p.action ≠ .read}
def footprint (a : List Event) := (touch a, writes a)

variable {s : Cursor} {a b c d : List Event} {t u : List Tagged} {before after : Code}

theorem cross_iff : Cross a b ↔
    (∀ x ∈ writes a, x ∉ touch b) ∧ (∀ x ∈ writes b, x ∉ touch a) := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨p,hp,rfl,w⟩ ⟨q,hq,eq⟩
      exact w (((h p hp q hq).resolve_left (not_not.mpr eq.symm)).1)
    · rintro _ ⟨q,hq,rfl,w⟩ ⟨p,hp,eq⟩
      exact w (((h p hp q hq).resolve_left (not_not.mpr eq)).2)
  · rintro ⟨l,r⟩ p hp q hq
    by_cases eq : p.addr = q.addr
    · right
      exact ⟨Classical.byContradiction fun w => l _ ⟨p,hp,rfl,w⟩ ⟨q,hq,eq.symm⟩,
        Classical.byContradiction fun w => r _ ⟨q,hq,rfl,w⟩ ⟨p,hp,eq⟩⟩
    · exact .inl eq

-- 每个名字只需两个单事件探针，就能区分不同的访问集合或写集合。
theorem footprint_iff : footprint a = footprint c ↔ ∀ b, Cross a b ↔ Cross c b := by
  constructor
  · intro h b
    obtain ⟨same,w⟩ := Prod.mk.inj h
    rw [cross_iff,cross_iff,same,w]
  · intro h
    have probe (ps : List Event) (x : Name) :
        (Cross ps [⟨x,.write 0⟩] ↔ x ∉ touch ps) ∧
        (Cross ps [⟨x,.read⟩] ↔ x ∉ writes ps) := by
      simp [Cross,SplitCommute.Independent,touch,writes]
      grind
    apply Prod.ext
    · exact Set.ext fun x => not_iff_not.mp
        ((probe a x).1.symm.trans ((h _).trans (probe c x).1))
    · exact Set.ext fun x => not_iff_not.mp
        ((probe a x).2.symm.trans ((h _).trans (probe c x).2))

theorem allow_sets : allow s a b = true ↔
    (∀ x ∈ touch a ∪ touch b, ∃ z, s.frame.env x = some z) ∧ Cross a b := by
  rw [allow_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro h x (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact h p (List.mem_append_left _ hp)
    · exact h p (List.mem_append_right _ hp)
  · intro h p hp
    exact h p.addr ((List.mem_append.mp hp).imp (fun h => ⟨p,h,rfl⟩) (fun h => ⟨p,h,rfl⟩))

theorem allow_eq (l : footprint a = footprint c) (r : footprint b = footprint d) :
    allow s a b = allow s c d := by
  obtain ⟨al,aw⟩ := Prod.mk.inj l
  obtain ⟨bl,bw⟩ := Prod.mk.inj r
  rw [Bool.eq_iff_iff,allow_sets,allow_sets,cross_iff,cross_iff,al,aw,bl,bw]

theorem check_eq (l : footprint a = footprint c) (r : footprint b = footprint d) :
    check before a b after = check before c d after := by
  simp only [check,allow_eq l r]

-- 同一调度分别投影回左右臂。这里只看是否出现过，原 Shuffle 仍核对次数和顺序。
theorem touched (order : Shuffle a b t) : touch (t.map event) = touch a ∪ touch b := by
  obtain ⟨rfl,rfl⟩ := order
  apply Set.ext
  intro x
  induction t with
  | nil => simp [Interleave.left,Interleave.right,touch]
  | cons op rest ih =>
    cases op <;> simp [Interleave.left,Interleave.right,event,touch] at ih ⊢ <;> grind

theorem body_eq (same : touch (t.map event) = touch (u.map event)) :
    SameCheck (body t) (body u) := by
  apply SameCheck.iff_at.mpr
  intro s ok
  have test (tr : List Tagged) (v : Cursor) :
      build s (body tr) = some v ↔
        v = s ∧ ∀ x ∈ touch (tr.map event), ∃ z, s.frame.env x = some z := by
    rw [body_iff ok]
    apply and_congr_right
    intro _
    constructor
    · rintro h _ ⟨p,hp,rfl⟩
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      exact h e he
    · intro h e he
      exact h _ ⟨_,List.mem_map_of_mem he,rfl⟩
  suffices build s (body t) = build s (body u) by rw [this]
  exact Option.ext fun v => by rw [test,test,same]

theorem program_eq {clean : List Renew.Cmd} (l : footprint a = footprint c)
    (r : footprint b = footprint d) (first : Shuffle a b t) (second : Shuffle c d u) :
    SameCheck (program before t after clean) (program before u after clean) := by
  have active : touch (t.map event) = touch (u.map event) := by
    rw [touched first,touched second,(Prod.mk.inj l).1,(Prod.mk.inj r).1]
  exact (SameCheck.refl _).seq ((body_eq active).seq (.refl _))

-- 同一前后段下，两份调度各自通过顺序核对，实例化共同拒绝或返回可替换的片段。
theorem instantiate_eq (l : footprint a = footprint c) (r : footprint b = footprint d)
    (first : Shuffle a b t) (second : Shuffle c d u) :
    Option.Rel SameCheck (instantiate before a b t after) (instantiate before c d u after) := by
  unfold instantiate
  rw [check_eq l r]
  cases check before c d after with
  | none => exact .none
  | some clean =>
    simp only [first,second,↓reduceIte]
    exact .some (program_eq l r first second)

end SHITalgebra.E.Dep.Flow.Parallel

namespace SHITalgebra.E
open Capability (Key)
open Dep.Flow
open Storage.Interleave (Shuffle)

-- 外层只观察完整片段的准入。缺授权和内部拒绝都必须保留。
def SameAdmission (p q : Input) : Prop :=
  ∀ host, (check host p).isSome = (check host q).isSome

variable {p q r s : Input} {host : List Key}

theorem admission (p : Input) (host : List Key) :
    (check host p).isSome =
      ((assemble p).map (fun c => Capability.within (projection c) host)).getD false := by
  cases h : assemble p with
  | none => simp [check,h]
  | some c =>
    rw [Bool.eq_iff_iff,accepts h]
    exact Capability.within_iff.symm

theorem admission_seq :
    (check host (.seq p q)).isSome = ((check host p).isSome && (check host q).isSome) := by
  simp only [admission,assemble]
  cases assemble p <;> cases assemble q <;>
    simp [projection,Capability.within,Capability.Code.needs]

theorem admission_branch :
    (check host (.branch p q)).isSome = ((check host p).isSome && (check host q).isSome) := by
  simp only [admission,assemble]
  cases assemble p <;> cases assemble q <;>
    simp [projection,Capability.within,Capability.Code.needs]

theorem admission_loop : (check host (.loop p)).isSome = (check host p).isSome := by
  simp only [admission,assemble]
  cases assemble p <;> rfl

theorem admission_part (z : Segment) :
    (check host (.part z)).isSome = (prepare z).isSome := by
  rw [admission,assemble]
  split <;> rename_i h <;> exact (congrArg Option.isSome h).symm

theorem SameAdmission.seq (a : SameAdmission p q) (b : SameAdmission r s) :
    SameAdmission (.seq p r) (.seq q s) := fun host => by
  rw [admission_seq,admission_seq,a host,b host]

theorem SameAdmission.branch (a : SameAdmission p q) (b : SameAdmission r s) :
    SameAdmission (.branch p r) (.branch q s) := fun host => by
  rw [admission_branch,admission_branch,a host,b host]

theorem SameAdmission.loop (a : SameAdmission p q) :
    SameAdmission (.loop p) (.loop q) := fun host => by
  rw [admission_loop,admission_loop,a host]

theorem SameAdmission.needs {a b : Output}
    (left : assemble p = some a) (right : assemble q = some b) :
    SameAdmission p q ↔ ∀ k, k ∈ (projection a).needs ↔ k ∈ (projection b).needs := by
  constructor
  · intro h k
    have subset (x y : Input) (u v : Output) (l : assemble x = some u)
        (r : assemble y = some v) (eq : SameAdmission x y) :
        k ∈ (projection u).needs → k ∈ (projection v).needs := by
      have pass := (accepts (host := (projection v).needs) r).mpr (fun _ h => h)
      rw [← eq _] at pass
      exact (accepts l).mp pass k
    exact ⟨subset p q a b left right h,subset q p b a right left fun host => (h host).symm⟩
  · intro h host
    rw [Bool.eq_iff_iff,accepts left,accepts right]
    simp only [h]

-- 组装失败和成功但无请求必须分开。组装成功时，自身的需求列表就能作区分宿主。
def requirements (p : Input) : Option (Set Key) :=
  (assemble p).map (fun c => {k | k ∈ (projection c).needs})

theorem SameAdmission.iff_requirements :
    SameAdmission p q ↔ requirements p = requirements q := by
  unfold requirements
  have reject (x : Input) (h : assemble x = none) (host : List Key) :
      (check host x).isSome = false := by rw [admission,h]; rfl
  have ok (x : Input) (c : Output) (h : assemble x = some c) :
      (check (projection c).needs x).isSome = true :=
    (accepts h).mpr fun _ hit => hit
  cases left : assemble p <;> cases right : assemble q
  · exact iff_of_true (fun host => (reject _ left host).trans (reject _ right host).symm) rfl
  · refine iff_of_false (fun h => ?_) (by simp)
    have good := ok _ _ right
    rw [← h _,reject _ left] at good
    contradiction
  · refine iff_of_false (fun h => ?_) (by simp)
    have good := ok _ _ left
    rw [h _,reject _ right] at good
    contradiction
  · rw [SameAdmission.needs left right]
    simp only [Option.map_some,Option.some.injEq,Set.ext_iff,Set.mem_ofPred_eq]

open Owner.Split (Event)
open Storage.SplitCommute (Tagged)
variable {a b c d : List Event} {t u : List Tagged} {before after : Dep.Flow.Code}

theorem parallel_iff :
    (check host (.part (.parallel before a b t after))).isSome = true ↔
      (Parallel.check before a b after).isSome = true ∧ Shuffle a b t := by
  rw [admission_part,prepare,Parallel.instantiate]
  cases Parallel.check before a b after <;> by_cases h : Shuffle a b t <;> simp [h]

theorem SameAdmission.parallel (l : Parallel.footprint a = Parallel.footprint c)
    (r : Parallel.footprint b = Parallel.footprint d)
    (first : Shuffle a b t) (second : Shuffle c d u) :
    SameAdmission (.part (.parallel before a b t after))
      (.part (.parallel before c d u after)) := fun host => by
  rw [Bool.eq_iff_iff,parallel_iff,parallel_iff,Parallel.check_eq l r,
    and_iff_left first,and_iff_left second]

end SHITalgebra.E
