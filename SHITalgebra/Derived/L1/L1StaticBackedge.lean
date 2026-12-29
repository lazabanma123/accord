import SHITalgebra.Derived.L1.L1StaticRows
import SHITalgebra.Derived.L1.L1MetadataReplay

/-! 一轮内先创建再清理。用入口仍然存活的槽投影实例表，保留清理契约和次序。
    移动允许改变名字，回边由 E 的所有权单射恢复原名。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner
open E.Capability (Key)

structure Span where
  add : Bool := false
  drop : Bool := false
  ordered : Bool := true
  valid : Bool := true
  -- 分支候选留到本段末尾。若合流时可能曾经创建过槽，向外要求出口活槽包含于入口。
  fork : Bool := false
  needsSubset : Bool := false
  deriving DecidableEq, Repr

-- 左段有未汇合的分支时，在本处核对。若要从整个顺序段取得活槽包含关系，
-- 另一段就不能释放槽。已经核准的内层循环对外不改变活槽。
def Span.seq (a b : Span) : Span :=
  { add := a.add || b.add
    drop := a.drop || b.drop
    ordered := a.ordered && b.ordered && (!a.drop || !b.add)
    fork := b.fork
    needsSubset := a.needsSubset || b.needsSubset || (a.fork && a.add)
    valid := a.valid && b.valid && (!a.fork || a.ordered) &&
      (!(a.needsSubset || (a.fork && a.add)) || !b.drop) &&
      (!b.needsSubset || !a.drop) }

def Span.branch (a b : Span) : Span :=
  ⟨a.add || b.add, a.drop || b.drop, a.ordered && b.ordered, a.valid && b.valid,
    true, a.needsSubset || b.needsSubset⟩

-- 已恢复入口的内层循环对外不改变实例表。
def Span.loop (a : Span) : Span := {valid := a.valid && a.ordered}

def actionSpan : Action → Span
  | .op (.create ..) | .element .. => {add := true}
  | .op (.free _) => {drop := true}
  | _ => {}

def span : Tree → Span
  | .atom a => actionSpan a
  | .seq a b => (span a).seq (span b)
  | .branch a b => (span a).branch (span b)
  | .loop b => (span b).loop

def snapshot (keep : Slot → Bool) (w : World) :=
  (w.filter fun r => keep r.slot).map fun r => {r with owner := 0}

def Present (keep : Slot → Bool) (w : World) :=
  ∀ s, keep s → ∃ r ∈ w, r.slot = s

structure Effect (d : Span) (w v : World) : Prop where
  growth : d.drop = false → ∀ keep, Present keep w → Present keep v
  shrink : d.add = false → ∀ keep, Present keep v → Present keep w
  stable : d.ordered → ∀ keep, Present keep w → Present keep v → snapshot keep w = snapshot keep v

variable {host : List Key} {w v u : World} {a b : Span} {f g : E.State} {p : Policy}
  {k : Option Key} {x y : Name} {s : Slot}

theorem Effect.identity (d : Span) (w : World) : Effect d w w :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ _ _ => rfl⟩

theorem Effect.seq (l : Effect a w u) (r : Effect b u v) : Effect (a.seq b) w v := by
  constructor
  · intro eq keep h
    simp [Span.seq] at eq
    exact r.growth eq.2 keep (l.growth eq.1 keep h)
  · intro eq keep h
    simp [Span.seq] at eq
    exact l.shrink eq.1 keep (r.shrink eq.2 keep h)
  · intro eq keep first last
    simp [Span.seq] at eq
    have mid : Present keep u := eq.2.elim (fun h => l.growth h keep first)
      (fun h => r.shrink h keep last)
    exact (l.stable eq.1.1 keep first mid).trans (r.stable eq.1.2 keep mid last)

theorem Effect.branch (h : Effect a w v ∨ Effect b w v) : Effect (a.branch b) w v := by
  constructor <;> intro eq <;> simp [Span.branch] at eq
  · exact h.elim (fun l => l.growth eq.1) (fun r => r.growth eq.2)
  · exact h.elim (fun l => l.shrink eq.1) (fun r => r.shrink eq.2)
  · exact h.elim (fun l => l.stable eq.1) (fun r => r.stable eq.2)

private theorem Fits.present (h : Fits host f.env w) : Present f.table.live w := by
  intro s live
  obtain ⟨x,bound⟩ := (f.owns.cover s).mp live
  obtain ⟨r,m,eq⟩ := h.names x s bound
  exact ⟨r,m,Option.some.inj ((h.rows r m).1.symm.trans (eq ▸ bound : f.env r.owner = some s))⟩

private theorem Fits.all_live (h : Fits host f.env w) :
    w.filter (fun r => f.table.live r.slot) = w :=
  List.filter_eq_self.mpr fun r m => (f.owns.cover _).mpr ⟨_,(h.rows r m).1⟩

private theorem same_rows (first : Fits host f.env w) (last : Fits host f.env v)
    (eq : snapshot f.table.live w = snapshot f.table.live v) : v = w := by
  unfold snapshot at eq
  rw [first.all_live,last.all_live] at eq
  have l : ∀ r ∈ w, f.env r.owner = some r.slot := fun r m => (first.rows r m).1
  have rgt : ∀ z ∈ v, f.env z.owner = some z.slot := fun z m => (last.rows z m).1
  clear first last
  induction w generalizing v with
  | nil => simpa using eq.symm
  | cons r w ih =>
    cases v with
    | nil => contradiction
    | cons z v =>
      obtain ⟨same,rest⟩ := List.cons.inj eq
      have slot := congrArg Row.slot same
      change r.slot = z.slot at slot
      have name := f.owns.unique ((l r List.mem_cons_self).trans (congrArg some slot))
        (rgt z List.mem_cons_self)
      have row : r = z := by
        cases r; cases z
        simp only [Row.mk.injEq] at same ⊢
        exact ⟨name,same.2⟩
      subst z
      congr 1
      exact ih rest (fun _ m => l _ (List.mem_cons_of_mem _ m))
        (fun _ m => rgt _ (List.mem_cons_of_mem _ m))

theorem Effect.restore (h : Effect a w v) (ok : a.ordered)
    (first : Fits host f.env w) (last : Fits host f.env v) : v = w :=
  same_rows first last (h.stable ok _ first.present last.present)

def SubLive (f g : E.State) : Prop := ∀ s, f.table.live s → g.table.live s

-- 两条路径可在途中使用不同名字、写入不同载荷。共同出口决定所有者名，入口决定槽的清理信息与顺序。
theorem Effect.agree (l : Effect a w u) (r : Effect a w v) (ord : a.ordered)
    (first : Fits host f.env w) (left : Fits host g.env u) (right : Fits host g.env v)
    (sub : a.add → SubLive g f) : v = u := by
  have kept : Present g.table.live w := by
    cases h : a.add with
    | false => exact l.shrink h _ left.present
    | true => exact fun s live => first.present s (sub h s live)
  exact same_rows left right ((l.stable ord _ kept left.present).symm.trans
    (r.stable ord _ kept right.present))

-- 取末元比整段回收多一个新槽。只要它是同一条新记录，剩余行仍由入口决定。
theorem Effect.agree_added {head : Row} {left right : World}
    (l : Effect a w (head :: left)) (r : Effect a w (head :: right)) (ord : a.ordered)
    (first : Fits host f.env w) (lhs : Fits host g.env (head :: left))
    (rhs : Fits host g.env (head :: right)) (fresh : f.table.live head.slot = false)
    (live : g.table.live = put f.table.live head.slot true)
    (one : ∀ z ∈ left, z.slot ≠ head.slot) (two : ∀ z ∈ right, z.slot ≠ head.slot) :
    head :: right = head :: left := by
  have keep {v : World} (fit : Fits host g.env v) : Present f.table.live v := by
    intro s h
    apply fit.present
    rw [live]
    simp [put,h]
  have project {v : World} (fit : Fits host g.env (head :: v))
      (uniq : ∀ z ∈ v, z.slot ≠ head.slot) :
      snapshot g.table.live (head :: v) =
        {head with owner := 0} :: snapshot f.table.live (head :: v) := by
    have tail : v.filter (fun z => f.table.live z.slot) = v := by
      apply List.filter_eq_self.mpr
      intro z m
      have h := (g.owns.cover z.slot).mpr ⟨_,(fit.rows z (List.mem_cons_of_mem _ m)).1⟩
      simpa [live,put,uniq z m] using h
    unfold snapshot
    rw [fit.all_live]
    simp [fresh,tail]
  apply same_rows lhs rhs
  rw [project lhs one,project rhs two,← l.stable ord _ first.present (keep lhs),
    ← r.stable ord _ first.present (keep rhs)]

theorem added {o : Option Info} (hit : register w x s o = some (v,k)) :
    Effect {add := true} w v := by
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨i,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  constructor
  · intro _ keep h slot mem
    obtain ⟨r,m,eq⟩ := h slot mem
    exact ⟨r,List.mem_cons_of_mem _ m,eq⟩
  · intro bad; contradiction
  · intro _ keep old _
    have fresh : keep s = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨r,m,eq⟩ := old s h
      have clash : w.any (fun a => a.slot == s) = true :=
        List.any_eq_true.mpr ⟨r,m,by simp [eq]⟩
      simp [guard,clash] at gate
    simp [snapshot,fresh]

private theorem moved (x y : Name) : Effect {} w (w.map (rename x y)) := by
  have same (r : Row) : (rename x y r).slot = r.slot := by unfold rename; split <;> rfl
  constructor
  · intro _ keep old slot mem
    obtain ⟨r,m,eq⟩ := old slot mem
    exact ⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,(same r).trans eq⟩
  · intro _ keep last slot mem
    obtain ⟨_,m,eq⟩ := last slot mem
    obtain ⟨r,inW,rfl⟩ := List.mem_map.mp m
    exact ⟨r,inW,(same r).symm.trans eq⟩
  · intro _ keep lhs rhs
    clear same lhs rhs
    induction w with
    | nil => rfl
    | cons r w ih =>
      unfold snapshot at *
      by_cases h : r.owner = x <;> cases hk : keep r.slot <;>
        simp [rename,h,hk] at ih ⊢ <;> exact ih

private theorem dropped (fit : Fits host f.env w) (x : Name) :
    Effect {drop := true} w (w.filter fun r => r.owner != x) := by
  constructor
  · intro bad; contradiction
  · intro _ keep last slot mem
    obtain ⟨r,m,eq⟩ := last slot mem
    exact ⟨r,(List.mem_filter.mp m).1,eq⟩
  · intro _ keep _ last
    have unchanged : (w.filter fun r => keep r.slot).filter (fun r => r.owner != x) =
        w.filter fun r => keep r.slot := by
      apply List.filter_eq_self.mpr
      intro r m
      obtain ⟨old,kept⟩ := List.mem_filter.mp m
      obtain ⟨z,mem,eq⟩ := last _ kept
      obtain ⟨src,ne⟩ := List.mem_filter.mp mem
      have same := f.owns.unique ((fit.rows z src).1.trans (congrArg some eq)) (fit.rows r old).1
      rwa [← same]
    unfold snapshot
    rw [List.filter_filter] at unchanged ⊢
    simpa only [Bool.and_comm,unchanged] using congrArg
      (List.map (fun r => {r with owner := 0})) unchanged.symm

theorem effect {a : Action} (fit : Fits host f.env w) (grant : covered host p a)
    (hit : a.run p w = some (v,k)) : Effect (actionSpan a) w v := by
  cases a with
  | element => exact added hit
  | op i =>
    cases i with
    | create => exact added hit
    | free x =>
      obtain ⟨_,_,rfl,_⟩ := (free_iff (p := p)).mp hit
      exact dropped fit x
    | move x y =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact moved _ _
    | read | write =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact .identity _ _
  | window => contradiction
  | _ => cases hit; exact .identity _ _

end SHITalgebra.L1.Metadata.Static
