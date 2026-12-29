import SHITalgebra.Derived.L1.L1StaticBackedge

/-! 从共同出口反推分支汇合处仍存活的槽。只有要共用后段的分支才需要收敛到一张表。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner
open E.Capability (Key)
variable {host : List Key} {f g : E.State} {w : World} {t : Tree}

private theorem grows {i : Instr} (hit : f.advance [i] = some g)
    (keep : (actionSpan (.op i)).drop = false) : SubLive f g := by
  rw [Frame.advance_iff] at hit
  intro s live
  cases i with
  | free => contradiction
  | create x u n =>
    cases hx : f.env x <;> cases hs : f.table.live u <;>
      simp [evalWith,Owner.lower,Owner.resolve,hx,SHITalgebra.execute,Table.step,hs] at hit
    rw [← hit.2]
    simp [put,live]
  | move x y =>
    cases hx : f.env x <;> cases hy : f.env y <;>
      simp [evalWith,Owner.lower,Owner.resolve,hx,hy,SHITalgebra.execute] at hit
    rwa [← hit.2]
  | read x | write x _ =>
    cases hx : f.env x with
    | none => simp [evalWith,Owner.lower,Owner.resolve,hx] at hit
    | some u =>
      cases hs : f.table.live u <;>
        simp [evalWith,Owner.lower,Owner.resolve,hx,SHITalgebra.execute,Table.step,
          Table.lookup,Table.applyAt,hs] at hit
      rwa [← hit.2]

def typed (f g : E.State) : Tree → Prop
  | .atom a => f.advance a.ops = some g
  | .seq a b => ∃ m, typed f m a ∧ typed m g b
  | .branch a b => typed f g a ∧ typed f g b
  | .loop b => f = g ∧ typed f f b

theorem persistent (h : typed f g t) (keep : (span t).drop = false) : SubLive f g := by
  induction t generalizing f g with
  | atom a =>
    cases a with
    | op i => exact grows (i := i) h keep
    | element _ _ x s n => exact grows (i := .create x s n) h rfl
    | _ =>
      have same : f.advance [] = some f := Frame.advance_iff.mpr rfl
      have eq := Option.some.inj (same.symm.trans h)
      exact eq ▸ (show SubLive f f from fun _ => id)
  | seq a b ih jh =>
    obtain ⟨m,l,r⟩ := h
    obtain ⟨u,v⟩ := Bool.or_eq_false_iff.mp keep
    exact fun s live => jh r v s (ih l u s live)
  | branch a b ih _ => exact ih h.1 (Bool.or_eq_false_iff.mp keep).1
  | loop b _ =>
    obtain ⟨rfl,_⟩ := h
    exact fun _ => id

-- 只依赖候选非空及等值候选会被 union 去重，无需为不同的表规定排序。
structure Canonical (vs : Candidates) : Prop where
  inhabited : ∃ v, v ∈ vs
  collapse : ∀ v, (∀ z ∈ vs, z = v) → vs = [v]

theorem Canonical.one (v : World) : Canonical [v] :=
  ⟨⟨v,List.mem_cons_self⟩,fun _ same => by rw [same v List.mem_cons_self]⟩

theorem Canonical.merge {l r : Candidates} (a : Canonical l) (b : Canonical r) :
    Canonical (union l r) := by
  constructor
  · obtain ⟨v,m⟩ := a.inhabited
    exact ⟨v,mem_union.mpr (.inl m)⟩
  · intro v same
    rw [a.collapse v (fun z m => same z (mem_union.mpr (.inl m))),
        b.collapse v (fun z m => same z (mem_union.mpr (.inr m)))]
    simp [union,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

-- 只有前段尚有多条候选时才比较。两臂各自的临时值可不同。
theorem joined {a : Span} {vs : Candidates} (ok : Fits host f.env w)
    (fit : ∀ v ∈ vs, Fits host g.env v ∧ Effect a w v)
    (shape : Canonical vs) (one : a.fork = false → ∃ v, vs = [v])
    (ord : a.fork → a.ordered) (sub : a.fork → a.add → SubLive g f) :
    ∃ v, vs = [v] := by
  cases h : a.fork with
  | false => exact one h
  | true =>
    obtain ⟨v,m⟩ := shape.inhabited
    obtain ⟨left,l⟩ := fit v m
    refine ⟨v,shape.collapse v ?_⟩
    intro z n
    obtain ⟨right,r⟩ := fit z n
    exact l.agree r (ord h) ok left right (sub h)

-- 若后段不释放，前段出口的每个活槽都出现在最终出口，反向即可继承包含关系。
theorem split_join {a b : Tree} {m : E.State} (l : typed f m a) (r : typed m g b)
    (valid : ((span a).seq (span b)).valid)
    (sub : ((span a).seq (span b)).needsSubset → SubLive g f) :
    (span a).valid ∧ (span b).valid ∧
    ((span a).needsSubset → SubLive m f) ∧ ((span b).needsSubset → SubLive g m) ∧
    ((span a).fork → (span a).ordered) ∧ ((span a).fork → (span a).add → SubLive m f) := by
  simp only [Span.seq,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.or_eq_false_iff,Bool.and_eq_false_iff] at valid sub
  have left (req : (span a).needsSubset ∨ ((span a).fork ∧ (span a).add)) : SubLive m f := by
    have keep : (span b).drop = false := by grind
    have base : SubLive g f := sub (by grind)
    exact fun s live => base s (persistent r keep s live)
  refine ⟨by grind,by grind,fun h => left (.inl h),?_,by grind,fun h k => left (.inr ⟨h,k⟩)⟩
  intro req s live
  have keep : (span a).drop = false := by grind
  exact persistent l keep s (sub (.inl (.inr req)) s live)

end SHITalgebra.L1.Metadata.Static
