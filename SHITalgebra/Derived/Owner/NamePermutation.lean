import SHITalgebra.Core.Call.Rename

/-! 只置换所有者名，槽号不动。所有构造都在证明中，检查器仍然只解析原有 Move。 -/
namespace SHITalgebra.Owner.NamePermutation
open Rename (Numbering)

variable {e f g : Env} {names : List Name} {n x y : Name} {s : Slot} {t u : Table}

-- names 覆盖入口和目标中出现的名字，无需排序或去重。
def Supported (names : List Name) (e : Env) : Prop :=
  ∀ x, x ∉ names → e x = none

-- 限制每条指令的两个操作数，不能私下借用名单以外的名字。
def Via (allowed : List Name) (e f : Env) : Prop :=
  ∃ code : List Instr, (∀ i ∈ code, ∃ x y, i = .move x y ∧ x ∈ allowed ∧ y ∈ allowed) ∧
    lower e code = some (f, [])

private theorem Via.refl (e : Env) : Via names e e := ⟨[], by simp, rfl⟩

private theorem Via.trans (a : Via names e f) (b : Via names f g) : Via names e g := by
  obtain ⟨l, ls, hl⟩ := a
  obtain ⟨r, rs, hr⟩ := b
  refine ⟨l ++ r, ?_, by simp [lower_append, hl, hr]⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (ls i) (rs i)

private theorem one (hx : x ∈ names) (hy : y ∈ names) (src : e x = some s) (dst : e y = none) :
    Via names e (transfer e x y) := by
  refine ⟨[.move x y], ?_, by simp [lower, resolve, src, dst]⟩
  intro i hi
  exact ⟨x, y, List.mem_singleton.mp hi, hx, hy⟩

-- 若两端都被占用，依次执行 x → n、y → x、n → y，临时名随即归还。
theorem exchange (fresh : n ∉ names) (hx : x ∈ names) (hy : y ∈ names)
    (src : e x = some s) (tmp : e n = none) : Via (n :: names) e (transfer e x y) := by
  have xn : x ≠ n := by rintro rfl; contradiction
  have yn : y ≠ n := by rintro rfl; contradiction
  have ax := List.mem_cons_of_mem n hx
  have ay := List.mem_cons_of_mem n hy
  have an : n ∈ n :: names := by simp
  by_cases eq : x = y
  · subst y
    rw [transfer_self]
    exact .refl _
  cases dst : e y with
  | none => exact one ax ay src dst
  | some r =>
    have first := one ax an src tmp
    have mid : transfer e x n y = some r := by simp [transfer, swap, Ne.symm eq, yn, dst]
    have second := one ay ax mid (by simp [transfer, swap, tmp])
    have last : transfer (transfer e x n) y x n = some s := by
      simp [transfer, swap, Ne.symm yn, Ne.symm xn, src]
    have third := one an ay last (by simp [transfer, swap, tmp])
    have same : transfer (transfer (transfer e x n) y x) n y = transfer e x y := by
      funext z
      by_cases a : z = x
      · subst z; simp [transfer, swap, xn, yn, eq, Ne.symm eq]
      by_cases b : z = y
      · subst z; simp [transfer, swap, Ne.symm xn, yn, Ne.symm yn, Ne.symm eq]
      by_cases c : z = n
      · subst z; simp [transfer, swap, Ne.symm xn, Ne.symm yn]
      simp [transfer, swap, a, b, c]
    rw [same] at third
    exact first.trans (second.trans third)

-- 名单已经全满时，任何第一步 Move 都会碰到被占用的目标。
theorem Via.full (moves : Via names e f) (full : ∀ z ∈ names, e z ≠ none) : e = f := by
  obtain ⟨code, onlyMoves, ran⟩ := moves
  cases code with
  | nil => simpa [lower] using ran
  | cons i rest =>
    obtain ⟨a, b, rfl, _, used⟩ := onlyMoves i (by simp)
    cases ha : e a <;> simp [lower, resolve, ha, full b used] at ran

-- 由实际成功的移动序列恢复名字置换。p 将出口名字映回入口名字。
theorem Via.permutation (moves : Via names e f) :
    ∃ p : Numbering, ∀ z, f z = e (p.toActual z) := by
  obtain ⟨code, onlyMoves, ran⟩ := moves
  induction code generalizing e with
  | nil =>
    simp [lower] at ran
    exact ⟨Numbering.identity, fun _ => by rw [ran]; rfl⟩
  | cons i rest ih =>
    obtain ⟨a, b, rfl, _, _⟩ := onlyMoves i (by simp)
    have step : lower (transfer e a b) rest = some (f, []) := by
      cases ha : e a <;> cases hb : e b <;> simp [lower, resolve, ha, hb] at ran
      cases hr : lower (transfer e a b) rest <;> simp [hr] at ran
      exact congrArg some (Prod.ext ran.1 ran.2)
    obtain ⟨p, hp⟩ := ih (fun j hj => onlyMoves j (List.mem_cons_of_mem _ hj)) step
    refine ⟨p.assign (p.back a) b, fun z => ?_⟩
    simp only [hp, transfer, Numbering.assign, p.right]

-- 逐个对齐目标中已绑定的名字。一个槽只有一个所有者，所以交换不会破坏已对齐的目标。
private theorem align (fresh : n ∉ names) (dst : OwnOK f t) (limit : Supported names f)
    (todo : List Name) (src : OwnOK e t) (small : Supported names e)
    (fixed : ∀ z r, f z = some r → z ∉ todo → e z = some r) : Via (n :: names) e f := by
  induction todo generalizing e with
  | nil =>
    have same : e = f := by
      funext z
      cases h : f z with
      | some r => exact fixed z r h (by simp)
      | none =>
        cases hz : e z with
        | none => rfl
        | some r =>
          obtain ⟨w, hw⟩ := (dst.cover r).mp ((src.cover r).mpr ⟨z, hz⟩)
          have eq := src.unique hz (fixed w r hw (by simp))
          subst w
          simp [h] at hw
    rw [same]
    exact .refl _
  | cons y rest ih =>
    cases hy : f y with
    | none =>
      apply ih src small
      intro z r hz outside
      exact fixed z r hz (by simp [outside]; rintro rfl; simp [hy] at hz)
    | some r =>
      obtain ⟨x, hx⟩ := (src.cover r).mp ((dst.cover r).mpr ⟨y, hy⟩)
      have nx : x ∈ names := Decidable.byContradiction fun h => by simp [small x h] at hx
      have ny : y ∈ names := Decidable.byContradiction fun h => by simp [limit y h] at hy
      refine (exchange fresh nx ny hx (small n fresh)).trans (ih (src.transfer x y) ?_ ?_)
      · intro z outside
        have zx : z ≠ x := by rintro rfl; contradiction
        have zy : z ≠ y := by rintro rfl; contradiction
        simp [transfer, swap, zx, zy, small z outside]
      · intro z q hz outside
        by_cases zy : z = y
        · subst z
          rw [← hz, hy]
          by_cases xy : x = y
          · subst x; simp [transfer, swap, hx]
          simp [transfer, swap, Ne.symm xy, hx]
        have old := fixed z q hz (by simp [zy, outside])
        have zx : z ≠ x := by
          rintro rfl
          have eq := Option.some.inj (old.symm.trans hx)
          subst q
          exact zy (dst.unique hz hy)
        simp [transfer, swap, zx, zy, old]

theorem via_iff_live (src : OwnOK e t) (dst : OwnOK f u)
    (fresh : n ∉ names) (a : Supported names e) (b : Supported names f) :
    Via (n :: names) e f ↔ t.live = u.live := by
  constructor
  · rintro ⟨code, _, ran⟩
    have endOK : OwnOK f t := lower_preserves src ran rfl
    exact endOK.same_live dst
  · intro eq
    have endOK : OwnOK f t := ⟨fun r => by rw [eq, dst.cover], dst.unique⟩
    apply align fresh endOK b names src a
    intro z r hz outside
    simp [b z outside] at hz

theorem via_iff_permutation (src : OwnOK e t) (dst : OwnOK f u)
    (fresh : n ∉ names) (a : Supported names e) (b : Supported names f) :
    Via (n :: names) e f ↔ ∃ p : Numbering, ∀ z, f z = e (p.toActual z) := by
  refine ⟨Via.permutation, ?_⟩
  rintro ⟨p, hp⟩
  apply (via_iff_live src dst fresh a b).mpr
  have endOK : OwnOK f t := by
    rw [show f = e ∘ p.toActual from funext hp]
    exact src.reindex (inv := p.back) p.left p.right
  exact endOK.same_live dst

end SHITalgebra.Owner.NamePermutation
