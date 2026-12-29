import SHITalgebra.Derived.Algebra.Action
import SHITalgebra.Core.E.Dep

/-! 固定依赖下，只有出口的所有者作用无法决定清理是否合法。 -/
namespace SHITalgebra.Owner.Algebra.Dependency
open Observation

-- 仍用原来的合法所有者映射。固定依赖只给每步出口增加一个条件。
def owners (f : E.State) : State := ⟨f.env, f.table, f.owns⟩

theorem advance_iff (a b : E.State) (code : List Instr) :
    a.advance code = some b ↔ (denote code).graph (owners a) (owners b) := by
  change _ ↔ Path a.env code b.env
  rw [Observation.path_iff a.owns]
  refine ⟨fun pass => ⟨b.table, Frame.advance_iff.mp pass⟩, ?_⟩
  rintro ⟨t, ran⟩
  have clear : ∀ p, p ∉ ([] : List Alias) → t.refs p = none :=
    fun p fresh => (frame_effect ran).2 p (a.covers p fresh)
  let mid : E.State := ⟨b.env, t, a.owns.after_eval ran, clear⟩
  have eq : mid = b := Frame.same_frame rfl (by simp)
  exact (Frame.advance_iff (f := a) (g := mid) (code := code)).mpr ran |>.trans (congrArg some eq)

def allowed (d : Bundle.Links) (e : State) : Prop :=
  ∀ ⦃c p⦄, (c, p) ∈ d → (∃ x, e.val x = some c) → ∃ y, e.val y = some p

theorem scan_step (d : Bundle.Links) (a b : E.State) (i : Instr) (tail : List Instr) :
    E.Dep.scan d a (i :: tail) = some b ↔ ∃ mid : E.State,
      (denote [i]).graph (owners a) (owners mid) ∧ allowed d (owners mid) ∧
      E.Dep.scan d mid tail = some b := by
  have valid (f : E.State) : allowed d (owners f) ↔ Bundle.valid d f.table = true := by
    simp only [allowed, owners, Bundle.valid_iff, Bundle.Valid, f.owns.cover]
  simp only [← advance_iff, valid, E.Dep.scan, bind, Option.bind_eq_some_iff]
  apply exists_congr
  intro mid
  by_cases ok : Bundle.valid d mid.table = true <;> simp [ok]

-- 不加父子约束时，两个释放的次序不影响成败和出口。
private theorem swap_free {x y : Name} {a b : Env}
    (path : Path a [.free x, .free y] b) : Path a [.free y, .free x] b := by
  simp only [Path, Step] at path ⊢
  obtain ⟨_, ⟨hx, rfl⟩, _, ⟨hy, rfl⟩, rfl⟩ := path
  have ne : y ≠ x := by
    rintro rfl
    simp [put] at hy
  refine ⟨_, ⟨by simpa [put, ne] using hy, rfl⟩, _,
    ⟨by simpa [put, Ne.symm ne] using hx, rfl⟩, ?_⟩
  funext z
  simp only [put]
  grind

theorem free_commute (x y : Name) :
    denote [.free x, .free y] = denote [.free y, .free x] :=
  Action.ext fun _ _ => ⟨swap_free, swap_free⟩

-- 入口只有 1 ↦ 8，2 ↦ 9。9 依赖 8。两条路径都从满足依赖的同一入口出发。
namespace Witness
def pair : E.State :=
  ⟨put (put empty 1 (some 8)) 2 (some 9),
    {live := put (put (fun _ => false) 8 true) 9 true},
    empty_ok.after_eval (code := [.create 1 8 7, .create 2 9 0]) (by rfl), fun _ _ => rfl⟩
end Witness
open Witness

theorem no_postfilter :
    ¬ ∃ test : Action → Bool, ∀ code,
      test (denote code) = (E.Dep.scan [(9, 8)] pair code).isSome := by
  rintro ⟨test, spec⟩
  have same := congrArg test (free_commute 1 2)
  rw [spec, spec] at same
  exact Bool.noConfusion same

-- 增加已知的祖先边不改变任何扫描，边表怎么排列无需假设。
theorem redundant {d : Bundle.Links} {c p : Slot} (path : Bundle.Needs d c p) :
    E.Dep.scan ([(c, p)] ++ d) = E.Dep.scan d := by
  funext a code
  apply Option.ext
  intro b
  rw [E.Dep.scan_union]
  refine ⟨And.right, fun ok => ⟨E.Dep.scan_weaken ?_ ok, ok⟩⟩
  intro x y edge
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
  exact path

end SHITalgebra.Owner.Algebra.Dependency
