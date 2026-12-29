import Accord.IR.Flow

/-! 槽位精确对齐的资源投影。将原控制流的完整路径送入 E 的观察语义。
    这里不假设两臂都返回，也不要求构造一棵展开后的运行时程序。 -/
namespace Accord.Projection
open SHITalgebra

inductive Path : Projection → List Owner.Instr → Option Exit → Prop where
  | block : Path (.block ops) ops none
  | exit : Path (.exit d) [] (some d)
  | next : Path a xs none → Path b ys d → Path (.seq a b) (xs ++ ys) d
  | skip : Path a xs (some d) → Path (.seq a b) xs (some d)
  | left : Path a xs d → Path (.branch a b) xs d
  | right : Path b xs d → Path (.branch a b) xs d
  | done : Path (.loop test body) test none
  | stop : Path body xs (some .stop) → Path (.loop test body) (test ++ xs) none
  | ret : Path body xs (some .returned) → Path (.loop test body) (test ++ xs) (some .returned)
  | again : (d = none ∨ d = some .again) → Path body xs d →
      Path (.loop test body) ys out → Path (.loop test body) ((test ++ xs) ++ ys) out

-- 可在任意通过检查的入口下使用，尤其是顺序组合的中间帧。
def Seen (p : E.Program) (xs : List Owner.Instr) : Prop :=
  ∀ ⦃f g plan⦄, E.build f p = some (g,plan) → E.Observe plan xs true

theorem Seen.block : Seen (.block xs) xs := by
  intro f g plan ok
  rw [E.build] at ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact .done

theorem Seen.seq (one : Seen a xs) (two : Seen b ys) : Seen (.seq a b) (xs ++ ys) := by
  intro f g plan ok
  rw [E.build] at ok
  obtain ⟨⟨_,_⟩,l,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,r,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact .next (one l) (two r)

theorem Seen.branch (choice : Seen a xs ∨ Seen b xs) : Seen (.branch a b) xs := by
  intro f g plan ok
  rw [E.build] at ok
  obtain ⟨⟨_,_⟩,l,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,r,eq⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  exact choice.elim (fun h => .left (h l)) (fun h => .right (h r))

private theorem Path.seen {p : Projection} {xs d k q ys} (path : Path p xs d)
    (link : Routes p k q) (tail : d = none → Seen k ys) :
    Seen q (xs ++ if d.isNone then ys else []) := by
  induction path generalizing k q ys with
  | block => cases link; exact Seen.block.seq (tail rfl)
  | exit => cases link; exact Seen.block
  | next _ _ first second =>
    cases link with
    | seq b a =>
      rw [List.append_assoc]
      exact first a (fun _ => second b tail)
  | skip _ ih =>
    cases link with
    | seq _ a => exact ih (ys := ys) a (by simp)
  | left _ ih =>
    cases link with
    | branch a _ => exact Seen.branch (.inl (ih a tail))
  | right _ ih =>
    cases link with
    | branch _ b => exact Seen.branch (.inr (ih b tail))
  | done | stop | ret | again => cases link

theorem core_checked {q : E.Program} (checked : q.check.isSome = true) :
    (E.check [] (.part (.core q))).isSome = true := by
  obtain ⟨plan,pass⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨tree,ok⟩ := (E.core_iff (host := [])).mpr pass
  exact Option.isSome_iff_exists.mpr ⟨(tree,plan),ok⟩

theorem routesReturns_checked {p : Projection} (ok : routesReturns p = true) :
    ∃ q, Routes p (.block []) q ∧ (E.check [] (.part (.core q))).isSome = true := by
  obtain ⟨q,r,checked⟩ := routesReturns_sound ok
  exact ⟨q,r,core_checked checked⟩

theorem return_closed {p : Projection} {xs} (ok : routesReturns p = true)
    (path : Path p xs (some .returned)) :
    Owner.ClosedRun xs := by
  obtain ⟨q,r,checked⟩ := routesReturns_sound ok
  obtain ⟨plan,pass⟩ := Option.isSome_iff_exists.mp checked
  have seen : Seen q xs := by simpa using path.seen (ys := []) r (by simp)
  exact E.Program.closed pass (seen (E.Program.check_iff.mp pass))

end Accord.Projection
