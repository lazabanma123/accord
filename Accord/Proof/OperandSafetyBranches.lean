import Accord.Proof.OperandSafetyInvoke

/-! 只有实际返回的前两列按同一标签关联时，条件测试才能激活第二列的标量事实。
    所有重名、列覆盖及后续写回都保守撤销该事实。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance
open FrameInputs (columns)

variable {ps : Array Procedure} {t : Table} {s : Row} {a b f g : Frame} {d : Nat}
  {sub : ChildProof} {op : Op} {args : List Input.Arg} {out target : Option Nat}
  {cols : Option (List (Nat × Ty))}

private theorem leave_bundle (ok : leave a b args out target cols = .ok g) :
    g.bundle = a.bundle := by
  by_cases layout : ResultPorts.compatible b.bundle cols = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have params := fold_ok (fun z : Frame × List Nat × List Nat × List Nat × Std.Legacy.Range =>
    z.1.bundle = a.bundle) rfl one (by
      rintro ⟨mode,id⟩ _ p hp item hit
      clear ok rest one
      dsimp only at hit
      cases mode <;> simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
        Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at hit
      all_goals
      repeat' first | contradiction | split at hit
      all_goals cases hit; exact hp)
  obtain ⟨v,two,last⟩ := bind_ok rest
  clear ok one rest
  have results := fold_ok (fun z : Frame × List Nat × List Nat × List (Nat × Ty) =>
    z.1.bundle = a.bundle) params two (by
      rintro ⟨src,ty⟩ _ p hp item hit
      clear two last
      dsimp only at hit
      repeat' first | contradiction | split at hit
      all_goals cases hit; exact hp)
  clear two
  repeat' first | contradiction | split at last
  all_goals first
    | (obtain ⟨_,_,eq⟩ := bind_ok last; cases eq; exact results)
    | (unfold resume at last
       obtain ⟨_,_,more⟩ := bind_ok last
       obtain ⟨_,_,eq⟩ := bind_ok more
       cases eq; split <;> exact results)

private theorem loaded_bundle {n name vs} (loaded : Route.Loaded f a n name vs) :
    a.bundle = f.bundle := by
  obtain ⟨_,_,_,values,fn,_⟩ := loaded
  rw [pop_shape fn,popArgs_shape values]

theorem bundle_step (tracked : Tracked a f) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : g.bundle = bundleAfter f op := by
  unfold step at ok
  cases route with
  | basic plain => exact (Entry.basic tracked plain ok).bundle
  | refused _ reject => rw [reject] at ok; contradiction
  | partialApp _ _ _ load save =>
    rw [save] at ok
    cases ok
    have h := loaded_bundle load
    exact h
  | apply _ _ load _ called _ _ =>
    obtain ⟨_,_,loaded,_⟩ := load
    rw [called] at ok
    obtain ⟨_,_,back⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok back
    cases eq
    have h := loaded_bundle loaded
    exact h
  | invoke _ _ _ entered _ called _ handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨_,left,rfl,_⟩ := handoff done g ran res
    have h := leave_bundle left
    rw [(enter_mixed entered).1] at h
    exact h

private theorem paired {i j u v tail}
    (ok : leave a b args out target (some ((i,u)::(j,v)::tail)) = .ok g)
    (post : Pair t.tag b) (yes : ¬u.resource) (also : ¬v.resource)
    (ne : i ≠ j) (x : i ∉ columns tail) (y : j ∉ columns tail) : Protected t.tag i j g := by
  obtain ⟨_,_,_,_,start,last,_,rel,_,vars,_⟩ := leave_effects ok
  simp only [Option.getD_some] at rel
  cases eq : b.bundle with
  | none => rw [eq] at rel; cases rel
  | some fields =>
    rw [eq] at rel
    simp only [Option.getD_some] at rel
    cases rel with
    | cons first next stable =>
      cases next with
      | cons second _ rest =>
        intro tag z val
        rw [vars,stable.stable (by
          have keep : columns ((j,v)::tail) = j :: columns tail := by simp [columns,also]
          rw [keep]; simp [ne,x]),first.value yes] at tag
        rw [vars,rest.stable y,second.value also] at val
        exact post eq tag val

theorem received (tracked : Tracked a f) (offer : Offers ps t d sub) (raw : Raw ps t f) (fit : Matches ps t s f)
    (good : ValidSite ps t s op) (route : Route ps d sub f op) (ok : step ps d f op = .ok g) :
    ∀ ⦃x y⦄, guard t s op = some (x,y) → Protected t.tag x y g := by
  intro x y saved
  have changes := (completed tracked route ok).changes
  unfold OperandSafety.Calls.guard at saved
  split at saved
  · rename_i tk _ _ _ _ _ _ _ _
    split at saved
    · rename_i test
      cases saved
      simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,
        Bool.eq_false_iff] at test
      cases route with
      | basic => contradiction
      | refused _ reject => unfold step at ok; rw [reject] at ok; contradiction
      | @invoke _ _ _ _ _ p _ _ pick _ _ entered _ call proof handoff =>
        unfold step at ok
        rw [call] at ok
        obtain ⟨done,ran,res⟩ := bind_ok ok
        obtain ⟨_,left,rfl,_⟩ := handoff _ _ ran res
        have name : p.name = tk.text := by
          have h := Array.find?_some pick
          exact beq_iff_eq.mp h
        obtain ⟨⟨⟨⟨⟨promised,u⟩,v⟩,ne⟩,x⟩,y⟩ := test
        have input := direct fit good pick entered s!"Call {p.name}"
        have h := offer proof input (.direct entered _) (raw.direct entered _) ran
        rw [←name] at promised
        have hpair := paired (t := t) left (h.branch promised) u v ne (by simpa using x) (by simpa using y)
        exact hpair
    contradiction
  simp only [Option.filter_eq_some_iff,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff] at saved
  intro tag v val
  rw [changes.stable (x := x) (by simpa using saved.2.1)] at tag
  rw [changes.stable (x := y) (by simpa using saved.2.2)] at val
  exact fit.info.guarded saved.1 tag val


theorem advance_info (tracked : Tracked a f) (offer : Offers ps t d sub)
    (raw : Raw ps t f) (fit : Matches ps t s f) (good : ValidSite ps t s op)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) : Info t (advance ps t s op) g := by
  refine ⟨Active.advance_mark (s := current s) fit.info.test ok,?_,
    received tracked offer raw fit good route ok,?_⟩
  · have h : Active.Fits {(current s) with holes := f.vacant} f :=
      ⟨fit.info.facts,⟨{},by simp [current],by simp [Active.Knows],by simp⟩,
        fit.info.test,.unknown,by simp [Active.Reads,current]⟩
    have know := Active.advance_facts h ok (completed tracked route ok).changes
    exact know
  · intro fresh
    rw [bundle_step tracked route ok]
    cases op <;> first | contradiction | exact fit.info.fresh fresh

private theorem gathered {xs} (fit : Matches ps t s f)
    (test : gives t (s,.gather xs))
    (ok : step ps d f (.gather xs) = .ok g) : Pair t.tag g := by
  simp only [step,executeOp] at ok
  cases ok
  intro x a y b tail hit
  cases hit
  simp only [gives,Bool.or_eq_true,beq_iff_eq] at test
  intro tag v val
  rcases test with got|bad
  · obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp got
    exact fit.vars (m := .scalar) (by simp [eq]) val
  · cases known : s.facts.lookup x with
    | none => simp [known] at bad
    | some n =>
      have eq := fit.info.facts.lookup known
      rw [tag] at eq
      cases eq
      simp [known] at bad

theorem pair_step (tracked : Tracked a f) (fit : Matches ps t s f)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) (old : Pair t.tag f)
    (test : gives t (s,op)) : Pair t.tag g := by
  by_cases special : ∃ xs, op = .gather xs
  · obtain ⟨xs,rfl⟩ := special
    exact gathered fit test ok
  have eq : g.bundle = f.bundle := by
    rw [bundle_step tracked route ok]
    cases op <;> first | rfl | exact False.elim (special ⟨_,rfl⟩)
  have keep : s.fresh || (FrameInputs.touched op).isEmpty := by
    cases op <;> first | exact test | exact False.elim (special ⟨_,rfl⟩)
  intro x u y v tail hit
  rw [eq] at hit
  rcases Bool.or_eq_true_iff.mp keep with fresh|stable
  · rw [fit.info.fresh fresh] at hit; contradiction
  have empty := List.isEmpty_iff.mp stable
  have ch := (completed tracked route ok).changes
  intro tag z val
  rw [ch.stable (x := x) (by simp [empty])] at tag
  rw [ch.stable (x := y) (by simp [empty])] at val
  exact old hit tag val

end Accord.Run.Entry.Operand.Call
