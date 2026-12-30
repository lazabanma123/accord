import Accord.Proof.Origin
import Accord.Proof.CallRoute

/-! 直接调用可以通过值栈、写回形参、返回列或共享堆交接函数值。
    动态调用把捕获值和本次实参依次装入独立空帧。 -/
namespace Accord.Run.Origin
open Physical
variable {ps : Array Procedure} {a b f g : Frame} {vs : List Value}

theorem empty (exec : Execution) : Sourced ps {exec} :=
  ⟨by intro _ mem; simp at mem,by intro _ _ e; simp at e,
    by intro _ e; contradiction,by intro _ _ e; simp at e⟩

namespace Sourced

theorem loaded {name n} (h : Sourced ps f) (read : Route.Loaded f a n name vs) :
    Source ps name ∧ Values ps vs ∧ Sourced ps a := by
  obtain ⟨args,rest,bound,popped,got,rfl⟩ := read
  obtain ⟨xs,tail⟩ := h.args popped
  obtain ⟨clos,out⟩ := tail.popped got
  cases clos with
  | closure atName left =>
    refine ⟨atName,?_,out⟩
    intro x m
    rcases List.mem_append.mp m with pre | post
    · exact left _ pre
    · exact xs _ post

theorem spread {n ix} (h : Values ps vs) (ok : Route.spread f vs n = .ok (g,ix)) :
    Sourced ps g := by
  unfold Route.spread at ok
  refine fold_ok (fun p : Frame × Std.Legacy.Range => Sourced ps p.1) (empty _) ok ?_
  intro x mem p hp t hit
  split at hit
  · cases hit; exact hp
  · cases hit; exact ⟨hp.stack,hp.vars.insert (h x mem),hp.result,hp.trees⟩

theorem finished {v} (h : Sourced ps f) (done : finish f = .ok v) : Known ps v := by
  unfold finish at done
  repeat' first | contradiction | split at done
  obtain ⟨_,_,eq⟩ := bind_ok done
  cases eq
  exact h.result (by assumption)

theorem entered {args cross} (h : Sourced ps f) (ok : enter f args cross = .ok (a,b)) :
    Sourced ps a ∧ Sourced ps b := by
  unfold enter at ok
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := bind_ok ok
  obtain ⟨hv,hr⟩ := h.args pop
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨r,fold,eq⟩ := bind_ok more
    cases eq
    refine ⟨hr,?_⟩
    suffices keep : Values ps r.1 ∧ Sourced ps r.2.1 from keep.2
    refine fold_ok (fun z : List Value × Frame × List Input.Site × Std.Legacy.Range =>
      Values ps z.1 ∧ Sourced ps z.2.1) ?_ fold ?_
    · have init := empty (ps := ps) f.exec
      first | exact ⟨hv,init⟩ | exact ⟨hv,⟨init.stack,init.vars,init.result,h.trees⟩⟩
    rintro ⟨mode,id⟩ _ p hp t hit
    clear ok more fold
    dsimp only at hit
    repeat' first | contradiction | split at hit
    all_goals
      cases hit
      first
      | exact ⟨hp.1,hp.2.same rfl rfl rfl rfl⟩
      | exact ⟨hp.1,⟨hp.2.stack,hp.2.vars.insert (h.vars (by assumption)),hp.2.result,hp.2.trees⟩⟩
      | rename_i x tail eq
        have prev := hp.1
        rw [eq] at prev
        exact ⟨fun _ m => prev _ (List.mem_cons_of_mem _ m),
          ⟨hp.2.stack,hp.2.vars.insert (prev x (by simp)),hp.2.result,hp.2.trees⟩⟩

private theorem resumed {ports handed} (h : Sourced ps f) (hb : Sourced ps b)
    (ok : resume a b f ports handed = .ok g) : Sourced ps g := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨_,_,eq⟩ := bind_ok rest
  cases eq
  split <;> exact ⟨h.stack,h.vars,h.result,hb.trees⟩

theorem returned {args output target fields} (h : Sourced ps a) (hb : Sourced ps b)
    (ok : leave a b args output target fields = .ok g) : Sourced ps g := by
  by_cases layout : ResultPorts.compatible b.bundle fields = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have params := fold_ok (fun z : Frame × List Nat × List Nat × List Nat × Std.Legacy.Range =>
    Sourced ps z.1) (h.same rfl rfl rfl rfl) one (by
      rintro ⟨mode,id⟩ _ p hp t hit
      clear ok rest one
      dsimp only at hit
      cases mode <;> simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
        Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at hit
      all_goals repeat' first | contradiction | split at hit
      all_goals
        cases hit
        first | exact hp.same rfl rfl rfl rfl
              | exact ⟨hp.stack,hp.vars.insert (hb.vars (by assumption)),hp.result,hp.trees⟩)
  obtain ⟨v,two,last⟩ := bind_ok rest
  clear ok one rest
  have results := fold_ok (fun z : Frame × List Nat × List Nat × List (Nat × Ty) =>
    Sourced ps z.1) params two (by
      rintro ⟨src,ty⟩ _ p hp t hit
      clear two last
      dsimp only at hit
      repeat' first | contradiction | split at hit
      all_goals
        cases hit
        first | exact hp.same rfl rfl rfl rfl
              | exact ⟨hp.stack,hp.vars.insert (hb.vars (by assumption)),hp.result,hp.trees⟩)
  clear two
  repeat' first | contradiction | split at last
  all_goals
    first
    | (obtain ⟨_,fin,eq⟩ := bind_ok last; cases eq; exact results.pushed (hb.finished fin))
    | (refine resumed ?_ hb last; first
       | exact results.same rfl rfl rfl rfl
       | exact results.pushed (hb.result (by assumption)))

end Sourced
end Accord.Run.Origin
