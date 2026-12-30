import Accord.Proof.MainExit

/-! 闭包实参保存在普通值中，完整应用从独立空帧开始。目标和清理约定
    由函数值的构造位置取得，不能只因为实际返回成功就假设资源已清空。 -/
namespace Accord.Run.Closure
open Acceptance Physical Entry

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure} {f a g s : Frame}
    {name : String} {args : List Value} {ix : Std.Legacy.Range}

private theorem transports {left right : Op → Bool} (each : ∀ op, left op → right op)
    {body : Code} (h : body.allOps left) : body.allOps right := by
  have list {xs : List Op} (ok : xs.all left) : xs.all right :=
    List.all_eq_true.mpr fun op m => each op (List.all_eq_true.mp ok op m)
  induction body with
  | block => exact list h
  | exit => rfl
  | seq _ _ x y | branch _ _ x y =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨x one,y two⟩
  | loop _ _ ih =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨list one,ih two⟩

theorem target (source : Origin.Source code.items name) :
    ∃ q, code.items.find? (·.name == name) = some q ∧ ExitPorts.standalone q := by
  obtain ⟨fromOp,member,used⟩ := source
  have valid : (code.items.find? (·.name == name)).any ExitPorts.standalone := by
    apply Classical.byContradiction
    intro bad
    suffices fromOp.code.allOps (Origin.avoids name) by rw [used] at this; contradiction
    refine transports ?_ (code.closures _ member)
    intro op ok
    cases op <;> try rfl
    all_goals
      simp only [Origin.avoids,bne_iff_ne]
      rintro rfl
      exact bad ok
  cases found : code.items.find? (·.name == name) with
  | none => rw [found] at valid; contradiction
  | some q => rw [found] at valid; exact ⟨q,rfl,valid⟩

theorem completed {count} (src : Origin.Sourced code.items f)
    (read : Route.Loaded f a count name args)
    (pick : code.items.find? (·.name == name) = some p)
    (spread : Route.spread a args p.arity = .ok (s,ix))
    (proof : Access.Verified code n d p s)
    (ran : executeCode code.items d p.code s = .ok g) :
    EmptyStore g ∧ ∃ v, finish g = .ok v := by
  obtain ⟨q,found,valid⟩ := target (code := code) (src.loaded read).1
  rw [pick] at found; cases found
  have shape := Route.spread_shape spread
  have zero : ∀ j, NameBalance.count s j = 0 := by rw [shape]; exact fun _ => rfl
  have clear := empty_store proof ran (by rw [shape]; intro; rfl) (by rw [shape])
    (ExitPorts.standalone_counts valid zero proof ran)
  have tracked : Tracked s s := by
    have h := proof.entry.1
    cases n <;> rw [Origin.Verified] at h
    · contradiction
    exact h.2.1
  obtain ⟨ret,stack,has⟩ := ReturnControl.end_state proof.member tracked (by rw [shape]) ran
  obtain ⟨v,value⟩ := Option.isSome_iff_exists.mp has
  exact ⟨clear,v,finish_empty clear ret value stack⟩

end Accord.Run.Closure
