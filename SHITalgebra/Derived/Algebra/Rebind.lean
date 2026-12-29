import SHITalgebra.Derived.Algebra.Loop

/-! 同一所有者帧下，读、写和移交的检查与分配来源及资格无关。
证明中的参数是当前合法的依赖表，调用者仍保留自己的实际分配来源。 -/
namespace SHITalgebra.E.Dep.Flow
open Owner
open Renew (Cmd Cursor OK)

def independentCmd : Cmd → Bool
  | .event (.read _) | .event (.write _ _) | .event (.move _ _) => true
  | _ => false

def independent : Code → Bool
  | .block ops => ops.all independentCmd
  | .seq a b | .branch a b => independent a && independent b
  | .loop b => independent b

variable {s u : Cursor} {f : State} {p : Code}

private theorem unchangedTable {i : Cmd} (simple : independentCmd i = true)
    (pass : s.frame.advance [i.instr] = some f) :
    Renew.record s i = some s.book ∧ f.table = s.frame.table := by
  have ran := Frame.advance_iff.mp pass
  cases i with
  | free => contradiction
  | event e =>
    cases e with
    | alloc | root => contradiction
    | read x | write x _ =>
      refine ⟨rfl,?_⟩
      cases hx : s.frame.env x with
      | none => simp [Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,hx] at ran
      | some c =>
        have live := (s.frame.owns.cover c).mpr ⟨x,hx⟩
        simp [Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,hx,execute,
          Table.step,Table.lookup,live,Table.applyAt] at ran
        exact ran.2.symm
    | move x y =>
      refine ⟨rfl,?_⟩
      cases hx : s.frame.env x <;> cases hy : s.frame.env y <;>
        simp [Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,hx,hy,execute] at ran
      exact ran.2.symm

theorem independent_run {ops : List Cmd} (initial : OK s)
    (simple : ops.all independentCmd = true)
    (pass : s.frame.advance (ops.map Cmd.instr) = some f) :
    Renew.run s ops = some {s with frame := f} := by
  induction ops generalizing s with
  | nil =>
    have nil : s.frame.advance [] = some s.frame := Frame.advance_iff.mpr rfl
    have eq := Option.some.inj (nil.symm.trans pass)
    rw [← eq]; rfl
  | cons i ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at simple
    obtain ⟨head,tail⟩ := simple
    rw [List.map_cons,← List.singleton_append,Frame.advance_iff,eval_append] at pass
    obtain ⟨⟨e,t⟩,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    cases step : s.frame.advance [i.instr] with
    | none => unfold Frame.advance at step; split at step <;> grind
    | some g =>
      have pair := Prod.mk.inj (Option.some.inj (first.symm.trans (Frame.advance_iff.mp step)))
      obtain ⟨rfl,rfl⟩ := pair
      obtain ⟨recStep,eq⟩ := unchangedTable head step
      have links : s.links.filter (fun e => s.frame.table.live e.1) = s.links :=
        List.filter_eq_self.mpr fun ⟨_,_⟩ mem => initial.current mem
      have roles : s.allocators.filter s.frame.table.live = s.allocators :=
        List.filter_eq_self.mpr initial.providers
      have one : Renew.step s i = some {s with frame := g} := by
        simp [Renew.step,recStep,step,eq,Renew.Cursor.book,guard,Creation.History.retain,
          (Bundle.valid_iff ..).mpr initial.valid,links,roles]
      rw [Renew.run,one]
      exact ih (Renew.stepped one).2.1 tail (Frame.advance_iff.mpr rest)


-- 先验所有者程序一次，依赖表可由任意同帧的合法入口给出。
theorem independent_build (initial : OK s) (simple : independent p = true)
    (base : E.build s.frame p.program = some (f,p.plan)) :
    ∃ u, build s p = some u ∧ u.frame = f ∧ obligations u = obligations s := by
  induction p generalizing s f with
  | block ops =>
    simp only [Code.program,Code.plan,E.build] at base
    obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp base
    cases eq
    exact ⟨_,independent_run initial simple pass,rfl,rfl⟩
  | seq a b ih jh =>
    simp only [independent,Bool.and_eq_true] at simple
    simp only [Code.program,Code.plan,E.build] at base
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp base
    obtain ⟨⟨_,_⟩,two,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨m,first,eq,left⟩ := ih initial simple.1 one
    rw [← eq] at two
    obtain ⟨u,last,frame,right⟩ := jh (verified initial first).1 simple.2 two
    exact ⟨u,seq_iff.mpr ⟨m,first,last⟩,frame,right.trans left⟩
  | branch a b ih jh =>
    simp only [independent,Bool.and_eq_true] at simple
    simp only [Code.program,Code.plan,E.build] at base
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp base
    obtain ⟨⟨_,_⟩,two,done⟩ := Option.bind_eq_some_iff.mp more
    split at done
    case isFalse => contradiction
    rename_i agree
    cases done
    have aligned := (same_iff (E.verified one).1 (E.verified two).1).mp agree
    obtain ⟨u,pu,eu,ou⟩ := ih initial simple.1 one
    obtain ⟨v,pv,ev,ov⟩ := jh initial simple.2 two
    have eq := eu.trans (aligned.trans ev.symm)
    refine ⟨join u v,(branch_iff initial).mpr ⟨u,v,pu,pv,eq,rfl⟩,eu,?_⟩
    rw [obligations_join eq,ou,ov,sup_idem]
  | loop body ih =>
    simp only [Code.program,Code.plan,E.build] at base
    obtain ⟨⟨_,_⟩,one,done⟩ := Option.bind_eq_some_iff.mp base
    split at done
    case isFalse => contradiction
    rename_i agree
    cases done
    have aligned := (unchanged (E.verified one).1).mp agree
    obtain ⟨v,pv,ev,ov⟩ := ih initial simple one
    exact ⟨s,(loop_iff initial).mpr ⟨rfl,v,pv,balanced_iff.mpr
      ⟨aligned.trans ev.symm,ov.symm⟩⟩,rfl,rfl⟩

theorem rebind_loop (ok : OK s) (simple : independent p = true)
    (base : E.build s.frame (.loop p.program) = some (s.frame,.loop p.plan)) :
    build s (.loop p) = some s := by
  obtain ⟨u,pass,_⟩ := independent_build (p := .loop p) ok simple base
  rw [((loop_iff ok).mp pass).1] at pass
  exact pass

end SHITalgebra.E.Dep.Flow
