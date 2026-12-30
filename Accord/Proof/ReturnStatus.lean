import Accord.Proof.ReturnValues
import Accord.Proof.EnterReady

/-! 调用者虽已弹出普通值，原来的实参名仍可用。只读形参在整个子过程内
    保持原绑定，包括从未激活的形参。 -/
namespace Accord.Run.Entry
open NameBalance

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure}
    {a f : Frame} {args : List Input.Arg} {layout : Option ReturnCheck.Fields}

structure Status (caller done : Frame) (args : List Input.Arg) (output dst : Option Nat)
    (layout : Option ReturnCheck.Fields) : Prop extends Payload done args layout where
  original : Available caller args
  shared : ∀ ⦃i x⦄, args[i]? = some (.shared,x) → done.env (i+1) = caller.env x
  target : dst.isSome = output.isSome

theorem status {caller child done : Frame} {q : Procedure} {pre t dst slots}
    (parent : Access.Verified code (n+1) d p a)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args dst layout slots]))
    (before : Walk code.items d (Access.Verified code n (d+1)) a a pre f)
    (pick : code.items.find? (·.name == t.text) = some q)
    (entry : enter f args (Cross q args layout) = .ok (caller,child))
    (proof : Access.Verified code n (d+1) q (stamp child s!"Call {q.name}"))
    (ran : executeCode code.items (d+1) q.code (stamp child s!"Call {q.name}") = .ok done) :
    Status caller done args q.output dst layout := by
  obtain ⟨⟨other,find,fit⟩,named,_⟩ := prepare parent next before
  rw [pick] at find
  cases find
  obtain ⟨modes,flag⟩ := Bool.and_eq_true_iff.mp fit
  have eq := Route.modes_eq modes
  obtain ⟨rest,mix⟩ := enter_mixed entry
  refine ⟨payload parent next pick entry proof ran,?_,?_,beq_iff_eq.mp flag⟩
  · rw [rest]; exact named
  intro i x hit
  have pos : q.modes[i]? = some .shared := by rw [←eq,List.getElem?_map,hit]; rfl
  have rd : Lower.canWrite q.modes (i+1) = false :=
    Bool.eq_false_iff.mpr fun yes => (Access.formal pos).mp yes rfl
  rw [(proof.entry.2.2 ran).binding rd,rest]
  change child.env (i+1) = f.env x
  have src := mix.binding _ _ hit
  simp only [Input.Bound,Passing.heap,↓reduceIte] at src
  split at src
  · rename_i vac
    rcases count_one (named (List.mem_of_getElem? hit) rfl) with real|empty
    · exact absurd (List.contains_iff_mem.mp vac) real.2
    exact src.1.trans empty.1.symm
  obtain ⟨_,old,new,_⟩ := src
  exact new.trans old.symm

end Accord.Run.Entry
