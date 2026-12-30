import Accord.Proof.CallInputs
import Accord.Proof.InputPaths

/-! 由静态方案、真实执行前缀和已经完成的子调用，推出调用和装入
    所需的物理默认堆与普通值。条件、时钟不改变这两类信息。 -/
namespace Accord.Run.Entry
open FrameInputs Physical

variable {code : CheckedProcedures} {p : Procedure} {f g a : Frame} {n d : Nat}
    {s u : State} {op : Op} {pre : List Op} {args : List Input.Arg}
    {t : Token} {target : Option Nat} {fields : Option (List (Nat × Ty))} {slots : List Nat}

theorem Change.holds (h : Change f g op) (before : Holds s f) : Holds (advance s op) g := by
  refine ⟨h.heap _ before.heap,?_⟩
  intro i mem
  simp only [advance,Std.HashSet.mem_insertMany_list,List.contains_iff_mem] at mem
  exact h.vars (mem.imp_left fun m => before.vars m)

theorem child_returns : Returns code.items d (Access.Verified code n (d+1)) := by
  intro q start done h ok
  exact ⟨(Bool.and_eq_true_iff.mp (code.access _ h.member)).1,(h.entry.2.2 ok).valid⟩

private theorem walk (w : Walk code.items d (Access.Verified code n (d+1)) a f pre g)
    (before : Holds s f) (ok : block s pre = some u) : Holds u g := by
  induction w generalizing s with
  | nil =>
    simp [block] at ok
    exact ok ▸ before
  | clock _ clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock
    exact ih ⟨before.heap,fun _ mem => before.vars mem⟩ ok
  | test _ test _ ih =>
    unfold popCond at test
    obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok test
    cases eq
    apply ih _ ok
    rw [popInt_shape hit]
    exact ⟨before.heap,fun _ mem => before.vars mem⟩
  | one bound r hit _ ih =>
    rw [block] at ok
    split at ok
    · exact ih (((completed bound r hit).ifPost child_returns).holds before) ok
    contradiction

/-- 装箱或追加前，普通列已经有值，资源列的默认堆仍在。
    即使指令本身没有成功，结论也来自被检查的前缀。 -/
theorem pack_inputs {fields : List (Nat × Ty)}
    (h : Access.Verified code (n+1) d p a)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) a a pre f)
    (kind : ∀ s, FrameInputs.require s op = packable s fields) :
    ∀ z ∈ fields, if z.2.resource then f.env 0 = some 0 else (f.vars[z.1]?).isSome := by
  obtain ⟨u,pass,ready⟩ := FrameInputs.before (code.inputs _ h.member) next
  have state := walk before h.entry.1.initial pass
  rw [kind] at ready
  rintro ⟨i,ty⟩ member
  have val := List.all_eq_true.mp ready _ member
  dsimp only at val ⊢
  split at val <;> rename_i which
  · rw [ite_eq_left which]; exact state.heap val
  rw [ite_eq_right which]
  exact Std.HashMap.mem_iff_isSome_getElem?.mp (state.vars (Std.HashSet.contains_iff_mem.mp val))

def SharesHeap (args : List Input.Arg) (target : Option Nat) (fields : Option (List (Nat × Ty))) :=
  fields.isSome || target.isSome || args.any (·.1.heap)

def Updates (f : Frame) (args : List Input.Arg) : Prop :=
  ∀ ⦃x⦄, (.update,x) ∈ args → ∃ v, f.vars[x]? = some v

theorem inputs (h : Access.Verified code (n+1) d p a)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots]))
    (before : Walk code.items d (Access.Verified code n (d+1)) a a pre f) :
    (SharesHeap args target fields → f.env 0 = some 0) ∧ Updates f args := by
  obtain ⟨u,pass,ready⟩ := FrameInputs.before (code.inputs _ h.member) next
  have endState := walk before h.entry.1.initial pass
  obtain ⟨heap,values⟩ := Bool.and_eq_true_iff.mp ready
  constructor
  · intro cross
    unfold SharesHeap at cross
    exact endState.heap (by simpa [cross] using heap)
  intro i mem
  have ok : u.vars.contains i := by
    have hit := List.all_eq_true.mp values _ mem
    change (false || u.vars.contains i) = true at hit
    exact hit
  exact Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp
    (endState.vars (Std.HashSet.contains_iff_mem.mp ok)))

end Accord.Run.Entry
