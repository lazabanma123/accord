import Accord.Proof.ActiveFault
import Accord.Proof.OperandSafety
import Accord.Proof.TaskSafety

/-! 从真实主入口开始。子帧必须来自已经到达的调用点，使用相同的
    查找、实参与装入结果。这里不要求执行成功，也不要求任何运行时断言。 -/
namespace Accord.Run.Safety
open Acceptance Entry

inductive Entered (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat) :
    Nat → Procedure → Frame → Prop where
  | main (pick : program.code.items.find? (·.name == "main") = some p) :
      Entered program trace fuel limit 1 p (initial trace fuel limit program.grants)
  | direct {p q : Procedure} (parent : Entered program trace fuel limit d p root)
      (here : Before program.code.items d p.code root (.invoke t args target fields slots) f)
      (pick : program.code.items.find? (·.name == t.text) = some q)
      (entry : enter f args (Cross q args fields) = .ok (caller,child))
      (called : Routed program.code.items d f (.invoke t args target fields slots) q
        (stamp child s!"Call {q.name}") (back q caller args target fields)) :
      Entered program trace fuel limit (d+1) q (stamp child s!"Call {q.name}")
  | applied {p q : Procedure} (parent : Entered program trace fuel limit d p root)
      (here : Before program.code.items d p.code root (.apply t count) f)
      (load : Route.Loaded f caller count name args)
      (pick : program.code.items.find? (·.name == name) = some q)
      (arity : args.length = q.arity)
      (filled : Route.spread caller args q.arity = .ok (child,ix))
      (called : Routed program.code.items d f (.apply t count) q child (restore caller)) :
      Entered program trace fuel limit (d+1) q child

/-- 将递归证明索引统一到解释器的深度预算。 -/
structure FrameOK (code : CheckedProcedures) (d : Nat) (p : Procedure) (s : Frame) : Prop where
  depth : d ≤ 128
  verified : Access.Verified code (128-d+1) d p s
  inputs : Active.Bound (Active.infer code.items) ((Active.infer code.items).start p.name) s
  start : Operand.Start s
  params : Operand.Params code.items p s
  names : Presence.check (NameBalance.count s) p.code
  pending : TaskSafety.Ready (TaskSafety.infer code.items) p s

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p q : Procedure} {s f : Frame} {d : Nat} {code : CheckedProcedures}

private theorem empty_names {ps p} (check : Presence.checkOne ps p)
    (used : PortScan.usesEmpty ps p.name)
    (plain : s.env = SHITalgebra.Owner.empty ∧ s.vacant = []) :
    Presence.check (NameBalance.count s) p.code := by
  have eq : NameBalance.count s = fun _ => 0 := by
    funext i
    rw [NameBalance.count,plain.1,plain.2]
    rfl
  rw [eq]
  simp only [Presence.checkOne,Bool.and_eq_true,used,Bool.not_true,Bool.or_false] at check
  exact check.2

private theorem direct_names {ps args fields caller child} (check : Presence.checkOne ps q)
    (modes : List.map Prod.fst (α := Input.Arg) args = q.modes)
    (ports : ResultPorts.compatible (ReturnCheck.view q).layout fields)
    (mix : MixedInputs caller child args (Cross q args fields)) :
    Presence.check (NameBalance.count (stamp child s!"Call {q.name}")) q.code := by
  have eq : NameBalance.count (stamp child s!"Call {q.name}") =
      PortScan.inputs q.modes (Cross q args fields) := by
    funext i
    rw [← modes]
    exact PortScan.input_counts mix i
  simp only [Presence.checkOne,Bool.and_eq_true] at check
  rw [eq,← PortScan.crosses_eq modes ports]
  exact check.1.2

private theorem same_load {n a b name name' args args'}
    (one : Route.Loaded f a n name args) (two : Route.Loaded f b n name' args') :
    a = b ∧ name = name' ∧ args = args' := by
  obtain ⟨_,_,_,read,pop,rfl⟩ := one
  obtain ⟨_,_,_,other,out,rfl⟩ := two
  cases (Except.ok.inj (read.symm.trans other))
  cases (Except.ok.inj (pop.symm.trans out))
  exact ⟨rfl,rfl,rfl⟩

theorem Entered.checked (ran : Entered program trace fuel limit d p s) :
    FrameOK program.code d p s := by
  have pass := program.safety
  induction ran with
  | main pick =>
    have named := Array.find?_some pick
    have same := (Active.from_check pass.active).entry _ (Array.mem_of_find?_eq_some pick)
      (by simp [PortScan.usesEmpty,named])
    exact ⟨by decide,Access.main_verified pick,⟨Active.empty_start same rfl,StoredShape.Trees.empty rfl⟩,
      .main,.main,empty_names (pass.present _ (Array.mem_of_find?_eq_some pick))
        (by simp [PortScan.usesEmpty,named]) ⟨rfl,rfl⟩,
      TaskSafety.empty_start rfl⟩
  | @direct d root t args target fields slots f caller child p q parent here pick entry called ih =>
    have route := Before.route ih.verified ih.depth here
    cases route with
    | basic no => contradiction
    | refused _ bad => exact False.elim (not_refused called bad)
    | invoke find room modes enter mix _ childProof _ =>
      cases Option.some.inj (pick.symm.trans find)
      cases Except.ok.inj (entry.symm.trans enter)
      obtain ⟨_,next,_⟩ := Before.verified_site ih.verified here
      have ports := (ReturnCheck.linked (next.allOps (program.code.results _ ih.verified.member) (.invoke t args target fields slots) (by simp)) pick).2
      have named := Array.find?_some pick
      have loan := TaskSafety.before pass.tasks ih.depth ih.verified ih.pending here
      have cover := supported (Active.from_check pass.active) ih.depth ih.verified ih.inputs here pick
      rw [show 128-d = 128-(d+1)+1 by omega] at childProof
      exact ⟨room,childProof,cover entry _,.direct entry _,
        Operand.Params.direct pass.operands ih.depth ih.verified ih.start ih.params here pick entry _,
        direct_names (pass.present _ (Array.mem_of_find?_eq_some pick)) modes ports mix,
        loan (beq_iff_eq.mp named) modes entry _⟩
  | @applied d root t count f caller name args child ix p q parent here load pick arity filled called ih =>
    have route := Before.route ih.verified ih.depth here
    cases route with
    | basic no => contradiction
    | refused _ bad => exact False.elim (not_refused called bad)
    | partialApp _ _ _ _ save =>
      have impossible := (called (fun _ _ => .error "")).symm.trans (save _)
      contradiction
    | apply find room fetched empty _ childProof _ =>
      obtain ⟨_,_,loaded,_,fill⟩ := fetched
      obtain ⟨rfl,rfl,rfl⟩ := same_load load loaded
      cases Option.some.inj (pick.symm.trans find)
      cases Except.ok.inj (filled.symm.trans fill)
      rw [show 128-d = 128-(d+1)+1 by omega] at childProof
      have emptyTarget : PortScan.usesEmpty program.code.items q.name := by
        rw [show q.name = name from by simpa using Array.find?_some pick]
        exact (Origin.Sourced.loaded (Before.arguments ih.verified here).1 load).1.checked
      have same := (Active.from_check pass.active).entry _ (Array.mem_of_find?_eq_some pick) emptyTarget
      exact ⟨room,childProof,⟨Active.empty_start same empty.2,StoredShape.Trees.closure filled⟩,
        .closure filled,Operand.Params.closure pass.operands ih.depth ih.verified ih.start ih.params
          here pick load arity filled,
        empty_names (pass.present _ (Array.mem_of_find?_eq_some pick)) emptyTarget empty,
        TaskSafety.closure_start filled⟩

end Accord.Run.Safety
