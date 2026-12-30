import Accord.Proof.OperandSafetyPath
import Accord.Proof.OperandSafetyInvoke
import Accord.Proof.OperandSafetyApply
import Accord.Proof.ControlFlow

/-! 仅从可执行复核和真实入口出发，证明整槽指令所需的操作数及固定槽未占用。
    返回摘要按本次真实调用深度归纳，不要求调用图无环。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {code : CheckedProcedures} {t : Table} {ps : Array Procedure} {d n : Nat}
    {p : Procedure} {f g : Frame} {sub : ChildProof} {op : Op}

private theorem provisions (pass : valid ps t) (h : p ∈ ps) :
    Ready ps t (claim t p.name) (sites ps t p) := by
  unfold valid at pass
  obtain ⟨all,each⟩ := Bool.and_eq_true_iff.mp pass
  intro s op mem
  have found : (s,op) ∈ ps.toList.flatMap (sites ps t) :=
    List.mem_flatMap.mpr ⟨p,by simpa using h,mem⟩
  have check := Array.all_eq_true_iff_forall_mem.mp each
  obtain ⟨req,fields⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ found)
  have claims := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (check p h)).1
  refine ⟨req,?_,?_,?_,listed h mem,List.all_eq_true.mp fields⟩
  · intro p member i m param
    obtain ⟨ne,arg⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (check p member)).2 _ param)
    exact ⟨by simpa using ne,List.all_eq_true.mp arg _ found⟩
  · intro known
    have ret := claims.1
    simp only [known,Bool.not_true,Bool.false_or] at ret
    exact List.all_eq_true.mp ret _ mem
  · intro known
    have ret := claims.2
    simp only [known,Bool.not_true,Bool.false_or] at ret
    exact List.all_eq_true.mp ret _ mem

private theorem move (offer : Offers ps t d sub) : Move ps t d sub := by
  intro s a f g op tracked fit raw good whereAt fields route ok
  refine ⟨⟨?_,post_vars fit ok (completed tracked route ok).changes,?_,
    advance_info tracked offer raw fit good route ok⟩,
    preserve offer raw fit whereAt fields good route ok⟩
  · cases op
    case invoke => exact invoke_stack offer raw fit good route ok
    case apply => exact apply_stack tracked.runtime offer raw fit good route ok
    all_goals exact basic_stack tracked raw fit rfl ok
  · intro h
    cases op <;> try contradiction
    simp only [step,executeOp] at ok
    cases ok
    exact fit.entry h

private theorem initial (start : Start f) (input : Incoming ps t p f) (raw : Raw ps t f) :
    Live ps t (claim t p.name) (starts t p) f := by
  have noFields : f.bundle = none := by
    cases start with
    | main => rfl
    | direct hit _ => exact (Access.enter_shape hit).2.1
    | closure fill => rw [Route.spread_shape fill]
  refine ⟨⟨nil,input,fun _ => start.heap,trivial,by simp [starts,Active.Knows],
    by simp [starts],fun _ => noFields⟩,raw,?_,by simp [Pair,noFields]⟩
  have clear : f.result = none := by
    cases start with
    | main => rfl
    | direct hit _ => simpa only [stamp] using direct_blank hit
    | closure fill => rw [Route.spread_shape fill]
  simp [clear]

private theorem children (eq : n + (d+1) = 129) :
    Route.Children code.items d (Sound code n (d+1)) := by
  intro q member room start tracked
  have bound := procedure_sound (code := code) (depth := d+1) member tracked (by omega)
  rw [show 129 - (d+1) = n by omega] at bound
  exact bound

theorem delivered (pass : valid code.items t) (eq : n + d = 129)
    (checked : Sound code n d p f) (input : Incoming code.items t p f)
    (start : Start f) (raw : Raw code.items t f)
    (ok : executeCode code.items d p.code f = .ok g) : Delivered code.items t p g := by
  induction n generalizing d p f g with
  | zero => rw [Sound] at checked; contradiction
  | succ n ih =>
    have offer : Offers code.items t d (Sound code n (d+1)) :=
      fun _ _ _ proof incoming entry ask ran => ih (by omega) proof incoming entry ask ran
    rw [Sound,ok] at checked
    obtain ⟨member,tracked,last,_,_,_,_,out,⟨_,clk,run⟩,_⟩ := checked
    have done := (visit (children (by omega)) (move offer) (tracked.clock clk) run
      ((initial start input raw).clock clk) (provisions pass member)).1
    constructor
    · rw [out]
      exact Origin.Sourced.same done.raw rfl rfl rfl rfl
    case branch =>
      rw [out]
      exact fun req _ _ _ _ _ hit => done.branch req hit
    intro req
    have empty : f.stack = [] := by
      cases start with
      | main => rfl
      | direct hit _ => exact (Access.enter_shape hit).2.2
      | closure fill => rw [Route.spread_shape fill]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (ReturnControl.end_state member tracked empty ok).2.2
    have heq : last.result = some v := by rw [out] at hv; exact hv
    obtain ⟨k,rfl⟩ := done.scalar req v heq
    exact ⟨k,hv⟩

theorem current (audit : valid code.items t) (depth : d ≤ 128)
    (h : Access.Verified code n d p f) (start : Start f) (input : Incoming code.items t p f)
    (raw : Raw code.items t f) (here : Before code.items d p.code f op g) :
    ∃ s, Matches code.items t s g ∧ need s op ∧ ValidSite code.items t s op ∧ Raw code.items t g := by
  have tracked : Tracked f f := by
    have origin := h.entry.1
    cases n <;> rw [Origin.Verified] at origin
    · contradiction
    exact origin.2.1
  have offer : Offers code.items t d (Sound code (128-d) (d+1)) :=
    fun _ _ _ proof incoming entry ask ran => delivered audit (by omega) proof incoming entry ask ran
  exact before (children (by omega)) (move offer) tracked here (initial start input raw)
    (provisions audit h.member)

end Accord.Run.Entry.Operand.Call

namespace Accord.Run.Entry.Operand
open Physical Acceptance NameBalance OperandSafety.Calls

variable {code : CheckedProcedures} {p q : Procedure} {d n : Nat} {root f : Frame} {op : Op}
    {pre : List Op}

def Params (ps : Array Procedure) (p : Procedure) (f : Frame) :=
  Call.Incoming ps (guess ps) p f ∧ Call.Raw ps (guess ps) f

theorem Params.main : Params ps p (Acceptance.initial events fuel limit grants) := by
  refine ⟨?_,Origin.empty _⟩
  intro i m _ v hit
  simp [Acceptance.initial] at hit

theorem Params.direct {tk args target outputs slots cross caller child}
    (audit : OperandSafety.Calls.check code.items) (depth : d ≤ 128)
    (h : Access.Verified code n d p root) (start : Start root) (input : Params code.items p root)
    (here : Before code.items d p.code root (.invoke tk args target outputs slots) f)
    (pick : code.items.find? (·.name == tk.text) = some q)
    (entered : enter f args cross = .ok (caller,child)) (label : String) :
    Params code.items q (stamp child label) := by
  obtain ⟨_,fit,_,good,raw⟩ := Call.current audit depth h start input.1 input.2 here
  exact ⟨Call.direct fit good pick entered label,raw.direct entered label⟩

theorem Params.closure {tk count name args caller child ix}
    (audit : OperandSafety.Calls.check code.items) (depth : d ≤ 128)
    (h : Access.Verified code n d p root) (start : Start root) (input : Params code.items p root)
    (here : Before code.items d p.code root (.apply tk count) f)
    (pick : code.items.find? (·.name == name) = some q)
    (loaded : Route.Loaded f caller count name args) (arity : args.length = q.arity)
    (filled : Route.spread caller args q.arity = .ok (child,ix)) :
    Params code.items q child := by
  obtain ⟨_,fit,_,good,raw⟩ := Call.current audit depth h start input.1 input.2 here
  exact ⟨Call.indirect fit good pick loaded arity filled,raw.closure loaded filled⟩

def Inputs (f : Frame) : Op → Prop
  | .mem (.create _ slot _) _ => Memory.Scalar f ∧ f.heap.data slot = none
  | .mem (.write ..) _ | .fresh .. | .acquire .. => Memory.Scalar f
  | _ => True


/-- 到达的操作包括可能失败的下一条，不要求它已成功执行。 -/
theorem inputs (audit : OperandSafety.Calls.check code.items) (depth : d ≤ 128)
    (h : Access.Verified code (n+1) d p root) (start : Start root) (input : Params code.items p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (here : Before code.items d p.code root op f) : Inputs f op := by
  obtain ⟨u,fit,needed,ok,_⟩ := Call.current audit depth h start input.1 input.2 here
  cases op <;> try trivial
  case fresh | acquire => exact fit.scalar (by simpa [need] using needed)
  clear ok
  rename_i i label
  cases i <;> try trivial
  case write => exact fit.scalar (by simpa [need] using needed)
  case create x slot v =>
    simp only [need,Bool.and_eq_true,beq_iff_eq] at needed
    obtain ⟨⟨rfl,entry⟩,pos⟩ := needed
    refine ⟨fit.scalar pos,?_⟩
    rcases fit.entry entry with shared | empty
    · have free := (count_zero (mem_inputs h next before).2).1
      rw [shared] at free
      contradiction
    exact empty slot

end Accord.Run.Entry.Operand
