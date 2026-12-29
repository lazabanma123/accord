import SHITalgebra.Core.Call.StackWhile
import SHITalgebra.Core.Control.Jump

/-! 混合借用循环内的一次二臂选择。跳转发生在完整轮次之间。
各次调用内部已按 ScopeStack 清理。判断点和正常出口采用相同的资源契约。 -/
namespace SHITalgebra.Owner.StackJump
open Borrow (Loans)
open StackSeries (State Trace)
open StackRounds (Round)
open Structured (Code)
open Jump (Flow)

structure Arm where
  rounds : List Round
  flow : Flow

structure Loop where
  test : List Round
  before : List Round
  arms : Bool → Arm
  after : List Round

-- 在目标位置比较。跳转时不拼入不可达的循环体后段。
def edge (p : Loop) (b : Bool) : List Round :=
  p.before ++ (p.arms b).rounds ++
    match (p.arms b).flow with
    | .fallthrough => p.after ++ p.test
    | .continueLoop => p.test
    | .breakLoop => []

-- 空列表表示本次条件为假。每个选择表示条件为真并选取对应臂。
-- 同一规则展开资源轮次和已检查的代码，break 之后不再读取选择。
def trace {α : Type} (p : Loop) (steps : Bool → List α) : List Bool → List α
  | [] => []
  | b :: bs =>
    if (p.arms b).flow = .breakLoop then steps b else steps b ++ trace p steps bs

variable {p : Loop} {b : Bool} {base : Loans} {x : Name} {a head out : State}
  {first rest : List Code} {edges : Bool → List Code} {tail : List Round}
  {ops : List Instr} {full : Bool} {h : Heap} {s : Slot}

theorem continue_edge (go : (p.arms b).flow = .continueLoop) :
    edge p b = p.before ++ (p.arms b).rounds ++ p.test := by
  simp [edge,go]

theorem break_edge (stop : (p.arms b).flow = .breakLoop) :
    edge p b = p.before ++ (p.arms b).rounds := by
  simp [edge,stop]

theorem break_stops {α : Type} (stop : (p.arms b).flow = .breakLoop)
    (steps : Bool → List α) (bs : List Bool) :
    trace p steps (b :: bs) = steps b := by
  simp [trace,stop]

-- 首次条件只执行一次。检查器分别生成两条边，不需要预知选择次数。
def check (base : Loans) (x : Name) (a : State) (p : Loop) :
    Option (State × List Code × (Bool → List Code)) := do
  let (head,first) ← StackRounds.check base x a p.test
  let yes ← StackBackedge.loop? base x head (edge p true)
  let no ← StackBackedge.loop? base x head (edge p false)
  return (head,first,fun b => if b then yes else no)

theorem check_iff : check base x a p = some (head,first,edges) ↔
    StackRounds.check base x a p.test = some (head,first) ∧
    ∀ b, StackRounds.check base x head (edge p b) = some (head,edges b) := by
  constructor
  · intro ok
    obtain ⟨⟨mid,cs⟩,start,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨yes,left,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨no,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    refine ⟨start,fun b => ?_⟩
    cases b
    · exact StackBackedge.loop_iff.mp right
    · exact StackBackedge.loop_iff.mp left
  · rintro ⟨start,both⟩
    have same : (fun b : Bool => if b then edges true else edges false) = edges := by
      funext b; cases b <;> rfl
    simp [check,start,StackBackedge.loop_iff.mpr (both true),
      StackBackedge.loop_iff.mpr (both false),same]

-- 每次回边均从 H 出发并恢复 H。break 直接交接到出口 H。
theorem trace_checked (ok : check base x a p = some (head,first,edges)) (bs : List Bool) :
    StackRounds.check base x head (trace p (edge p) bs) = some (head,trace p edges bs) := by
  have both := (check_iff.mp ok).2
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases stop : (p.arms b).flow = .breakLoop
    · rw [break_stops stop,break_stops stop]
      exact both b
    · simp only [trace,ite_eq_right stop,StackRounds.check_append,both b]
      simp [ih]

theorem unroll (ok : check base x a p = some (head,first,edges)) (bs : List Bool) :
    StackRounds.check base x a (p.test ++ trace p (edge p) bs) =
      some (head,first ++ trace p edges bs) := by
  rw [StackRounds.check_append,(check_iff.mp ok).1]
  simp [trace_checked ok bs]

-- 反向取空选择和各一次单臂选择即可。只要求判断点一致，允许两臂生成不同代码。
theorem all_traces_iff : (∃ cs es, check base x a p = some (head,cs,es)) ↔
    ∀ bs, ∃ code, StackRounds.check base x a (p.test ++ trace p (edge p) bs) =
      some (head,code) := by
  constructor
  · rintro ⟨cs,es,ok⟩ bs
    exact ⟨_,unroll ok bs⟩
  · intro all
    obtain ⟨cs,start⟩ := all []
    simp only [trace,List.append_nil] at start
    have each (b : Bool) : ∃ ds, StackRounds.check base x head (edge p b) = some (head,ds) := by
      obtain ⟨code,one⟩ := all [b]
      have single : trace p (edge p) [b] = edge p b := by simp [trace]
      rw [single,StackRounds.check_append,start] at one
      cases step : StackRounds.check base x head (edge p b) with
      | none => simp [step] at one
      | some pair =>
        obtain ⟨g,ds⟩ := pair
        simp [step] at one
        obtain ⟨rfl,_⟩ := one
        exact ⟨ds,rfl⟩
    obtain ⟨yes,left⟩ := each true
    obtain ⟨no,right⟩ := each false
    refine ⟨cs,(fun b => if b then yes else no),check_iff.mpr ⟨start,?_⟩⟩
    intro b
    cases b
    · exact right
    · exact left

theorem exit_ready (start : StackRounds.Ready base x a)
    (ok : check base x a p = some (head,first,edges)) :
    StackRounds.Ready base x head :=
  StackRounds.exit_ready start (check_iff.mp ok).1

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a p = some (head,first,edges)) (bs : List Bool)
    (seen : Trace (first ++ trace p edges bs) ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = head.frame.env ∧ project k = head.frame.table) :=
  StackRounds.sound wf entry bound (unroll ok bs) seen

-- 出口只检查一次后续代码。即使在分支内部暂停，仍有合法的前缀执行。
theorem then_sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a p = some (head,first,edges))
    (after : StackRounds.check base x head tail = some (out,rest)) (bs : List Bool)
    (seen : Trace (first ++ trace p edges bs ++ rest) ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = out.frame.env ∧ project k = out.frame.table) := by
  have combined : StackRounds.check base x a (p.test ++ trace p (edge p) bs ++ tail) =
      some (out,first ++ trace p edges bs ++ rest) := by
    rw [StackRounds.check_append,unroll ok bs]
    simp [after]
  exact StackRounds.sound wf entry bound combined seen

end SHITalgebra.Owner.StackJump
