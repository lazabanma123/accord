import Accord.IR.OperandSafetyCalls
import Accord.Proof.OperandSafetySteps
import Accord.Proof.OperandSafetyEntry
import Accord.Proof.OperandSafetyReturn
import Accord.Proof.OperandSafetyResult
import Accord.Proof.ActiveStack

/-! 过程摘要描述进入和返回的实值，不读取 C 代码生成器的数值提示。 -/
namespace Accord.Run.Entry.Operand
open Physical Acceptance

variable {f : Frame}

-- 入口证据来自解释器的三种建帧操作，不让调用方假设目标槽是空的。
inductive Start : Frame → Prop where
  | main : Start (Acceptance.initial trace fuel limit grants)
  | direct (entered : enter source args cross = .ok (caller,child)) (label : String) :
      Start (stamp child label)
  | closure (entered : Route.spread source args n = .ok (child,ix)) : Start child

theorem Start.heap (start : Start f) : InitialHeap f := by
  cases start with
  | main => exact .inr (fun _ => rfl)
  | closure fill =>
    rw [Route.spread_shape fill]
    exact .inr (fun _ => rfl)
  | @direct _ _ cross _ child ok _ =>
    have h := (enter_mixed ok).2
    change child.env 0 = some 0 ∨ ∀ slot, child.heap.data slot = none
    rw [h.root,h.heap]
    cases cross
    · exact .inr (fun _ => rfl)
    exact .inl rfl


end Accord.Run.Entry.Operand

namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

def CapturedValue (ps : Array Procedure) (t : Table) : CaptureMark → Value → Prop
  | .opaque, _ => True
  | .scalar, v => ∃ k, v = .scalar k
  | .worker, v => ∃ name, v = .closure name [] ∧ callback t ps name
  | .named name, v => v = .closure name []

structure Captured (ps : Array Procedure) (t : Table) (ms : List CaptureMark) (vs : List Value) : Prop where
  size : ms.length = vs.length
  entry : ∀ ⦃i : Nat⦄ ⦃m v⦄, ms[i]? = some m → vs[i]? = some v → CapturedValue ps t m v

def Holds (ps : Array Procedure) (t : Table) : Mark → Value → Prop
  | .opaque, _ => True
  | .scalar, v => ∃ k, v = .scalar k
  | .worker, v => ∃ name, v = .closure name [] ∧ callback t ps name
  | .closure name ms, v => ∃ vs : List Value, v = .closure name vs ∧ Captured ps t ms vs

def Locals (ps : Array Procedure) (t : Table) (xs : Names) (f : Frame) :=
  ∀ ⦃i m⦄, (i,m) ∈ xs → ∀ ⦃v⦄, f.vars[i]? = some v → Holds ps t m v

def Stack (ps : Array Procedure) (t : Table) (ms : List Mark) (vs : List Value) :=
  ∀ ⦃i : Nat⦄ ⦃m⦄, ms[i]? = some m → m ≠ .opaque → ∃ v, vs[i]? = some v ∧ Holds ps t m v

def Protected (tag : Int) (x y : Nat) (f : Frame) :=
  f.vars[x]? = some (.scalar tag) → ∀ ⦃v⦄, f.vars[y]? = some v → ∃ k, v = .scalar k

def Pair (tag : Int) (f : Frame) :=
  ∀ ⦃x a y b tail⦄, f.bundle = some ((x,a)::(y,b)::tail) → Protected tag x y f

def Raw (ps : Array Procedure) (t : Table) (f : Frame) :=
  Origin.Sourced ⟨ps,fun i => i ∈ t.fields⟩ f

structure Info (t : Table) (s : Row) (f : Frame) : Prop where
  test : Active.OnStack f s.test
  facts : Active.Knows f s.facts
  guarded : ∀ ⦃x y⦄, s.guarded = some (x,y) → Protected t.tag x y f
  fresh : s.fresh → f.bundle = none

structure Matches (ps : Array Procedure) (t : Table) (s : Row) (f : Frame) : Prop where
  stack : Stack ps t s.stack f.stack
  vars : Locals ps t s.vars f
  entry : s.entry → InitialHeap f
  info : Info t s f

def Incoming (ps : Array Procedure) (t : Table) (p : Procedure) (f : Frame) :=
  Locals ps t (claim t p.name).params f

def ValidSite (ps : Array Procedure) (t : Table) (s : Row) (op : Op) :=
  ∀ ⦃p⦄, p ∈ ps → ∀ ⦃i m⦄, (i,m) ∈ (claim t p.name).params →
    m ≠ .opaque ∧ supports ps p (i,m) (s,op)

structure Delivered (ps : Array Procedure) (t : Table) (p : Procedure) (f : Frame) : Prop where
  raw : Raw ps t f
  result : ∃ v, f.result = some v ∧ Holds ps t (claim t p.name).result v
  branch : (claim t p.name).branch → Pair t.tag f

def Offers (ps : Array Procedure) (t : Table) (d : Nat) (sub : ChildProof) :=
  ∀ ⦃p start done⦄, sub p start → Incoming ps t p start → Start start → Raw ps t start →
    executeCode ps (d+1) p.code start = .ok done → Delivered ps t p done

variable {ps : Array Procedure} {t : Table} {s : Row} {f : Frame}

theorem Raw.direct {args cross caller child} (h : Raw ps t f)
    (entered : enter f args cross = .ok (caller,child)) (label : String) :
    Raw ps t (stamp child label) :=
  (Origin.Sourced.entered h entered).2.same rfl rfl rfl rfl

theorem Raw.closure {caller child n name args size ix} (h : Raw ps t f)
    (loaded : Route.Loaded f caller n name args)
    (fill : Route.spread caller args size = .ok (child,ix)) : Raw ps t child :=
  Origin.Sourced.spread (Origin.Sourced.loaded h loaded).2.1 fill

theorem Stack.top (h : Stack ps t s.stack f.stack) {m : Mark} (eq : s.top = m)
    (ne : m ≠ .opaque) : ∃ v vs, f.stack = v::vs ∧ Holds ps t m v := by
  obtain ⟨v,hit,good⟩ := h (i := 0) (m := m)
    (by unfold Row.top at eq; cases hit : s.stack <;> simp_all [List.headD]) ne
  cases val : f.stack with
  | nil => simp [val] at hit
  | cons x xs => simp [val] at hit; subst x; exact ⟨_,_,rfl,good⟩

theorem Matches.scalar (h : Matches ps t s f) (eq : s.top = .scalar) : Memory.Scalar f := by
  obtain ⟨v,vs,hit,j,rfl⟩ := h.stack.top (s := s) (f := f) eq (by decide)
  exact ⟨j,vs,hit⟩

theorem nil : Stack ps t [] f.stack := by simp [Stack]

theorem singleton {m : Mark} (h : m ≠ .opaque → ∃ v vs, f.stack = v::vs ∧ Holds ps t m v) :
    Stack ps t [m] f.stack := by
  intro i a hit ne
  cases i with
  | succ => simp at hit
  | zero =>
    simp at hit
    subst a
    obtain ⟨v,vs,eq,good⟩ := h ne
    exact ⟨v,by simp [eq],good⟩

theorem one (h : Memory.Scalar f) : Stack ps t [.scalar] f.stack := by
  obtain ⟨k,vs,eq⟩ := h
  exact singleton (f := f) fun _ => ⟨_,_,eq,k,rfl⟩

end Accord.Run.Entry.Operand.Call
