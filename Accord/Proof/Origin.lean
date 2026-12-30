import Accord.Proof.FrameState
import Accord.Proof.Handoff

/-! 解释器能保存函数值的四处位置。闭包名字必须来自程序里构造函数值的指令。
    捕获的参数、记录字段和堆内树都要递归满足这一条件。 -/
namespace Accord.Run.Origin
open Physical

variable {ps : Array Procedure} {f g : Frame} {x : Value} {n : Nat}

def avoids (name : String) : Op → Bool
  | .function k _ | .worker _ k => k != name
  | _ => true

def Source (ps : Array Procedure) (name : String) :=
  ∃ p ∈ ps, p.code.allOps (avoids name) = false

def Listed (ps : Array Procedure) (op : Op) :=
  ∀ name, avoids name op = false → Source ps name

theorem listed {p xs} (mem : p ∈ ps) (pre : ExecutionPrefix p.code xs) :
    ∀ op ∈ xs, Listed ps op := by
  intro op atOp name target
  refine ⟨p,mem,?_⟩
  cases all : p.code.allOps (avoids name) with
  | false => rfl
  | true => rw [pre.allOps all op atOp] at target; contradiction

theorem Source.checked {name} (h : Source ps name) : PortScan.usesEmpty ps name := by
  obtain ⟨p,mem,found⟩ := h
  obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp mem
  unfold PortScan.usesEmpty
  rw [Bool.or_eq_true]
  exact .inr (Array.any_eq_true.mpr ⟨i,bound,show (!ps[i].code.allOps (avoids name)) by simp [found]⟩)

/-- 函数来源由程序决定。调用点复核还可选择要求某些字段始终为标量。
    仅有程序时不施加额外字段约束，旧来源证明无需载荷假设。 -/
structure Policy where
  program : Array Procedure
  fields : Nat → Prop

instance : Coe (Array Procedure) Policy := ⟨fun ps => ⟨ps,fun _ => False⟩⟩

def Policy.scalars (rule : Policy) (xs : Array Value) :=
  ∀ ⦃i : Nat⦄ ⦃v⦄, rule.fields i → xs[i]? = some v → ∃ k, v = .scalar k

theorem Policy.numbers {rule : Policy} {xs : Array Value}
    (all : ∀ v ∈ xs, ∃ k, v = Value.scalar k) : rule.scalars xs :=
  fun _ v _ hit => all v (Array.mem_of_getElem? hit)

inductive Known (ps : Policy) : Value → Prop
  | scalar : Known ps (.scalar k)
  | bytes : Known ps (.bytes data)
  | fixed : Known ps (.fixedArray l k edits)
  | closure : Source ps.program name → (∀ x ∈ xs, Known ps x) → Known ps (.closure name xs)
  | record : (∀ x ∈ xs, Known ps x) → ps.scalars xs → Known ps (.record xs)

inductive Safe (ps : Policy) : Stored → Prop
  | vacant : Safe ps .vacant
  | value : Known ps v → Safe ps (.value v)
  | owned : (∀ x ∈ xs, Safe ps x) → Safe ps (.owned k xs)

def Parts (ps : Policy) (xs : Array Stored) := ∀ v ∈ xs, Safe ps v
def Trees (ps : Policy) (ts : Std.HashMap Nat (Array Stored)) :=
  ∀ ⦃i : Nat⦄ ⦃xs⦄, ts[i]? = some xs → Parts ps xs
def Vars (ps : Policy) (m : Std.HashMap Nat Value) :=
  ∀ ⦃i : Nat⦄ ⦃v⦄, m[i]? = some v → Known ps v
def Values (ps : Policy) (vs : List Value) := ∀ v ∈ vs, Known ps v

structure Sourced (ps : Policy) (f : Frame) : Prop where
  stack : Values ps f.stack
  vars : Vars ps f.vars
  result : ∀ ⦃v⦄, f.result = some v → Known ps v
  trees : Trees ps f.trees

variable {ps : Policy}

theorem Values.cons {xs} (h : Values ps xs) (v : Known ps x) : Values ps (x :: xs) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact v
  · exact h _ m

theorem Vars.insert {m i} (h : Vars ps m) (v : Known ps x) : Vars ps (m.insert i x) := by
  intro j u atJ
  simp only [Std.HashMap.getElem?_insert] at atJ
  split at atJ
  · cases atJ; exact v
  · exact h atJ

theorem Trees.erase {ts} (h : Trees ps ts) (i : Nat) : Trees ps (ts.erase i) := by
  intro j xs atJ
  simp only [Std.HashMap.getElem?_erase] at atJ
  split at atJ
  · contradiction
  · exact h atJ

theorem Trees.insert {ts xs} (h : Trees ps ts) (i : Nat) (vs : Parts ps xs) :
    Trees ps (ts.insert i xs) := by
  intro j ys atJ
  simp only [Std.HashMap.getElem?_insert] at atJ
  split at atJ
  · cases atJ; exact vs
  · exact h atJ

theorem Trees.fetch {ts} (h : Trees ps ts) (i : Nat) : Parts ps (ts[i]?.getD #[]) := by
  cases atI : ts[i]? with
  | some xs => exact h atI
  | none => intro _ mem; simp at mem

theorem Parts.push {xs v} (h : Parts ps xs) (one : Safe ps v) : Parts ps (xs.push v) := by
  intro x mem
  rcases Array.mem_push.mp mem with m | rfl
  · exact h x m
  · exact one

namespace Sourced

theorem same (h : Sourced ps f) (s : g.stack = f.stack) (v : g.vars = f.vars)
    (r : g.result = f.result) (t : g.trees = f.trees) : Sourced ps g :=
  ⟨s ▸ h.stack,v ▸ h.vars,fun _ hit => h.result (r.symm.trans hit),t ▸ h.trees⟩

theorem pushed (h : Sourced ps f) (v : Known ps x) : Sourced ps {f with stack := x :: f.stack} :=
  ⟨h.stack.cons v,h.vars,h.result,h.trees⟩

theorem popped (h : Sourced ps f) (pop : pop f = .ok (x,g)) :
    Known ps x ∧ Sourced ps g := by
  unfold Run.pop at pop
  split at pop
  · rename_i a tail eq
    cases pop
    have vs := h.stack
    rw [eq] at vs
    exact ⟨vs _ (by simp),⟨fun _ mem => vs _ (List.mem_cons_of_mem _ mem),h.vars,h.result,h.trees⟩⟩
  · contradiction

theorem integer {i} (h : Sourced ps f) (pop : popInt f = .ok (i,g)) : Sourced ps g := by
  unfold popInt at pop
  obtain ⟨⟨v,u⟩,one,eq⟩ := bind_ok pop
  cases v <;> first | contradiction | cases eq; exact (h.popped one).2

theorem args {vs} (h : Sourced ps f) (ok : popArgs f n = .ok (vs,g)) :
    Values ps vs ∧ Sourced ps g := by
  simp only [popArgs,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨⟨u,ys⟩,fold,rest⟩ := bind_ok ok
  cases rest
  refine fold_ok (fun z : Frame × List Value => Values ps z.2 ∧ Sourced ps z.1)
    ⟨by intro _ mem; simp at mem,h⟩ fold ?_
  intro _ _ p hp t hit
  obtain ⟨⟨v,q⟩,pop,eq⟩ := bind_ok hit
  cases eq
  obtain ⟨one,tail⟩ := hp.2.popped pop
  exact ⟨hp.1.cons one,tail⟩

end Sourced
end Accord.Run.Origin
