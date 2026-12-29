import SHITalgebra.Core.Call.StackBackedge

/-! 混合借用的 while。第一次条件求值确定判断点。随后每次真分支执行
循环体和下一次条件求值，假分支直接交接判断点。布尔结果由执行路径给出。 -/
namespace SHITalgebra.Owner.StackWhile
open Borrow (Loans)
open StackSeries (State Trace)
open StackRounds (Round)
open Structured (Code)

-- 分开保存首次条件和回边代码。两次条件求值的入口绑定可以不同。
def check (base : Loans) (x : Name) (a : State) (test body : List Round) :
    Option (State × List Code × List Code) := do
  let (head,first) ← StackRounds.check base x a test
  let back ← StackBackedge.loop? base x head (body ++ test)
  return (head,first,back)

-- n 是条件为真的次数。n = 0 仍然执行一次条件。展开仅用于描述执行。
def expand {α : Type} (first back : List α) (n : Nat) : List α :=
  first ++ (List.replicate n back).flatten

variable {base : Loans} {x : Name} {a head out : State} {test body tail : List Round}
  {first back rest : List Code} {ops : List Instr} {full : Bool} {h : Heap} {s : Slot}

theorem check_iff : check base x a test body = some (head,first,back) ↔
    StackRounds.check base x a test = some (head,first) ∧
    StackRounds.check base x head (body ++ test) = some (head,back) := by
  constructor
  · intro ok
    obtain ⟨⟨b,cs⟩,start,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ds,loop,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨start,StackBackedge.loop_iff.mp loop⟩
  · rintro ⟨start,loop⟩
    simp [check,start,StackBackedge.loop_iff.mpr loop]

theorem unroll (ok : check base x a test body = some (head,first,back)) (n : Nat) :
    StackRounds.check base x a (expand test (body ++ test) n) =
      some (head,expand first back n) := by
  obtain ⟨start,loop⟩ := check_iff.mp ok
  rw [expand,StackRounds.check_append,start]
  simp [StackRounds.repeatable loop n,expand]

-- 反方向只需观察零次和一次真分支。两次到达同一判断点才允许复用回边。
theorem zero_one_iff : (∃ cs ds, check base x a test body = some (head,cs,ds)) ↔
    (∃ cs, StackRounds.check base x a test = some (head,cs)) ∧
    (∃ ds, StackRounds.check base x a (test ++ (body ++ test)) = some (head,ds)) := by
  constructor
  · rintro ⟨cs,ds,ok⟩
    obtain ⟨start,loop⟩ := check_iff.mp ok
    exact ⟨⟨cs,start⟩,⟨cs ++ ds,by rw [StackRounds.check_append,start]; simp [loop]⟩⟩
  · rintro ⟨⟨cs,start⟩,⟨ds,one⟩⟩
    rw [StackRounds.check_append,start] at one
    cases loop : StackRounds.check base x head (body ++ test) with
    | none => simp [loop] at one
    | some pair =>
      obtain ⟨b,code⟩ := pair
      simp [loop] at one
      obtain ⟨rfl,_⟩ := one
      exact ⟨cs,code,check_iff.mpr ⟨start,loop⟩⟩

theorem unroll_iff : (∃ cs ds, check base x a test body = some (head,cs,ds)) ↔
    ∀ n, ∃ code, StackRounds.check base x a (expand test (body ++ test) n) =
      some (head,code) := by
  constructor
  · rintro ⟨cs,ds,ok⟩ n
    exact ⟨_,unroll ok n⟩
  · intro all
    apply zero_one_iff.mpr
    exact ⟨by simpa [expand] using all 0,by simpa [expand] using all 1⟩

theorem exit_ready (start : StackRounds.Ready base x a)
    (ok : check base x a test body = some (head,first,back)) :
    StackRounds.Ready base x head :=
  StackRounds.exit_ready start (check_iff.mp ok).1

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a test body = some (head,first,back)) (n : Nat)
    (seen : Trace (expand first back n) ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = head.frame.env ∧ project k = head.frame.table) :=
  StackRounds.sound wf entry bound (unroll ok n) seen

-- 循环后的代码只在判断点检查一次。Trace 也允许在首次条件、回边或后段内部截断。
theorem then_sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a test body = some (head,first,back))
    (after : StackRounds.check base x head tail = some (out,rest)) (n : Nat)
    (seen : Trace (expand first back n ++ rest) ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = out.frame.env ∧ project k = out.frame.table) := by
  have combined : StackRounds.check base x a (expand test (body ++ test) n ++ tail) =
      some (out,expand first back n ++ rest) := by
    rw [StackRounds.check_append,unroll ok n]
    simp [after]
  exact StackRounds.sound wf entry bound combined seen

end SHITalgebra.Owner.StackWhile
