import SHITalgebra.Core.Call.StackMixed

/-! 同根独占链上任意有限轮共享和恢复。轮次之间传递当前帧和剩余独占链。
共享借用只在本轮有效。执行沿用上一轮的实际堆。 -/
namespace SHITalgebra.Owner.StackRounds
open Borrow (Loans)
open StackSeries (State Site Trace)
open Structured (Code)

structure Round where
  readers : List Name
  shared : List Site
  exclusive : List Site

def step (base : Loans) (x : Name) (a : State) (r : Round) :=
  StackMixed.link base x a.names ⟨a.frame,r.readers⟩ r.shared r.exclusive

def check (base : Loans) (x : Name) (a : State) : List Round → Option (State × List Code)
  | [] => some (a,[])
  | r :: rs => do
    let (b,cs) ← step base x a r
    let (out,ds) ← check base x b rs
    return (out,cs ++ ds)

variable {base : Loans} {x : Name} {a b out : State} {r : Round} {rs : List Round}
  {cs ds : List Code} {ops : List Instr} {full : Bool} {h : Heap} {s : Slot}

-- 合法的独占栈顶能继续借出。零轮时检查器原样传递调用者的状态。
def Ready (base : Loans) (x : Name) (a : State) : Prop :=
  (base.gate (base.root x)).allows (base.root x) x .excl = true ∧
  ∃ l, StackExclusive.descend base a.frame.env x a.names = some l

theorem handoff (ok : step base x a r = some (b,cs)) : Ready base x b := by
  obtain ⟨writer,mid,inner,last,us,vs,pre,post,first,_,second,_⟩ := StackMixed.linked ok
  have again := (StackMixed.rejoin writer pre post first).1
  exact ⟨writer,StackExclusive.exit_ready (a := ⟨last.frame,a.names⟩) again second⟩

theorem exit_ready (start : Ready base x a) (ok : check base x a rs = some (out,cs)) :
    Ready base x out := by
  induction rs generalizing a cs with
  | nil => cases ok; exact start
  | cons r rs ih =>
    obtain ⟨⟨b,us⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨last,vs⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ih (handoff pass) suffix

theorem check_append (base : Loans) (x : Name) (a : State) (rs ts : List Round) :
    check base x a (rs ++ ts) = (check base x a rs).bind fun mid =>
      (check base x mid.1 ts).map fun rest => (rest.1,mid.2 ++ rest.2) := by
  induction rs generalizing a with
  | nil => simp [check]
  | cons r rs ih =>
    simp only [List.cons_append,check]
    cases step base x a r with
    | none => rfl
    | some pair =>
      obtain ⟨b,us⟩ := pair
      simp [ih]
      cases check base x b rs with
      | none => rfl
      | some pair =>
        obtain ⟨last,vs⟩ := pair
        simp
        cases check base x last ts <;> simp

-- 执行可停在任意一轮内部。只有本轮确实返回，才把实际出口堆交给下一轮。
theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a rs = some (out,cs)) (seen : Trace cs ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = out.frame.env ∧ project k = out.frame.table) := by
  induction rs generalizing a h cs ops full with
  | nil =>
    cases ok
    cases seen
    exact ⟨_,h,rfl,entry.symm ▸ out.frame.owns,wf,bound,rfl,fun _ => ⟨rfl,entry⟩⟩
  | cons r rs ih =>
    obtain ⟨⟨b,us⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨last,vs⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases seen.split with ⟨cut,rfl⟩ | ⟨head,tail,rfl,complete,more⟩
    · obtain ⟨e,k,run,owns,safe,held,age,_⟩ :=
        StackMixed.sound (a := ⟨a.frame,r.readers⟩) wf entry bound pass cut
      exact ⟨e,k,run,owns,safe,held,age,by simp⟩
    · obtain ⟨e,k,run,_,safe,held,age,exit⟩ :=
        StackMixed.sound (a := ⟨a.frame,r.readers⟩) wf entry bound pass complete
      obtain ⟨rfl,proj⟩ := exit rfl
      obtain ⟨env,final,ran,owns,valid,pinned,age₂,finish⟩ := ih safe proj held suffix more
      refine ⟨env,final,?_,owns,valid,pinned,age₂.trans age,finish⟩
      rw [eval_append,run]
      exact ran

-- 在任意轮次边界，从实际出口堆读原槽。下一轮所有入口读者看到同一个值。
theorem read_next (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a rs = some (b,cs)) (seen : Trace cs ops true)
    (next : step base x b r = some (out,ds)) :
    ∃ l k n, StackMixed.walk base b.frame.env x
        (StackMixed.tags .excl b.names ++ StackMixed.tags .shared r.readers) = some l ∧
      evalWith Heap.step a.frame.env h ops = some (b.frame.env,k) ∧
      k.data s = some n ∧ k.epoch s = h.epoch s ∧
      (∀ z ∈ r.readers, Borrow.compile l b.frame.env (.atom (.read z)) =
        some (b.frame.env,[.read (base.root x)])) ∧
      evalWith Heap.step a.frame.env h (ops ++ [.read (base.root x)]) =
        some (b.frame.env,{k with acc := n}) := by
  obtain ⟨e,k,run,owns,_,held,age,exit⟩ := sound wf entry bound ok seen
  obtain ⟨rfl,_⟩ := exit rfl
  have live : (k.data s).isSome = true := (owns.cover s).mpr ⟨_,held⟩
  obtain ⟨n,hv⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨writer,mid,l,_,_,_,pre,post,_⟩ := StackMixed.linked next
  have root := (StackMixed.lender writer pre).1
  refine ⟨l,k,n,StackMixed.normal_form.mpr ⟨_,_,mid,rfl,pre,post⟩,run,hv,age,?_,?_⟩
  · intro z mem
    have alias := (StackChain.readers post z).1
    rw [ite_eq_left mem,root] at alias
    have same : l.root z = base.root x := by simp [Loans.root,alias]
    have grant := (StackMixed.authority writer pre post z).1.mpr (.inr mem)
    simp [Borrow.compile,Borrow.authorize,same,grant,resolve,held]
  · rw [eval_append,run]
    simp [evalWith,Owner.lower,resolve,held,execute,Heap.step,Heap.lookup,hv,Heap.applyAt]

-- 未重新绑定的旧读者不能靠相同槽号重新获得访问权。
theorem unbound {z : Name} (next : step base x b r = some (out,ds))
    (free : b.frame.env z = none) (fresh : base.alias z = none)
    (inactive : z ∉ b.names) (unused : z ∉ r.readers) :
    ∃ l, StackMixed.walk base b.frame.env x
        (StackMixed.tags .excl b.names ++ StackMixed.tags .shared r.readers) = some l ∧
      Borrow.compile l b.frame.env (.atom (.read z)) = none ∧
      ∀ n, Borrow.compile l b.frame.env (.atom (.write z n)) = none := by
  obtain ⟨_,mid,l,_,_,_,pre,post,_⟩ := StackMixed.linked next
  have gone : l.alias z = none := by
    rw [(StackChain.readers post z).1,ite_eq_right unused,(StackExclusive.aliases pre z).1,
      ite_eq_right inactive,fresh]
  have same : l.root z = z := by simp [Loans.root,gone]
  refine ⟨l,StackMixed.normal_form.mpr ⟨_,_,mid,rfl,pre,post⟩,?_,?_⟩
  · cases g : (l.gate z).allows z z .shared <;>
      simp [Borrow.compile,Borrow.authorize,same,g,resolve,free]
  · intro n
    cases g : (l.gate z).allows z z .excl <;>
      simp [Borrow.compile,Borrow.authorize,same,g,resolve,free]

-- 若一段轮次还原入口帧与独占链，一次检查足以覆盖任意有限次展开。
-- 这里的相等不涉及堆数据，也不约束各次执行的分支选择。
theorem repeatable (closed : check base x a rs = some (a,cs)) (n : Nat) :
    check base x a (List.replicate n rs).flatten =
      some (a,(List.replicate n cs).flatten) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,check_append,closed]
    simp [ih,List.replicate_succ]

theorem repeat_sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (closed : check base x a rs = some (a,cs)) (n : Nat)
    (seen : Trace (List.replicate n cs).flatten ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = a.frame.env ∧ project k = a.frame.table) :=
  sound wf entry bound (repeatable closed n) seen

end SHITalgebra.Owner.StackRounds
