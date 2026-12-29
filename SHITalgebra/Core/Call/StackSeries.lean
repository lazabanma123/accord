import SHITalgebra.Core.Call.StackChain

/-! 同根借用期间的有限调用序列。base 和 x 在整个序列中固定。
每次返回先退出零到多层，再从保留的最内层继续借出。退出全部层后交回外层。 -/
namespace SHITalgebra.Owner.StackSeries
open Storage.LoanJoin (descend)
open Structured (Code Observe)
open Borrow (Loans)

structure State where
  frame : Frame []
  names : List Name

structure Site where
  arg : Aggregate.Value
  ret : Name
  path : ScopeStack.Path
  shared : List Name := []
  excl : List Name := []
  pop : Nat := 0
  push : List Name := []

def Site.kept (p : Site) (a : State) := a.names.take (a.names.length - p.pop)
def Site.dropped (p : Site) (a : State) := a.names.drop (a.names.length - p.pop)

abbrev Chain := Loans → Env → Name → List Name → Option Loans

def stepWith (chain : Chain) (base : Loans) (x : Name) (a : State) (p : Site) : Option (State × Code) := do
  if a.names ≠ [] ∧ p.pop ≤ a.names.length then
    let loans ← chain base a.frame.env x a.names
    let (out,c) ← StackLoan.link loans a.frame p.arg p.ret p.path p.shared p.excl
    let names := p.kept a ++ p.push
    -- 新的借用名必须避开本次调用的返回名。即使没有下一次调用也在这里检查。
    if p.push = [] ∨ (p.kept a ≠ [] ∧ (chain base out.env x names).isSome = true) then
      some (⟨out,names⟩,c)
    else none
  else none

def checkWith (chain : Chain) (base : Loans) (x : Name) (a : State) : List Site → Option (State × List Code)
  | [] => some (a,[])
  | p :: ps => do
    let (b,c) ← stepWith chain base x a p
    let (last,cs) ← checkWith chain base x b ps
    return (last,c :: cs)

abbrev step := stepWith descend
abbrev check := checkWith descend

-- 只在一次真实返回后进入后段。false 表示在某次调用内部截断。
inductive Trace : List Code → List Instr → Bool → Prop where
  | done : Trace [] [] true
  | pause {c cs ops} : Observe c ops none → Trace (c :: cs) ops false
  | next {c cs ops rest full} : Observe c ops (some .caller) → Trace cs rest full →
      Trace (c :: cs) (ops ++ rest) full

variable {base : Loans} {x : Name} {a b last : State} {p : Site} {ps : List Site}
  {c : Code} {cs : List Code} {ops : List Instr} {full : Bool} {h : Heap} {s : Slot}

-- 截断可能发生在前段。只有前段确实返回，后段才有执行轨迹。
theorem Trace.split {ds : List Code} (seen : Trace (cs ++ ds) ops full) :
    (Trace cs ops false ∧ full = false) ∨
    ∃ head tail, ops = head ++ tail ∧ Trace cs head true ∧ Trace ds tail full := by
  induction cs generalizing ops full with
  | nil => exact .inr ⟨[],ops,rfl,.done,seen⟩
  | cons c cs ih =>
    rw [List.cons_append] at seen
    cases seen with
    | pause cut => exact .inl ⟨.pause cut,rfl⟩
    | next first rest =>
      rcases ih rest with ⟨cut,rfl⟩ | ⟨head,tail,rfl,complete,more⟩
      · exact .inl ⟨.next first cut,rfl⟩
      · exact .inr ⟨_,tail,(List.append_assoc _ _ _).symm,.next first complete,more⟩

theorem checkedWith {chain : Chain} (ok : stepWith chain base x a p = some (b,c)) :
    a.names ≠ [] ∧ p.pop ≤ a.names.length ∧
    b.names = p.kept a ++ p.push ∧
    (p.push = [] ∨ (p.kept a ≠ [] ∧ (chain base b.frame.env x b.names).isSome = true)) ∧
    ∃ loans, chain base a.frame.env x a.names = some loans ∧
      StackLoan.link loans a.frame p.arg p.ret p.path p.shared p.excl = some (b.frame,c) := by
  unfold stepWith at ok
  split at ok
  case isFalse => contradiction
  rename_i valid
  obtain ⟨l,chain,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨out,k⟩,linked,eq⟩ := Option.bind_eq_some_iff.mp tail
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i extend
  cases eq
  exact ⟨valid.1,valid.2,rfl,extend,l,chain,linked⟩

theorem checked (ok : step base x a p = some (b,c)) :
    a.names ≠ [] ∧ p.pop ≤ a.names.length ∧
    b.names = p.kept a ++ p.push ∧
    (p.push = [] ∨ (p.kept a ≠ [] ∧ (descend base b.frame.env x b.names).isSome = true)) ∧
    ∃ loans, descend base a.frame.env x a.names = some loans ∧
      StackLoan.link loans a.frame p.arg p.ret p.path p.shared p.excl = some (b.frame,c) :=
  checkedWith ok

-- 先退出指定后缀，直接复用单次调用的交接证明。
theorem handoff (ok : step base x a p = some (b,c)) :
    ∃ mid, descend base a.frame.env x (p.kept a) = some mid ∧
      descend base b.frame.env x (p.kept a) = some mid ∧
      ∀ z ∈ p.dropped a, b.frame.env z = none ∧ mid.alias z = none := by
  obtain ⟨_,_,_,_,_,chain,linked⟩ := checked ok
  have split : p.kept a ++ p.dropped a = a.names := List.take_append_drop _ _
  rw [← split] at chain
  obtain ⟨mid,_,cut,_⟩ := StackChain.split_chain chain
  exact ⟨mid,cut,StackChain.handoff chain cut linked⟩

-- 从根重建整个栈与从当前栈顶只借出新后缀等价。
theorem descend_append {env : Env} {mid : Loans} {keep : List Name}
    (cut : descend base env x keep = some mid) (extra : List Name) :
    descend base env x (keep ++ extra) = descend mid env (keep.getLastD x) extra := by
  induction keep generalizing base x with
  | nil => cases cut; rfl
  | cons y ys ih =>
    obtain ⟨child,entered,rest⟩ := Option.bind_eq_some_iff.mp cut
    rw [List.cons_append,descend,entered,List.getLastD_cons]
    exact ih rest

theorem extend (ok : step base x a p = some (b,c)) :
    ∃ mid final, descend base b.frame.env x (p.kept a) = some mid ∧
      descend mid b.frame.env ((p.kept a).getLastD x) p.push = some final ∧
      descend base b.frame.env x b.names = some final := by
  obtain ⟨_,_,readers,valid,_⟩ := checked ok
  obtain ⟨mid,_,cut,_⟩ := handoff ok
  rcases valid with nil | ⟨_,someChain⟩
  · rw [readers,nil,List.append_nil]
    exact ⟨mid,mid,cut,rfl,cut⟩
  · obtain ⟨final,done⟩ := Option.isSome_iff_exists.mp someChain
    refine ⟨mid,final,cut,?_,done⟩
    rwa [readers,descend_append cut] at done

-- 退出且没有重新借出的名字不再指向任何槽。
theorem expired {z : Name} {final : Loans} (ok : step base x a p = some (b,c))
    (ready : descend base b.frame.env x b.names = some final)
    (removed : z ∈ p.dropped a) (unused : z ∉ p.push) :
    b.frame.env z = none ∧ final.alias z = none ∧
    Borrow.compile final b.frame.env (.atom (.read z)) = none ∧
    ∀ n, Borrow.compile final b.frame.env (.atom (.write z n)) = none := by
  obtain ⟨mid,_,cut,old⟩ := handoff ok
  obtain ⟨vacant,free⟩ := old z removed
  rw [(checked ok).2.2.1,descend_append cut] at ready
  have gone : final.alias z = none := by
    rw [(StackChain.readers ready z).1,ite_eq_right unused,free]
  have root : final.root z = z := by simp [Loans.root,gone]
  refine ⟨vacant,gone,?_,?_⟩
  · cases g : (final.gate z).allows z z .shared <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,vacant]
  · intro n
    cases g : (final.gate z).allows z z .excl <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,vacant]

-- 从头检查与在任何调用边界分开检查的结果相同，包括拒绝。
theorem check_append_with (chain : Chain) (base : Loans) (x : Name) (a : State) (ps qs : List Site) :
    checkWith chain base x a (ps ++ qs) =
      (checkWith chain base x a ps).bind fun mid =>
        (checkWith chain base x mid.1 qs).map fun tail => (tail.1,mid.2 ++ tail.2) := by
  induction ps generalizing a with
  | nil => simp [checkWith]
  | cons p ps ih =>
    simp only [List.cons_append,checkWith]
    cases stepWith chain base x a p with
    | none => rfl
    | some pair =>
      obtain ⟨b,c⟩ := pair
      simp [ih]
      cases checkWith chain base x b ps with
      | none => rfl
      | some pair =>
        obtain ⟨last,cs⟩ := pair
        simp
        cases checkWith chain base x last qs <;> rfl

theorem check_append (base : Loans) (x : Name) (a : State) (ps qs : List Site) :
    check base x a (ps ++ qs) =
      (check base x a ps).bind fun mid =>
        (check base x mid.1 qs).map fun tail => (tail.1,mid.2 ++ tail.2) := by
  exact check_append_with descend base x a ps qs

private theorem one {d : Option Structured.Port}
    (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : step base x a p = some (b,c)) (seen : Observe c ops d) :
    (∀ n, Instr.write (base.root x) n ∉ ops) ∧
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧ k.data s = h.data s ∧
      (d = some .caller → e = b.frame.env ∧ project k = b.frame.table) := by
  obtain ⟨ne,_,_,_,_,chain,linked⟩ := checked ok
  obtain ⟨stop,e,k,t,ran,here,held,age,data⟩ :=
    StackChain.prefix_sound wf entry ne chain linked seen
  rw [bound] at here
  cases here
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved linked
  obtain ⟨_,_,run,owns,safe,_,exit⟩ := StackCall.prefix_sound wf entry pass seen
  rw [ran] at run
  cases run
  exact ⟨stop,e,k,ran,owns,safe,held,age,data,exit⟩

-- 归纳只需单次调用保持原槽。共享时还要求全程无写且内容相等。
theorem soundWith (chain : Chain) (freeze : Prop)
    (single : ∀ {a b : State} {p : Site} {c : Code} {h : Heap} {ops : List Instr}
      {d : Option Structured.Port}, NoFuture h → project h = a.frame.table →
      a.frame.env (base.root x) = some s →
      stepWith chain base x a p = some (b,c) → Observe c ops d →
      (freeze → ∀ n, Instr.write (base.root x) n ∉ ops) ∧
      ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
        OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
        k.epoch s = h.epoch s ∧ (freeze → k.data s = h.data s) ∧
        (d = some .caller → e = b.frame.env ∧ project k = b.frame.table))
    (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : checkWith chain base x a ps = some (last,cs)) (seen : Trace cs ops full) :
    (freeze → ∀ n, Instr.write (base.root x) n ∉ ops) ∧
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧ (freeze → k.data s = h.data s) ∧
      (full = true → e = last.frame.env ∧ project k = last.frame.table) := by
  induction ps generalizing a h cs ops full with
  | nil =>
    cases ok
    cases seen
    exact ⟨by simp,_,h,rfl,entry.symm ▸ last.frame.owns,wf,bound,rfl,fun _ => rfl,fun _ => ⟨rfl,entry⟩⟩
  | cons p ps ih =>
    obtain ⟨⟨b,c⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨out,tail⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases seen with
    | pause cut =>
      obtain ⟨stop,e,k,ran,owns,safe,held,age,data,_⟩ := single wf entry bound pass cut
      exact ⟨stop,e,k,ran,owns,safe,held,age,data,by simp⟩
    | next first more =>
      obtain ⟨stop,e,k,ran,_,safe,held,age,data,exit⟩ := single wf entry bound pass first
      obtain ⟨rfl,proj⟩ := exit rfl
      obtain ⟨stop₂,env,final,run,owns,valid,same,age₂,data₂,done⟩ :=
        ih safe proj held suffix more
      refine ⟨fun ice n => by simp [stop ice n,stop₂ ice n],env,final,?_,owns,valid,same,
        age₂.trans age,fun ice => (data₂ ice).trans (data ice),done⟩
      rw [eval_append,ran]
      exact run

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a ps = some (last,cs)) (seen : Trace cs ops full) :
    (∀ n, Instr.write (base.root x) n ∉ ops) ∧
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧ k.data s = h.data s ∧
      (full = true → e = last.frame.env ∧ project k = last.frame.table) := by
  simpa only [true_implies] using
      (soundWith (base := base) (x := x) (s := s) descend True
        (by
          intro a b p c h ops d safe proj here pass obs
          simpa only [true_implies] using one safe proj here pass obs)
        wf entry bound ok seen)

-- 不需要假设出口的权限表有效。由每次返回的交接证明逐步推出。
theorem exit_readyWith {chain : Chain} {l : Loans}
    (restore : ∀ {a b : State} {p : Site} {c : Code}, stepWith chain base x a p = some (b,c) →
      ∃ mid, chain base b.frame.env x b.names = some mid)
    (start : chain base a.frame.env x a.names = some l)
    (ok : checkWith chain base x a ps = some (last,cs)) :
    ∃ mid, chain base last.frame.env x last.names = some mid := by
  induction ps generalizing a l cs with
  | nil => cases ok; exact ⟨l,start⟩
  | cons p ps ih =>
    obtain ⟨⟨b,c⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨out,tail⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,again⟩ := restore pass
    exact ih again suffix

theorem exit_ready {l : Loans} (start : descend base a.frame.env x a.names = some l)
    (ok : check base x a ps = some (last,cs)) :
    ∃ mid, descend base last.frame.env x last.names = some mid := by
  apply exit_readyWith _ start ok
  intro a b p c pass
  obtain ⟨_,mid,_,_,again⟩ := extend pass
  exact ⟨mid,again⟩

-- 无论读者在哪一步加入，留在出口栈中的名字都能读取实际出口堆的原槽。
theorem read_current {l : Loans} {z : Name}
    (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (start : descend base a.frame.env x a.names = some l)
    (ok : check base x a ps = some (last,cs)) (seen : Trace cs ops true)
    (active : z ∈ last.names) :
    ∃ mid k n, descend base last.frame.env x last.names = some mid ∧
      Borrow.compile mid last.frame.env (.atom (.read z)) =
        some (last.frame.env,[.read (base.root x)]) ∧
      evalWith Heap.step a.frame.env h ops = some (last.frame.env,k) ∧
      k.data s = some n ∧ k.epoch s = h.epoch s ∧
      evalWith Heap.step a.frame.env h (ops ++ [.read (base.root x)]) =
        some (last.frame.env,{k with acc := n}) := by
  obtain ⟨mid,again⟩ := exit_ready start ok
  obtain ⟨_,e,k,ran,owns,_,held,age,_,exit⟩ := sound wf entry bound ok seen
  obtain ⟨rfl,_⟩ := exit rfl
  have live : (k.data s).isSome = true := (owns.cover s).mpr ⟨_,held⟩
  obtain ⟨n,hv⟩ := Option.isSome_iff_exists.mp live
  have root : mid.root z = base.root x := by
    simp [Loans.root,(StackChain.readers again z).1,active]
  have gate := (StackChain.readers again z).2.1.mpr (.inl active)
  refine ⟨mid,k,n,again,?_,ran,hv,age,?_⟩
  · simp [Borrow.compile,Borrow.authorize,root,gate,resolve,held]
  · rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,held,execute,Heap.step,Heap.lookup,hv,Heap.applyAt]

theorem resume {l : Loans} (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (start : descend base a.frame.env x a.names = some l)
    (ok : check base x a ps = some (last,cs)) (seen : Trace cs ops true) :
    ∃ mid k, descend base last.frame.env x last.names = some mid ∧
      evalWith Heap.step a.frame.env h ops = some (last.frame.env,k) ∧
      (∀ n, Borrow.compile mid last.frame.env (.atom (.write x n)) =
        if last.names = [] then some (last.frame.env,[.write (base.root x) n]) else none) ∧
      (last.names = [] → ∀ n, evalWith Heap.step a.frame.env h (ops ++ [.write (base.root x) n]) =
        some (last.frame.env,{k with data := put k.data s (some n)})) := by
  obtain ⟨mid,again⟩ := exit_ready start ok
  obtain ⟨_,e,k,ran,owns,_,held,_,_,exit⟩ := sound wf entry bound ok seen
  obtain ⟨rfl,_⟩ := exit rfl
  refine ⟨mid,k,again,ran,?_,?_⟩
  · intro n
    by_cases done : last.names = []
    · rw [done] at again
      cases again
      simp [done,Borrow.compile,Borrow.authorize,writer,resolve,held]
    · simp [done,Borrow.compile,StackChain.still_frozen done again (StackChain.same_root again) n]
  · intro _ n
    have live : (k.data s).isSome = true := (owns.cover s).mpr ⟨_,held⟩
    obtain ⟨_,hv⟩ := Option.isSome_iff_exists.mp live
    rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,held,execute,Heap.step,Heap.lookup,hv,Heap.applyAt]

end SHITalgebra.Owner.StackSeries
