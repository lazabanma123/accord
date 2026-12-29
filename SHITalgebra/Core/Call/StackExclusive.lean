import SHITalgebra.Core.Call.StackSeries

/-! 同根独占再借用。只有栈顶可访问原槽。调用返回时还原权限，保留实际出口堆。 -/
namespace SHITalgebra.Owner.StackExclusive
open StackSeries (State Site Trace)
open Borrow (Loans)
open Structured (Code Observe)

def descend (l : Loans) (env : Env) (x : Name) : List Name → Option Loans
  | [] => some l
  | y :: ys => do
    let child ← Borrow.enter l env .excl x y
    descend child env y ys

abbrev step := StackSeries.stepWith descend
abbrev check := StackSeries.checkWith descend

variable {base inner : Loans} {env : Env} {x z : Name} {ys : List Name}
  {a b last : State} {p : Site} {ps : List Site} {c : Code} {cs : List Code}
  {h : Heap} {s : Slot} {ops : List Instr} {full : Bool}

theorem top (ne : ys ≠ []) (chain : descend base env x ys = some inner) :
    inner.root (ys.getLastD x) = base.root x ∧
    inner.gate (base.root x) = .exclusive (ys.getLastD x) := by
  induction ys generalizing base x with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp chain
    have root := (Borrow.access_granted enter).1
    rw [List.getLastD_cons]
    cases ys with
    | nil =>
      cases rest
      obtain ⟨_,_,_,_,eq⟩ := Borrow.enter_iff.mp enter
      refine ⟨root,?_⟩
      rw [← eq]
      simp [Loans.extend,put]
    | cons z zs =>
      rw [← root]
      exact ih (by simp) rest

theorem suspended (ne : ys ≠ []) (chain : descend base env x ys = some inner)
    (other : z ≠ ys.getLastD x) (same : inner.root z = base.root x) (n : Nat) :
    Borrow.authorize inner (.read z) = none ∧ Borrow.authorize inner (.write z n) = none := by
  simpa [Borrow.authorize,same,(top ne chain).2,Borrow.Gate.allows] using other

-- 即使函数体没有使用实参，也不能通过形参表给祖先重新授权。
theorem holder_only (chain : descend base a.frame.env x a.names = some inner)
    (ne : a.names ≠ []) (same : inner.root z = base.root x)
    (linked : StackLoan.link inner a.frame p.arg p.ret p.path p.shared p.excl = some (b.frame,c))
    (arg : z ∈ p.shared ++ p.excl) : z = a.names.getLastD x := by
  obtain ⟨⟨_,_,read,write⟩,_⟩ := StackLoan.resolved linked
  rcases List.mem_append.mp arg with mem | mem
  · simpa [same,(top ne chain).2,Borrow.Gate.allows] using read z mem
  · simpa [same,(top ne chain).2,Borrow.Gate.allows] using write z mem

theorem aliases (chain : descend base env x ys = some inner) (z : Name) :
    inner.alias z = (if z ∈ ys then some (base.root x) else base.alias z) ∧
    (z ∈ ys → env z = none ∧ base.alias z = none) := by
  induction ys generalizing base x with
  | nil => cases chain; simp
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp chain
    obtain ⟨alias,fresh⟩ := ih rest
    rw [(Borrow.access_granted enter).1] at alias
    obtain ⟨_,vacant,unused,_,ext⟩ := Borrow.enter_iff.mp enter
    have prev : child.alias z = if z = y then some (base.root x) else base.alias z := by
      rw [← ext]; rfl
    rw [prev] at alias fresh
    simp only [List.mem_cons]
    grind

-- 在合法的出借点，任意深度的栈（包括空栈）都恰有一个能读写的名字。
theorem authority (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (chain : descend base env x ys = some inner) (z : Name) (mem : z ∈ x :: ys)
    (m : Borrow.Mode) :
    inner.root z = base.root x ∧
    ((inner.gate (base.root x)).allows (base.root x) z m = true ↔ z = ys.getLastD x) := by
  by_cases done : ys = []
  · subst ys
    cases chain
    simp at mem
    subst z
    cases g : base.gate (base.root x) <;> simp [g,Borrow.Gate.allows] at writer ⊢ <;> assumption
  · refine ⟨?_,by simp [(top done chain).2,Borrow.Gate.allows]⟩
    rcases List.mem_cons.mp mem with rfl | active
    · unfold Loans.root
      rw [(aliases chain z).1]
      split <;> rfl
    · simp [Loans.root,(aliases chain z).1,active]

private theorem replay {out : Env} (chain : descend base env x ys = some inner)
    (bound : out (base.root x) = env (base.root x))
    (vacant : ∀ y ∈ ys, out y = none) (n : Nat) :
    ∃ mid, descend base env x (ys.take n) = some mid ∧
      descend base out x (ys.take n) = some mid := by
  induction ys generalizing base x n with
  | nil => exact ⟨base,by simp [descend],by simp [descend]⟩
  | cons y ys ih =>
    cases n with
    | zero => exact ⟨base,rfl,rfl⟩
    | succ n =>
      obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp chain
      have again : Borrow.enter base out .excl x y = some child := by
        obtain ⟨live,_,free,allowed,eq⟩ := Borrow.enter_iff.mp enter
        exact Borrow.enter_iff.mpr ⟨by rw [bound]; exact live,vacant y (by simp),free,allowed,eq⟩
      obtain ⟨mid,prev,current⟩ := ih rest (by rw [(Borrow.access_granted enter).1,bound])
        (fun z mem => vacant z (List.mem_cons_of_mem _ mem)) n
      exact ⟨mid,by simp [descend,enter,prev],by simp [descend,again,current]⟩

-- 一段内层调用可以改变其他绑定。重建整个独占前缀只需原根和这组借用名。
theorem rebind {out : Env} (chain : descend base env x ys = some inner)
    (bound : out (base.root x) = env (base.root x))
    (vacant : ∀ y ∈ ys, out y = none) :
    descend base out x ys = some inner := by
  obtain ⟨mid,prev,current⟩ := replay chain bound vacant ys.length
  rw [List.take_length,chain] at prev
  cases prev
  simpa using current

theorem descend_append {mid : Loans} {keep : List Name}
    (cut : descend base env x keep = some mid) (extra : List Name) :
    descend base env x (keep ++ extra) = descend mid env (keep.getLastD x) extra := by
  induction keep generalizing base x with
  | nil => cases cut; rfl
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp cut
    rw [List.cons_append,descend,enter,List.getLastD_cons]
    exact ih rest

theorem handoff (ok : step base x a p = some (b,c)) :
    ∃ mid, descend base a.frame.env x (p.kept a) = some mid ∧
      descend base b.frame.env x (p.kept a) = some mid ∧
      ∀ z ∈ p.dropped a, b.frame.env z = none ∧ mid.alias z = none := by
  obtain ⟨ne,_,_,_,inner,chain,linked⟩ := StackSeries.checkedWith ok
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved linked
  obtain ⟨_,_,⟨_,only⟩,_⟩ := StackCall.linked pass
  have preserved : ∀ z, inner.available z = false → b.frame.env z = a.frame.env z := by
    intro z held
    obtain ⟨outside,other⟩ := StackLoan.no_transfer linked held
    simp [only z other,StackCall.retained,outside]
  have bound := preserved (base.root x) (by simp [Loans.available,(top ne chain).2,Borrow.Gate.openOwner])
  have vacant : ∀ y ∈ a.names, b.frame.env y = none := by
    intro y mem
    rw [preserved y (by simp [Loans.available,(aliases chain y).1,mem])]
    exact ((aliases chain y).2 mem).1
  obtain ⟨mid,prev,again⟩ := replay chain bound vacant (a.names.length - p.pop)
  refine ⟨mid,prev,again,?_⟩
  intro z mem
  have all := List.mem_of_mem_drop mem
  refine ⟨vacant z all,?_⟩
  have split : p.kept a ++ p.dropped a = a.names := List.take_append_drop _ _
  have cut : descend base a.frame.env x (p.kept a) = some mid := prev
  rw [← split,descend_append cut] at chain
  exact ((aliases chain z).2 mem).2

theorem extend (ok : step base x a p = some (b,c)) :
    ∃ mid final, descend base b.frame.env x (p.kept a) = some mid ∧
      descend mid b.frame.env ((p.kept a).getLastD x) p.push = some final ∧
      descend base b.frame.env x b.names = some final := by
  obtain ⟨_,_,names,valid,_⟩ := StackSeries.checkedWith ok
  obtain ⟨mid,_,cut,_⟩ := handoff ok
  rcases valid with nil | ⟨_,someChain⟩
  · rw [names,nil,List.append_nil]
    exact ⟨mid,mid,cut,rfl,cut⟩
  · obtain ⟨final,done⟩ := Option.isSome_iff_exists.mp someChain
    refine ⟨mid,final,cut,?_,done⟩
    rwa [names,descend_append cut] at done

-- 退出且没有重新借出的名字不再指向任何槽。
theorem expired {z : Name} {final : Loans} (ok : step base x a p = some (b,c))
    (ready : descend base b.frame.env x b.names = some final)
    (removed : z ∈ p.dropped a) (unused : z ∉ p.push) :
    b.frame.env z = none ∧ final.alias z = none ∧
    Borrow.compile final b.frame.env (.atom (.read z)) = none ∧
    ∀ n, Borrow.compile final b.frame.env (.atom (.write z n)) = none := by
  obtain ⟨mid,_,cut,old⟩ := handoff ok
  obtain ⟨vacant,free⟩ := old z removed
  rw [(StackSeries.checkedWith ok).2.2.1,descend_append cut] at ready
  have gone : final.alias z = none := by
    rw [(aliases ready z).1,ite_eq_right unused,free]
  have root : final.root z = z := by simp [Loans.root,gone]
  refine ⟨vacant,gone,?_,?_⟩
  · cases g : (final.gate z).allows z z .shared <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,vacant]
  · intro n
    cases g : (final.gate z).allows z z .excl <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,vacant]

theorem exit_ready (start : descend base a.frame.env x a.names = some inner)
    (ok : check base x a ps = some (last,cs)) :
    ∃ mid, descend base last.frame.env x last.names = some mid := by
  apply StackSeries.exit_readyWith _ start ok
  intro a b p c pass
  obtain ⟨_,mid,_,_,again⟩ := extend pass
  exact ⟨mid,again⟩

private theorem one {d : Option Structured.Port}
    (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : step base x a p = some (b,c)) (seen : Observe c ops d) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (d = some .caller → e = b.frame.env ∧ project k = b.frame.table) := by
  obtain ⟨ne,_,_,_,_,chain,linked⟩ := StackSeries.checkedWith ok
  have outside := (StackLoan.no_transfer linked (r := base.root x)
    (by simp [Loans.available,(top ne chain).2,Borrow.Gate.openOwner])).1
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved linked
  obtain ⟨e,k,run,owns,safe,pinned,exit⟩ := StackCall.prefix_sound wf entry pass seen
  obtain ⟨held,age,_⟩ := pinned _ _ bound ((Call.reserved_iff bound).mpr outside)
  exact ⟨e,k,run,owns,safe,held,age,exit⟩

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : check base x a ps = some (last,cs)) (seen : Trace cs ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = last.frame.env ∧ project k = last.frame.table) := by
  simpa using
    (StackSeries.soundWith (base := base) (x := x) (s := s) descend False
      (by
        intro a b p c h ops d safe proj here pass obs
        simpa using one safe proj here pass obs)
      wf entry bound ok seen)

-- 全部退出就交回 x，仍有借用时只交给当前最内层。
theorem resume (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (start : descend base a.frame.env x a.names = some inner)
    (ok : check base x a ps = some (last,cs)) (seen : Trace cs ops true) :
    ∃ mid k n, descend base last.frame.env x last.names = some mid ∧
      evalWith Heap.step a.frame.env h ops = some (last.frame.env,k) ∧
      k.data s = some n ∧ k.epoch s = h.epoch s ∧
      Borrow.compile mid last.frame.env (.atom (.read (last.names.getLastD x))) =
        some (last.frame.env,[.read (base.root x)]) ∧
      (∀ v, Borrow.compile mid last.frame.env (.atom (.write (last.names.getLastD x) v)) =
        some (last.frame.env,[.write (base.root x) v])) ∧
      evalWith Heap.step a.frame.env h (ops ++ [.read (base.root x)]) =
        some (last.frame.env,{k with acc := n}) ∧
      (∀ v, evalWith Heap.step a.frame.env h (ops ++ [.write (base.root x) v]) =
        some (last.frame.env,{k with data := put k.data s (some v)})) := by
  obtain ⟨mid,again⟩ := exit_ready start ok
  obtain ⟨e,k,ran,owns,_,held,age,exit⟩ := sound wf entry bound ok seen
  obtain ⟨rfl,_⟩ := exit rfl
  have live : (k.data s).isSome = true := (owns.cover s).mpr ⟨_,held⟩
  obtain ⟨n,hv⟩ := Option.isSome_iff_exists.mp live
  have active : last.names.getLastD x ∈ x :: last.names := by
    rw [← List.getLastD_cons (a := x)]
    exact List.getLast_mem (by simp)
  obtain ⟨root,grant⟩ := authority writer again _ active .excl
  have write := grant.mpr rfl
  have read := (authority writer again _ active .shared).2.mpr rfl
  refine ⟨mid,k,n,again,ran,hv,age,?_,?_,?_,?_⟩
  · simp only [Borrow.compile,Borrow.authorize,root,read,ite_true]
    simp [resolve,held]
  · intro v
    simp only [Borrow.compile,Borrow.authorize,root,write,ite_true]
    simp [resolve,held]
  · rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,held,execute,Heap.step,Heap.lookup,hv,Heap.applyAt]
  · intro v
    rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,held,execute,Heap.step,Heap.lookup,hv,Heap.applyAt]

end SHITalgebra.Owner.StackExclusive
