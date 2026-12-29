import SHITalgebra.Core.Call.StackLoan
import SHITalgebra.Core.Storage.LoanJoin

/-! 名字从外到内排列。退出任意共享后缀时沿用调用的实际出口环境，
只有权限回到对应的父层。剩余共享链可接下一次结构化调用。 -/
namespace SHITalgebra.Owner.StackChain
open Storage.LoanJoin (descend nested_frozen)
open Borrow (Loans)
open Structured (Code Observe)

variable {l inner : Loans} {env : Env} {x y : Name} {ys keep gone : List Name}
  {f out : Frame []} {arg : Aggregate.Value} {ret : Name} {path : ScopeStack.Path}
  {shared excl : List Name} {code : Code} {ops : List Instr} {h : Heap}
  {d : Option Structured.Port}

-- 展开最后一次 enter，就能直接使用单层的跨调用定理。
theorem last_step (ne : ys ≠ []) (steps : descend l env x ys = some inner) :
    ∃ parent a b, Borrow.enter parent env .shared a b = some inner ∧
      parent.root a = l.root x := by
  induction ys generalizing l x with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp steps
    cases ys with
    | nil => cases rest; exact ⟨l,x,y,enter,rfl⟩
    | cons z zs =>
      obtain ⟨p,a,b,pass,root⟩ := ih (by simp) rest
      exact ⟨p,a,b,pass,root.trans (Borrow.access_granted enter).1⟩

theorem split_chain (steps : descend l env x (keep ++ gone) = some inner) :
    ∃ mid a, descend l env x keep = some mid ∧ descend mid env a gone = some inner := by
  induction keep generalizing l x with
  | nil => exact ⟨l,x,rfl,steps⟩
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨mid,a,first,last⟩ := ih rest
    exact ⟨mid,a,by simp [descend,enter,first],last⟩

-- 已有读者都保留，新增权限恰好是这条链上的名字。
theorem readers (steps : descend l env x ys = some inner) (z : Name) :
    inner.alias z = (if z ∈ ys then some (l.root x) else l.alias z) ∧
    ((inner.gate (l.root x)).allows (l.root x) z .shared = true ↔
      z ∈ ys ∨ (l.gate (l.root x)).allows (l.root x) z .shared = true) ∧
    (z ∈ ys → env z = none ∧ l.alias z = none) := by
  induction ys generalizing l x with
  | nil => cases steps; simp
  | cons y ys ih =>
    obtain ⟨child,enter,rest⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨alias,gate,fresh⟩ := ih rest
    rw [(Borrow.access_granted enter).1] at alias gate
    rw [Borrow.shared_readers enter] at gate
    obtain ⟨_,vacant,unused,_,ext⟩ := Borrow.enter_iff.mp enter
    have prev : child.alias z = if z = y then some (l.root x) else l.alias z := by
      rw [← ext]; rfl
    rw [prev] at alias fresh
    simp only [List.mem_cons]
    grind

theorem prefix_sound (wf : NoFuture h) (entry : project h = f.table)
    (ne : ys ≠ []) (steps : descend l f.env x ys = some inner)
    (ok : StackLoan.link inner f arg ret path shared excl = some (out,code))
    (seen : Observe code ops d) :
    (∀ n, Instr.write (l.root x) n ∉ ops) ∧
    ∃ e k s, evalWith Heap.step f.env h ops = some (e,k) ∧ f.env (l.root x) = some s ∧
      e (l.root x) = some s ∧ k.epoch s = h.epoch s ∧ k.data s = h.data s := by
  obtain ⟨parent,a,b,enter,root⟩ := last_step ne steps
  rw [← root]
  exact ⟨StackLoan.no_write enter ok seen,StackLoan.shared_prefix wf entry enter ok seen⟩

-- 一个共享层仍在，就连最初的独占出借者也不能写。其他同根路径同理。
theorem still_frozen (ne : ys ≠ []) (steps : descend l env x ys = some inner)
    {z : Name} (root : inner.root z = l.root x) (n : Nat) :
    Borrow.authorize inner (.write z n) = none := by
  have ice := nested_frozen ne steps
  cases g : inner.gate (l.root x) <;>
    simp [Borrow.authorize,root,g,Borrow.Gate.frozen,Borrow.Gate.allows] at ice ⊢

theorem same_root (steps : descend l env x ys = some inner) :
    inner.root x = l.root x := by
  unfold Loans.root
  rw [(readers steps x).1]
  split <;> rfl

-- 一次调用后选择任意弹栈位置。这里的 mid 来自入口，读写使用出口的绑定。
theorem unwind (wf : NoFuture h) (entry : project h = f.table)
    (writer : (l.gate (l.root x)).allows (l.root x) x .excl = true)
    (ne : keep ++ gone ≠ []) (steps : descend l f.env x (keep ++ gone) = some inner)
    (ok : StackLoan.link inner f arg ret path shared excl = some (out,code))
    (seen : Observe code ops (some .caller)) :
    ∃ mid k s, descend l f.env x keep = some mid ∧
      evalWith Heap.step f.env h ops = some (out.env,k) ∧
      f.env (l.root x) = some s ∧ out.env (l.root x) = some s ∧
      k.epoch s = h.epoch s ∧ k.data s = h.data s ∧
      (∀ z ∈ keep, Borrow.compile mid out.env (.atom (.read z)) =
        some (out.env,[.read (l.root x)])) ∧
      (∀ z ∈ gone, Borrow.compile mid out.env (.atom (.read z)) = none ∧
        ∀ n, Borrow.compile mid out.env (.atom (.write z n)) = none) ∧
      (∀ n, Borrow.compile mid out.env (.atom (.write x n)) =
        if keep = [] then some (out.env,[.write (l.root x) n]) else none) ∧
      (keep = [] → ∀ n, evalWith Heap.step f.env h (ops ++ [.write (l.root x) n]) =
        some (out.env,{k with data := put k.data s (some n)})) := by
  obtain ⟨mid,a,first,last⟩ := split_chain steps
  obtain ⟨e,k,s,run,bound,same,age,data⟩ := (prefix_sound wf entry ne steps ok seen).2
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved ok
  obtain ⟨_,_,ran,_,_,res,_⟩ := StackCall.returned wf entry pass seen
  rw [ran] at run
  cases run
  refine ⟨mid,k,s,first,ran,bound,same,age,data,?_,?_,?_,?_⟩
  · intro z mem
    have root : mid.root z = l.root x := by simp [Loans.root,(readers first z).1,mem]
    have gate := (readers first z).2.1.mpr (.inl mem)
    simp [Borrow.compile,Borrow.authorize,root,gate,resolve,same]
  · intro z mem
    obtain ⟨vacant,unused⟩ := (readers last z).2.2 mem
    have root : mid.root z = z := by simp [Loans.root,unused]
    have held : inner.available z = false := by
      simp [Loans.available,(readers last z).1,mem]
    have absent : out.env z = none := by
      cases live : out.env z with
      | none => rfl
      | some t =>
        rcases res.only z t live with dest | ⟨prior,_⟩
        · exact ((StackLoan.no_transfer ok held).2 dest).elim
        · simp [vacant] at prior
    constructor
    · cases g : (mid.gate z).allows z z .shared <;>
        simp [Borrow.compile,Borrow.authorize,root,g,resolve,absent]
    · intro n
      cases g : (mid.gate z).allows z z .excl <;>
        simp [Borrow.compile,Borrow.authorize,root,g,resolve,absent]
  · intro n
    by_cases done : keep = []
    · subst keep
      cases first
      simp [Borrow.compile,Borrow.authorize,writer,resolve,same]
    · simp [Borrow.compile,still_frozen done first (same_root first) n,done]
  · intro _ n
    have live := (f.owns.cover s).mpr ⟨_,bound⟩
    rw [← entry] at live
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
    rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,same,execute,Heap.step,Heap.lookup,data,hv,Heap.applyAt]

-- 检查借用链只依赖根的绑定和新增名字是否空闲。其他名字可以有变化。
theorem rebase {next : Env} (steps : descend l env x ys = some inner)
    (same : next (l.root x) = env (l.root x)) (free : ∀ z ∈ ys, next z = none) :
    descend l next x ys = some inner := by
  induction ys generalizing l x with
  | nil => exact steps
  | cons y ys ih =>
    obtain ⟨child,entered,rest⟩ := Option.bind_eq_some_iff.mp steps
    have again : Borrow.enter l next .shared x y = some child := by
      obtain ⟨found,_,tail⟩ := Borrow.enter_iff.mp entered
      exact Borrow.enter_iff.mpr ⟨same.symm ▸ found,free y List.mem_cons_self,tail⟩
    rw [descend,again]
    apply ih rest
    · rw [(Borrow.access_granted entered).1,same]
    · exact fun z mem => free z (List.mem_cons_of_mem _ mem)

variable {mid : Loans} {last : Frame []} {arg₂ : Aggregate.Value} {ret₂ : Name}
  {path₂ : ScopeStack.Path} {shared₂ excl₂ : List Name} {code₂ : Code} {ops₂ : List Instr}

-- 仅凭公共出口表即可交接。出口处每个退出的名字都没有所有者绑定或借用绑定。
theorem handoff (steps : descend l f.env x (keep ++ gone) = some inner)
    (cut : descend l f.env x keep = some mid)
    (ok : StackLoan.link inner f arg ret path shared excl = some (out,code)) :
    descend l out.env x keep = some mid ∧ ∀ z ∈ gone, out.env z = none ∧ mid.alias z = none := by
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved ok
  obtain ⟨_,_,⟨_,only⟩,_⟩ := StackCall.linked pass
  have preserved : ∀ z, inner.available z = false → out.env z = f.env z := by
    intro z held
    obtain ⟨outside,other⟩ := StackLoan.no_transfer ok held
    simp [only z other,StackCall.retained,outside]
  have vacant : ∀ z ∈ keep ++ gone, out.env z = none := by
    intro z mem
    obtain ⟨alias,_,fresh⟩ := readers steps z
    rw [preserved z (by simp [Loans.available,alias,mem])]
    exact (fresh mem).1
  constructor
  · by_cases done : keep = []
    · subst keep; exact cut
    apply rebase cut _ (fun z mem => vacant z (List.mem_append_left _ mem))
    obtain ⟨parent,a,b,entered,root⟩ := last_step (by simp [done]) steps
    apply preserved
    rw [← root]
    simp [Loans.available,(Borrow.access_granted entered).2.2.1]
  · obtain ⟨m,a,before,after⟩ := split_chain steps
    rw [cut] at before
    cases before
    exact fun z mem => ⟨vacant z (List.mem_append_right _ mem),((readers after z).2.2 mem).2⟩

-- 禁止把已经退出的名字作为旧实参传递。之后建立全新的绑定不在此限制内。
theorem expired (steps : descend l f.env x (keep ++ gone) = some inner)
    (cut : descend l f.env x keep = some mid)
    (ok : StackLoan.link inner f arg ret path shared excl = some (out,code))
    (next : StackLoan.link mid out arg₂ ret₂ path₂ shared₂ excl₂ = some (last,code₂))
    {z : Name} (removed : z ∈ gone) :
    z ∉ Aggregate.leaves arg₂ ∧ z ∉ shared₂ ++ excl₂ := by
  obtain ⟨empty,unused⟩ := (handoff steps cut ok).2 z removed
  obtain ⟨_,_,_,pass⟩ := StackLoan.resolved next
  constructor
  · intro owned
    exact (StackCall.linked pass).1.2.1 z (List.mem_append_right _ owned) empty
  · intro listed
    have mem := List.mem_map_of_mem (f := mid.root) listed
    rw [List.map_append] at mem
    obtain ⟨s,bound,_⟩ := StackCall.borrowed_live pass mem
    simp [Loans.root,unused,empty] at bound

-- 第一段必须已返回，第二段可停在任意指令边界。共享链仍非空。
theorem compose (wf : NoFuture h) (entry : project h = f.table)
    (ne : keep ≠ []) (steps : descend l f.env x (keep ++ gone) = some inner)
    (cut : descend l f.env x keep = some mid)
    (ok : StackLoan.link inner f arg ret path shared excl = some (out,code))
    (next : StackLoan.link mid out arg₂ ret₂ path₂ shared₂ excl₂ = some (last,code₂))
    (first : Observe code ops (some .caller)) (second : Observe code₂ ops₂ d) :
    (∀ n, Instr.write (l.root x) n ∉ ops ++ ops₂) ∧
    ∃ k e final s, evalWith Heap.step f.env h ops = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧
      evalWith Heap.step out.env k ops₂ = some (e,final) ∧
      evalWith Heap.step f.env h (ops ++ ops₂) = some (e,final) ∧
      OwnOK e (project final) ∧ NoFuture final ∧
      f.env (l.root x) = some s ∧ e (l.root x) = some s ∧
      final.epoch s = h.epoch s ∧ final.data s = h.data s ∧
      (d = some .caller → e = last.env ∧ project final = last.table) := by
  obtain ⟨_,_,_,a⟩ := StackLoan.resolved ok
  obtain ⟨_,_,_,b⟩ := StackLoan.resolved next
  obtain ⟨k,_,ran,proj,safe,_⟩ := StackCall.returned wf entry a first
  obtain ⟨stop,_,_,s,run,bound,same,age,data⟩ :=
    prefix_sound wf entry (by simp [ne]) steps ok first
  rw [ran] at run
  cases run
  obtain ⟨stop₂,e,final,t,run₂,here,held,age₂,data₂⟩ :=
    prefix_sound safe proj ne (handoff steps cut ok).1 next second
  rw [same] at here
  cases here
  obtain ⟨_,_,ran₂,owns,valid,_,exit⟩ := StackCall.prefix_sound safe proj b second
  rw [run₂] at ran₂
  cases ran₂
  refine ⟨fun n => by simp [stop n,stop₂ n],k,e,final,s,ran,proj,safe,run₂,?_,
    owns,valid,bound,held,age₂.trans age,data₂.trans data,exit⟩
  rw [eval_append,ran]
  exact run₂

end SHITalgebra.Owner.StackChain
