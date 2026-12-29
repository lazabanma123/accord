import SHITalgebra.Core.Call.StackExclusive

/-! 同一根上仍然活跃的一条再借用链。每一步从直接父层借出。
模式顺序由 enter 推出。进入共享段前后，独占前缀保持不变。 -/
namespace SHITalgebra.Owner.StackMixed
open Borrow (Loans Mode)
open StackSeries (State Site Trace)
open Storage.LoanJoin (descend)

abbrev Path := List (Mode × Name)

def walk (l : Loans) (env : Env) (x : Name) : Path → Option Loans
  | [] => some l
  | (m,y) :: rest => do
    let child ← Borrow.enter l env m x y
    walk child env y rest

def tags (m : Mode) (xs : List Name) : Path := xs.map (m,·)

variable {base mid inner : Loans} {env : Env} {x : Name} {path : Path}
  {xs ys : List Name}

-- 只要当前根已经冻结，下一步就只能继续共享。
private theorem frozen_walk (ice : (base.gate (base.root x)).frozen = true)
    (ok : walk base env x path = some inner) :
    ∃ ys, path = tags .shared ys ∧ descend base env x ys = some inner := by
  induction path generalizing base x with
  | nil => exact ⟨[],rfl,ok⟩
  | cons pair rest ih =>
    obtain ⟨m,y⟩ := pair
    obtain ⟨child,pass,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases m with
    | excl =>
      have permit := (Borrow.enter_iff.mp pass).2.2.2.1
      cases g : base.gate (base.root x) <;>
        simp [g,Borrow.Gate.allows,Borrow.Gate.frozen] at permit ice
    | shared =>
      obtain ⟨root,_,_,freeze⟩ := Borrow.access_granted pass
      obtain ⟨ys,rfl,done⟩ := ih (by rw [root,freeze]; rfl) tail
      exact ⟨y :: ys,rfl,by simp [descend,pass,done]⟩

theorem walk_tags (base : Loans) (env : Env) (x : Name) (xs ys : List Name) :
    walk base env x (tags .excl xs ++ tags .shared ys) =
      (StackExclusive.descend base env x xs).bind fun l => descend l env (xs.getLastD x) ys := by
  induction xs generalizing base x with
  | nil =>
    change walk base env x (tags .shared ys) = descend base env x ys
    induction ys generalizing base x with
    | nil => rfl
    | cons y ys ih =>
      change walk base env x ((.shared,y) :: tags .shared ys) = _
      rw [walk,descend]
      cases Borrow.enter base env .shared x y with
      | none => rfl
      | some child => exact ih child y
  | cons y xs ih =>
    change walk base env x ((.excl,y) :: (tags .excl xs ++ tags .shared ys)) = _
    rw [walk,StackExclusive.descend,List.getLastD_cons]
    cases Borrow.enter base env .excl x y with
    | none => rfl
    | some child => exact ih child y

-- 形状是必要条件。反向还须两段分别通过名字、根绑定和权限检查。
theorem normal_form : walk base env x path = some inner ↔
    ∃ xs ys mid, path = tags .excl xs ++ tags .shared ys ∧
      StackExclusive.descend base env x xs = some mid ∧
      descend mid env (xs.getLastD x) ys = some inner := by
  constructor
  · intro ok
    induction path generalizing base x with
    | nil => exact ⟨[],[],base,rfl,rfl,ok⟩
    | cons pair rest ih =>
      obtain ⟨m,y⟩ := pair
      obtain ⟨child,pass,tail⟩ := Option.bind_eq_some_iff.mp ok
      cases m with
      | excl =>
        obtain ⟨xs,ys,l,rfl,pre,post⟩ := ih tail
        exact ⟨y :: xs,ys,l,rfl,by simp [StackExclusive.descend,pass,pre],
          by rw [List.getLastD_cons]; exact post⟩
      | shared =>
        obtain ⟨root,_,_,freeze⟩ := Borrow.access_granted pass
        obtain ⟨ys,rfl,post⟩ := frozen_walk (by rw [root,freeze]; rfl) tail
        exact ⟨[],y :: ys,base,rfl,rfl,by simp [descend,pass,post]⟩
  · rintro ⟨xs,ys,l,rfl,pre,post⟩
    rw [walk_tags,pre]
    exact post

theorem lender
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (pre : StackExclusive.descend base env x xs = some mid) :
    mid.root (xs.getLastD x) = base.root x ∧
    (mid.gate (base.root x)).allows (base.root x) (xs.getLastD x) .excl = true := by
  have mem : xs.getLastD x ∈ x :: xs := by
    rw [← List.getLastD_cons (a := x)]
    exact List.getLast_mem (by simp)
  obtain ⟨root,grant⟩ := StackExclusive.authority writer pre _ mem .excl
  exact ⟨root,grant.mpr rfl⟩

-- 在原根的权限门上刻画所有名字，包括当前链之外已暂停的祖先。
theorem authority
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (pre : StackExclusive.descend base env x xs = some mid)
    (post : descend mid env (xs.getLastD x) ys = some inner) (z : Name) :
    ((inner.gate (base.root x)).allows (base.root x) z .shared = true ↔
      z = xs.getLastD x ∨ z ∈ ys) ∧
    ((inner.gate (base.root x)).allows (base.root x) z .excl = true ↔
      z = xs.getLastD x ∧ ys = []) := by
  obtain ⟨root,grant⟩ := lender writer pre
  have readers := (StackChain.readers post z).2.1
  rw [root] at readers
  constructor
  · rw [readers,or_comm]
    cases g : mid.gate (base.root x) <;> simp [g,Borrow.Gate.allows] at grant ⊢ <;> simp [grant]
  · by_cases empty : ys = []
    · subst ys
      cases post
      cases g : mid.gate (base.root x) <;> simp [g,Borrow.Gate.allows] at grant ⊢ <;> simp [grant]
    · have ice := Storage.LoanJoin.nested_frozen empty post
      rw [root] at ice
      cases g : inner.gate (base.root x) <;>
        simp [g,Borrow.Gate.frozen,Borrow.Gate.allows,empty] at ice ⊢

variable {a last out : State} {ps qs : List Site} {cs ds : List Structured.Code}
  {ops tail : List Instr} {h : Heap} {s : Slot} {full : Bool}

-- 每次共享调用都保留出借根的绑定，也不能把任何外层借用名当成返回名。
theorem preserved (ok : StackSeries.check mid x a ps = some (last,cs)) (z : Name)
    (held : z = mid.root x ∨ mid.alias z ≠ none) :
    last.frame.env z = a.frame.env z := by
  induction ps generalizing a cs with
  | nil => cases ok; rfl
  | cons p ps ih =>
    obtain ⟨⟨b,c⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨f,ds⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [ih suffix]
    obtain ⟨ne,_,_,_,l,chain,linked⟩ := StackSeries.checked pass
    have locked : l.available z = false := by
      rcases held with rfl | alias
      · have ice := Storage.LoanJoin.nested_frozen ne chain
        cases g : l.gate (mid.root x) <;>
          simp [Loans.available,g,Borrow.Gate.frozen,Borrow.Gate.openOwner] at ice ⊢
      · rw [Loans.available,(StackChain.readers chain z).1]
        split <;> simp [alias]
    obtain ⟨outside,other⟩ := StackLoan.no_transfer linked locked
    obtain ⟨_,_,_,called⟩ := StackLoan.resolved linked
    obtain ⟨_,_,⟨_,only⟩,_⟩ := StackCall.linked called
    simp [only z other,StackCall.retained,outside]

-- 保留前缀，用实际出口绑定重建剩余的混合栈。共享后缀可缩短、增长或完全退出。
theorem rejoin
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (pre : StackExclusive.descend base a.frame.env x xs = some mid)
    (post : descend mid a.frame.env (xs.getLastD x) a.names = some inner)
    (ok : StackSeries.check mid (xs.getLastD x) a ps = some (last,cs)) :
    StackExclusive.descend base last.frame.env x xs = some mid ∧
    ∃ l, walk base last.frame.env x (tags .excl xs ++ tags .shared last.names) = some l ∧
      ∀ z, ((l.gate (base.root x)).allows (base.root x) z .shared = true ↔
        z = xs.getLastD x ∨ z ∈ last.names) ∧
        ((l.gate (base.root x)).allows (base.root x) z .excl = true ↔
          z = xs.getLastD x ∧ last.names = []) := by
  have root := (lender writer pre).1
  have same : StackExclusive.descend base last.frame.env x xs = some mid := by
    apply StackExclusive.rebind pre
    · exact preserved ok _ (.inl root.symm)
    · intro y mem
      rw [preserved ok y (.inr (by simp [(StackExclusive.aliases pre y).1,mem]))]
      exact ((StackExclusive.aliases pre y).2 mem).1
  obtain ⟨l,readers⟩ := StackSeries.exit_ready post ok
  exact ⟨same,l,normal_form.mpr ⟨xs,last.names,mid,rfl,same,readers⟩,authority writer same readers⟩

-- 共享调用全部返回，最后一层共享已退出，后段可以在任意独占调用内停下。
-- 用同一槽的实际值接续，旧环境和旧堆都不参与回滚。
theorem compose
    (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (writer : (base.gate (base.root x)).allows (base.root x) x .excl = true)
    (pre : StackExclusive.descend base a.frame.env x xs = some mid)
    (post : descend mid a.frame.env (xs.getLastD x) a.names = some inner)
    (ok : StackSeries.check mid (xs.getLastD x) a ps = some (last,cs))
    (seen : Trace cs ops true) (done : last.names = [])
    (next : StackExclusive.check base x ⟨last.frame,xs⟩ qs = some (out,ds))
    (more : Trace ds tail full) :
    (∀ n, Instr.write (base.root x) n ∉ ops) ∧
    ∃ k e final, evalWith Heap.step a.frame.env h ops = some (last.frame.env,k) ∧
      k.data s = h.data s ∧ k.epoch s = h.epoch s ∧
      Borrow.compile mid last.frame.env (.atom (.read (xs.getLastD x))) =
        some (last.frame.env,[.read (base.root x)]) ∧
      (∀ n, Borrow.compile mid last.frame.env (.atom (.write (xs.getLastD x) n)) =
        some (last.frame.env,[.write (base.root x) n])) ∧
      evalWith Heap.step a.frame.env h (ops ++ tail) = some (e,final) ∧
      OwnOK e (project final) ∧ NoFuture final ∧ e (base.root x) = some s ∧
      final.epoch s = h.epoch s ∧
      (full = true → e = out.frame.env ∧ project final = out.frame.table) := by
  have root := (lender writer pre).1
  obtain ⟨same,l,walked,access⟩ := rejoin writer pre post ok
  rw [walk_tags,same,done] at walked
  cases walked
  have read := (access (xs.getLastD x)).1.mpr (.inl rfl)
  have write := (access (xs.getLastD x)).2.mpr ⟨rfl,done⟩
  have first := StackSeries.sound wf entry (s := s) (by rw [root,bound]) ok seen
  rw [root] at first
  obtain ⟨stop,e,k,run,_,safe,held,age,data,exit⟩ := first
  obtain ⟨rfl,proj⟩ := exit rfl
  obtain ⟨e,final,ran,owns,valid,pinned,age₂,finish⟩ :=
    StackExclusive.sound (a := ⟨last.frame,xs⟩) safe proj held next more
  refine ⟨stop,k,e,final,run,data,age,?_,?_,?_,owns,valid,pinned,age₂.trans age,finish⟩
  · simp only [Borrow.compile,Borrow.authorize,root,read,ite_true]
    simp [resolve,held]
  · intro n
    simp only [Borrow.compile,Borrow.authorize,root,write,ite_true]
    simp [resolve,held]
  · rw [eval_append,run]
    exact ran

-- 一个共享阶段接一个独占阶段。入口先验证整条链，交接点必须退出全部共享层。
def link (base : Loans) (x : Name) (xs : List Name) (a : State) (ps qs : List Site) :
    Option (State × List Structured.Code) := do
  guard ((base.gate (base.root x)).allows (base.root x) x .excl)
  let mid ← StackExclusive.descend base a.frame.env x xs
  let _ ← descend mid a.frame.env (xs.getLastD x) a.names
  let (last,cs) ← StackSeries.check mid (xs.getLastD x) a ps
  guard (last.names.isEmpty)
  let (out,ds) ← StackExclusive.check base x ⟨last.frame,xs⟩ qs
  return (out,cs ++ ds)

theorem linked (ok : link base x xs a ps qs = some (out,cs)) :
    (base.gate (base.root x)).allows (base.root x) x .excl = true ∧
    ∃ mid inner last us vs, StackExclusive.descend base a.frame.env x xs = some mid ∧
      descend mid a.frame.env (xs.getLastD x) a.names = some inner ∧
      StackSeries.check mid (xs.getLastD x) a ps = some (last,us) ∧ last.names = [] ∧
      StackExclusive.check base x ⟨last.frame,xs⟩ qs = some (out,vs) ∧ cs = us ++ vs := by
  unfold link at ok
  obtain ⟨_,allowed,rest⟩ := Option.bind_eq_some_iff.mp ok
  have writer : (base.gate (base.root x)).allows (base.root x) x .excl = true := by
    cases g : (base.gate (base.root x)).allows (base.root x) x .excl <;> simp [guard,g] at allowed ⊢
  obtain ⟨mid,pre,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨inner,post,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨last,us⟩,first,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,empty,rest⟩ := Option.bind_eq_some_iff.mp rest
  have done : last.names = [] := by
    cases g : last.names <;> simp [guard,g] at empty ⊢
  obtain ⟨⟨out,vs⟩,second,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨writer,mid,inner,last,us,vs,pre,post,first,done,second,rfl⟩

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (ok : link base x xs a ps qs = some (out,cs)) (seen : Trace cs ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = out.frame.env ∧ project k = out.frame.table) := by
  obtain ⟨writer,mid,inner,last,us,vs,pre,post,first,done,second,rfl⟩ := linked ok
  rcases seen.split with ⟨pause,rfl⟩ | ⟨head,tail,rfl,complete,more⟩
  · have root := (lender writer pre).1
    have left := StackSeries.sound wf entry (s := s) (by rw [root,bound]) first pause
    rw [root] at left
    obtain ⟨_,e,k,run,owns,safe,held,age,_,_⟩ := left
    exact ⟨e,k,run,owns,safe,held,age,by simp⟩
  · obtain ⟨_,_,e,k,_,_,_,_,_,ran,owns,safe,held,age,finish⟩ :=
      compose wf entry bound writer pre post first complete done second more
    exact ⟨e,k,ran,owns,safe,held,age,finish⟩

end SHITalgebra.Owner.StackMixed
