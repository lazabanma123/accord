import SHITalgebra.Core.Borrow.Borrow

/-! 串行化的所有权交接点。用消除遮蔽后的名字表示发送方和接收方的槽位绑定。
这里验证一个无额外分配依赖的整槽，实际通信和同步不在模型内。 -/
namespace SHITalgebra.Owner.TransferExit

open Borrow (Loans)

def send (l : Loans) (env : Env) (x y : Name) : Option Env := do
  let op ← Borrow.authorize l (.move x y)
  let (next,_) ← resolve env op
  return next

-- 空绑定不生成释放。仍在借用中的根必须先结束借用。
def finish (l : Loans) (env : Env) (x : Name) : Option (List Instr) :=
  if l.available x then some (cleanup env [x]) else none

def relay (l : Loans) (env : Env) (x : Name) : List Name → Option (Env × Name)
  | [] => some (env,x)
  | y :: rest => do
    let next ← send l env x y
    relay l next y rest

variable {l inner : Loans} {env next : Env} {x y z : Name} {s : Slot} {t : Table}
  {h : Heap} {route : List Name}

theorem send_iff :
    send l env x y = some next ↔ l.available x = true ∧ l.available y = true ∧
      (∃ s, env x = some s) ∧ env y = none ∧ transfer env x y = next := by
  cases a : l.available x <;> cases b : l.available y <;>
    cases src : env x <;> cases dst : env y <;>
    simp [send,Borrow.authorize,resolve,a,b,src,dst]

-- 旧名失效，接收者接管同一槽。移动当下不触碰堆。
theorem moved (ok : OwnOK env (project h)) (src : env x = some s)
    (pass : send l env x y = some next) :
    evalWith Heap.step env h [.move x y] = some (next,h) ∧
    OwnOK next (project h) ∧ next x = none ∧ next y = some s ∧
    finish l next x = some [] ∧ finish l next y = some [.free y] ∧
    resolve next (.read x) = none ∧ resolve next (.free x) = none := by
  obtain ⟨a,b,_,vacant,rfl⟩ := send_iff.mp pass
  obtain ⟨_,owns,gone,here,_⟩ := move_spec ok src vacant
  obtain ⟨noRead,_,noFree,_⟩ := old_name_rejected vacant 0 y
  exact ⟨move_unchanged _ _ src vacant,owns,gone,here,
    by simp [finish,a,cleanup,gone],by simp [finish,b,cleanup,here],noRead,noFree⟩

-- 名字可多次交接，甚至可以转回最初的名字。清理责任按当前所有者判定。
theorem owner (ok : OwnOK env t) (src : env x = some s) (ready : l.available x = true)
    (pass : relay l env x route = some (next,y)) :
    OwnOK next t ∧ next y = some s ∧ l.available y = true ∧
      ∀ z, next z = some s → z = y := by
  induction route generalizing env x with
  | nil =>
    cases pass
    exact ⟨ok,src,ready,fun _ bound => ok.unique bound src⟩
  | cons z rest ih =>
    obtain ⟨mid,step,later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,openZ,_,vacant,rfl⟩ := send_iff.mp step
    obtain ⟨_,owns,_,here,_⟩ := move_spec ok src vacant
    exact ih owns here openZ later

-- 只看退出时的表和存活性，载荷可以是任意值。世代推进一次，重复清理不再发 F。
theorem release_once (wf : NoFuture h) (ok : OwnOK env (project h))
    (bound : env x = some s) (ready : l.available x = true) :
    finish l env x = some [.free x] ∧
    ∃ e k, evalWith Heap.step env h [.free x] = some (e,k) ∧
      k.data s = none ∧ k.epoch s = h.epoch s + 1 ∧ finish l e x = some [] ∧
      ∀ r, r ≠ s → k.data r = h.data r ∧ k.epoch r = h.epoch r := by
  obtain ⟨e,k,_,ran,exit,_,_⟩ := cleanup_spec [x] wf ok
  obtain ⟨gone,epoch⟩ := exit.freed s ⟨x,by simp,bound⟩
  refine ⟨by simp [finish,ready,cleanup,bound],e,k,by simpa [cleanup,bound] using ran,
    gone,epoch,by simp [finish,ready,cleanup,exit.names],?_⟩
  intro r ne
  apply exit.kept
  simp [localSlot,bound,Ne.symm ne]

theorem final_owner (wf : NoFuture h) (ok : OwnOK env (project h))
    (src : env x = some s) (ready : l.available x = true)
    (pass : relay l env x route = some (next,y)) :
    (∀ z, next z = some s → z = y) ∧ finish l next y = some [.free y] ∧
    ∃ e k, evalWith Heap.step next h [.free y] = some (e,k) ∧
      k.data s = none ∧ k.epoch s = h.epoch s + 1 ∧ finish l e y = some [] := by
  obtain ⟨owns,here,openY,unique⟩ := owner ok src ready pass
  obtain ⟨emit,e,k,ran,gone,epoch,empty,_⟩ := release_once wf owns here openY
  exact ⟨unique,emit,e,k,ran,gone,epoch,empty⟩

-- 共享读者可读，但没有清理责任。整槽规则也暂停所有者的移动、写入和释放。
theorem shared (entry : Borrow.enter l env .shared x y = some inner) (z : Name) (v : Nat) :
    let root := l.root x
    Borrow.authorize inner (.read y) = some (.read root) ∧
    Borrow.authorize inner (.write y v) = none ∧ finish inner env y = none ∧
    send inner env root z = none ∧ finish inner env root = none ∧
    Borrow.authorize inner (.free root) = none := by
  obtain ⟨root,read,closed,frozen⟩ := Borrow.access_granted entry
  have held : inner.available (l.root x) = false := by simp [Loans.available,closed]
  have alias : inner.available y = false := by
    rw [← (Borrow.enter_iff.mp entry).2.2.2.2]
    simp [Loans.available,Loans.extend,put]
  have denied : (inner.gate (l.root x)).allows (l.root x) y .excl = false := by
    cases g : inner.gate (l.root x) <;>
      simp [g,Borrow.Gate.frozen,Borrow.Gate.allows] at frozen ⊢
  simp [send,finish,Borrow.authorize,root,read,denied,held,alias]

-- 在最后一层共享退出后交接。用子块实际出口，不恢复入口时其他名字的绑定。
theorem after_readers {body : Borrow.Code} {ops : List Instr}
    (wf : NoFuture h) (ok : OwnOK env (project h)) (bound : env x = some s)
    (ready : l.available x = true) (entry : Borrow.enter l env .shared x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops))
    (typed : evalWith Table.step env (project h) ops = some (next,t))
    (dest : l.available z = true) (vacant : next z = none) :
    ∃ last, evalWith Heap.step env h ops = some (next,last) ∧
      last.data s = h.data s ∧ last.epoch s = h.epoch s ∧
      send l next x z = some (transfer next x z) ∧
      finish l (transfer next x z) x = some [] ∧
      finish l (transfer next x z) z = some [.free z] ∧
      ∃ e k, evalWith Heap.step (transfer next x z) last [.free z] = some (e,k) ∧
        k.data s = none ∧ k.epoch s = h.epoch s + 1 := by
  have root : l.root x = x := by
    have openX := ready
    simp [Loans.available] at openX
    simp [Loans.root,openX.1]
  obtain ⟨slot,k,old,ran,new,epoch,data,_⟩ := Borrow.restored wf ok entry compiled
    (by simp [typed])
  rw [root,bound] at old
  cases old
  rw [root] at new
  obtain ⟨owns,last,done,proj,safe⟩ := sound wf ok typed
  rw [ran] at done
  cases done
  rw [← proj] at owns
  have pass := send_iff.mpr ⟨ready,dest,⟨s,new⟩,vacant,rfl⟩
  obtain ⟨_,after,_,here,skip,emit,_⟩ := moved owns new pass
  obtain ⟨_,e,final,exec,gone,inc,_⟩ := release_once safe after here dest
  exact ⟨k,ran,data rfl,epoch,pass,skip,emit,e,final,exec,gone,inc.trans (by rw [epoch])⟩

end SHITalgebra.Owner.TransferExit
