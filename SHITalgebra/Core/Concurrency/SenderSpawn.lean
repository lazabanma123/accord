import SHITalgebra.Core.Concurrency.Senders

/-! 从已有发送权限派生另一份。名字与权限槽分开，整步已同步。
调用者提供候选槽号。创建仍由原有的 create 检查空名和空槽。 -/
namespace SHITalgebra.Owner.Senders

variable {q x y : Name} {s r : Slot} {b c d : State q}

private def remember (slots : List Slot) (s : Slot) :=
  if s ∈ slots then slots else s :: slots

-- 不读 sendClosed。对合法表，关闭后根本没有可出示的源权限。
def spawn (b : State q) (x y : Name) (s : Slot) : Option (State q) :=
  if b.box.destroyed then none else do
    let _ ← b.grants.env x
    let (env,heap) ← evalWith Heap.step b.grants.env b.grants.heap [.create y s 0]
    return ⟨⟨remember b.grants.issued s,env,heap⟩,b.box⟩

theorem spawn_iff : (∃ c, spawn b x y s = some c) ↔
    b.box.destroyed = false ∧ (∃ r, b.grants.env x = some r) ∧
      b.grants.env y = none ∧ b.grants.heap.data s = none := by
  cases dead : b.box.destroyed <;> cases src : b.grants.env x <;>
    cases dst : b.grants.env y <;> cases slot : b.grants.heap.data s <;>
    simp [spawn,dead,src,evalWith,lower,resolve,dst,execute,Heap.step,slot]

theorem spawned (ok : b.Valid) (src : b.grants.env x = some r) (h : spawn b x y s = some c) :
    c.Valid ∧ c.box = b.box ∧ c.grants.env x = some r ∧ c.grants.env y = some s ∧
    r ≠ s ∧ c.grants.heap.epoch = b.grants.heap.epoch ∧
    (∀ z, z ≠ y → c.grants.env z = b.grants.env z) ∧
    (∀ t, t ≠ s → c.grants.heap.data t = b.grants.heap.data t) := by
  obtain ⟨live,_,vacant,free⟩ := spawn_iff.mp ⟨c,h⟩
  have ne : x ≠ y := by rintro rfl; simp [src] at vacant
  have diff : r ≠ s := by
    have held := (ok.1.owns.cover r).mpr ⟨x,src⟩
    rintro rfl
    simp [project,free] at held
  let g := b.grants
  let e := put g.env y (some s)
  let t := {project g.heap with live := put (project g.heap).live s true}
  have checked : evalWith Table.step g.env (project g.heap) [.create y s 0] = some (e,t) := by
    simp [evalWith,lower,resolve,g,vacant,execute,Table.step,project,free,e,t]
  obtain ⟨owns,k,ran,proj,wf⟩ := sound ok.1.wf ok.1.owns checked
  rw [← proj] at owns
  change evalWith Heap.step b.grants.env b.grants.heap [.create y s 0] = _ at ran
  simp [spawn,live,src,ran] at h
  subst c
  have shape : k = {g.heap with data := put g.heap.data s (some 0)} := by
    simp [evalWith,lower,resolve,vacant,execute,Heap.step,free] at ran
    exact ran.2.symm
  let next : Grants := ⟨remember g.issued s,e,k⟩
  have valid : next.Valid := by
    refine ⟨wf,owns,?_⟩
    intro z a bound
    by_cases same : z = y
    · have eq : s = a := by simpa [next,e,put,same] using bound
      subst a
      simp [next,remember]
      split
      · assumption
      · exact List.mem_cons_self
    · have old := ok.1.covers z a (by simpa [next,e,put,same,g] using bound)
      simp [next,remember,g]
      split <;> simp [old]
  have here : next.env y = some s := by simp [next,e,put]
  have before := (active_iff ok.1).mpr ⟨x,r,src⟩
  have after := (active_iff valid).mpr ⟨y,s,here⟩
  have flag : b.box.sendClosed = !next.active := by rw [ok.2,before,after]
  refine ⟨⟨valid,flag⟩,rfl,?_,here,diff,?_,?_,?_⟩
  · simp [e,g,put,ne,src]
  · rw [shape]
  · intro z other
    simp [e,g,put,other]
  · intro a other
    simp [shape,g,put,other]

-- 归还最后一份后，不依赖某个具体的旧名字，也不依赖候选槽是否被复用。
theorem closed_empty (ok : b.Valid) (closed : b.box.sendClosed = true) (x : Name) :
    b.grants.env x = none := by
  cases held : b.grants.env x with
  | none => rfl
  | some r =>
    have active := (active_iff ok.1).mpr ⟨x,r,held⟩
    simp [ok.2,active] at closed

theorem cannot_spawn (ok : b.Valid) (closed : b.box.sendClosed = true) (x y : Name) (s : Slot) :
    spawn b x y s = none := by
  simp [spawn,closed_empty ok closed x]

-- 先派生再退出。子权限没有对原持有者作用域的依赖。
theorem parent_exit (ok : b.Valid) (h : spawn b x y s = some c) :
    ∃ d, leave c [x] = some d ∧ d.Valid ∧ d.grants.env x = none ∧
      d.grants.env y = some s ∧ d.box = b.box ∧ d.box.sendClosed = false := by
  obtain ⟨_,⟨r,src⟩,vacant,_⟩ := spawn_iff.mp ⟨c,h⟩
  have ne : y ≠ x := by rintro rfl; simp [src] at vacant
  obtain ⟨valid,unchanged,_,here,_⟩ := spawned ok src h
  obtain ⟨d,ran,after,spec,box,_⟩ := scope valid [x]
  have kept : d.grants.env y = some s := by simp [spec.names,ne,here]
  have on := (active_iff after.1).mpr ⟨y,s,kept⟩
  exact ⟨d,ran,after,by simp [spec.names],kept,by simp [box,on,unchanged],by simp [after.2,on]⟩

-- 从任意合法状态出发，按同步顺序组合发送者一侧的操作。失败且未改状态可原地停留。
inductive Step : State q → State q → Prop where
  | create {b c : State q} {x y : Name} {s : Slot} (h : spawn b x y s = some c) : Step b c
  | transfer {b c : State q} {x y : Name} (h : move b x y = some c) : Step b c
  | offer {b c : State q} {x y : Name} {l : Borrow.Loans}
      (h : trySend b l x y = (true,c)) : Step b c
  | exit {b c : State q} {xs : List Name} (h : leave b xs = some c) : Step b c

theorem step_valid (ok : b.Valid) (step : Step b c) :
    c.Valid ∧ (b.box.sendClosed = true → c.box.sendClosed = true) := by
  cases step with
  | create h =>
    obtain ⟨_,⟨_,src⟩,_⟩ := spawn_iff.mp ⟨_,h⟩
    obtain ⟨valid,box,_⟩ := spawned ok src h
    exact ⟨valid,by rw [box]; exact id⟩
  | transfer h =>
    obtain ⟨_,pass,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,⟨_,src⟩,_⟩ := TransferExit.send_iff.mp pass
    obtain ⟨valid,box,_⟩ := moved ok src h
    exact ⟨valid,by rw [box]; exact id⟩
  | offer h =>
    obtain ⟨valid,same,_⟩ := sent ok h
    exact ⟨valid,by rw [ok.2,valid.2,same]; exact id⟩
  | @exit xs h =>
    obtain ⟨d,ran,valid,_,box,_⟩ := scope ok xs
    rw [h] at ran
    cases ran
    exact ⟨valid,by intro off; rw [box]; split <;> simp [Mailbox.closeSend,off]⟩

inductive Reach (b : State q) : State q → Prop where
  | refl : Reach b b
  | next {c d : State q} (prior : Reach b c) (step : Step c d) : Reach b d

theorem stable (ok : b.Valid) (path : Reach b c) :
    c.Valid ∧ (b.box.sendClosed = true → c.box.sendClosed = true) := by
  induction path with
  | refl => exact ⟨ok,id⟩
  | next _ step ih =>
    obtain ⟨valid,keep⟩ := step_valid ih.1 step
    exact ⟨valid,keep ∘ ih.2⟩

theorem no_reopen (ok : b.Valid) (closed : b.box.sendClosed = true) (path : Reach b c)
    (x y : Name) (s : Slot) (l : Borrow.Loans) :
    c.box.sendClosed = true ∧ spawn c x y s = none ∧ trySend c l x y = (false,c) := by
  obtain ⟨valid,keep⟩ := stable ok path
  have off := keep closed
  exact ⟨off,cannot_spawn valid off x y s,denied (closed_empty valid off x) l y⟩

end SHITalgebra.Owner.Senders
