import SHITalgebra.Core.Control.Return

/-! 按实例核对入口、创建、普通交还、返回值和释放。世代只出现在参考堆，
检查器无需保存执行历史。-/
namespace SHITalgebra.Owner.ReturnBalance
open Return

-- 已释放的世代是 [0, epoch)，当前有值时还创建过第 epoch 代。
def births (h : Heap) (s : Slot) : Nat := h.epoch s + (h.data s).isSome.toNat

def mark (lo hi g : Nat) : Nat := if lo ≤ g ∧ g < hi then 1 else 0
def live (h : Heap) (s : Slot) (g : Nat) := mark (h.epoch s) (births h s) g
def created (h k : Heap) (s : Slot) (g : Nat) := mark (births h s) (births k s) g
def freed (h k : Heap) (s : Slot) (g : Nat) := mark (h.epoch s) (k.epoch s) g

-- 普通出口不再计入已经交给 ret 的实例。
def returned (t : Slot × Nat) (s : Slot) (g : Nat) := if (s,g) = t then 1 else 0
def other (k : Heap) (t : Slot × Nat) (s : Slot) (g : Nat) :=
  if (s,g) = t then 0 else live k s g

structure Advances (h k : Heap) : Prop where
  epoch : ∀ s, h.epoch s ≤ k.epoch s
  birth : ∀ s, births h s ≤ births k s

variable {h m k : Heap} {op : Op} {ops : List Op} {s g : Nat} {t : Slot × Nat}
  {e env : Env} {src ret : Name}

theorem Advances.trans (a : Advances h m) (b : Advances m k) : Advances h k :=
  ⟨fun i => Nat.le_trans (a.epoch i) (b.epoch i),
   fun i => Nat.le_trans (a.birth i) (b.birth i)⟩

theorem step (run : Heap.step h op = some k) : Advances h k := by
  cases op with
  | create i n =>
    cases hit : h.data i with
    | some v => simp [Heap.step,hit] at run
    | none =>
      simp [Heap.step,hit] at run
      subst k
      refine ⟨fun _ => Nat.le_refl _,fun j => ?_⟩
      by_cases eq : j = i <;> simp [births,put,eq,hit]
  | use p a =>
    obtain ⟨i,_,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨v,hit,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    cases a <;> constructor <;> intro j <;> by_cases eq : j = i <;>
      simp [Heap.applyAt,births,put,eq,hit]

theorem execution (run : execute Heap.step h ops = some k) : Advances h k := by
  induction ops generalizing h with
  | nil => cases run; exact ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons op ops ih =>
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp run
    exact (step first).trans (ih rest)

theorem segment {code : List Instr} (run : evalWith Heap.step env h code = some (e,k)) :
    Advances h k := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,ran,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact execution ran

private theorem add (x y z j : Nat) (xy : x ≤ y) (yz : y ≤ z) :
    mark x z j = mark x y j + mark y z j := by
  unfold mark
  repeat' split
  all_goals omega

-- 串接时只相加创建与释放。中间存活的同一实例无需再次创建。
theorem split (a : Advances h m) (b : Advances m k) (i j : Nat) :
    created h k i j = created h m i j + created m k i j ∧
    freed h k i j = freed h m i j + freed m k i j := by
  exact ⟨add _ _ _ j (a.birth i) (b.birth i),add _ _ _ j (a.epoch i) (b.epoch i)⟩

theorem live_iff : live k s g = 1 ↔ k.epoch s = g ∧ (k.data s).isSome = true := by
  cases eq : k.data s <;> simp [live,mark,births,eq] <;> omega

-- 普通交还对应实际存在的非返回所有者。唯一性来自 OwnOK。
theorem other_iff (ok : OwnOK e (project k)) (dst : e ret = some t.1)
    (gen : k.epoch t.1 = t.2) :
    other k t s g = 1 ↔ k.epoch s = g ∧ ∃ x, x ≠ ret ∧ e x = some s := by
  constructor
  · intro hit
    unfold other at hit
    split at hit
    · contradiction
    next diff =>
      obtain ⟨age,alive⟩ := live_iff.mp hit
      obtain ⟨x,bound⟩ := (ok.cover s).mp alive
      refine ⟨age,x,?_,bound⟩
      rintro rfl
      have eq := Option.some.inj (bound.symm.trans dst)
      exact diff (Prod.ext eq (age.symm.trans (eq ▸ gen)))
  · rintro ⟨age,x,ne,bound⟩
    have diff : (s,g) ≠ t := by
      intro eq
      have same : s = t.1 := congrArg Prod.fst eq
      exact ne (ok.unique bound (same.symm ▸ dst))
    rw [other,ite_eq_right diff]
    exact live_iff.mpr ⟨age,(ok.cover s).mpr ⟨x,bound⟩⟩

def Balanced (h k : Heap) (t : Slot × Nat) : Prop :=
  ∀ i j, live h i j + created h k i j =
    other k t i j + returned t i j + freed h k i j ∧
    live h i j + created h k i j ≤ 1

theorem balance (a : Advances h k) (out : live k t.1 t.2 = 1) : Balanced h k t := by
  intro i j
  have disjoint : other k t i j + returned t i j = live k i j := by
    by_cases eq : (i,j) = t
    · subst t; simpa [other,returned] using out.symm
    · simp [other,returned,eq]
  rw [disjoint]
  have old := a.epoch i
  have new := a.birth i
  have hle : h.epoch i ≤ births h i := Nat.le_add_right _ _
  have kle : k.epoch i ≤ births k i := Nat.le_add_right _ _
  unfold live created freed
  rw [← add _ _ _ j hle new, Nat.add_comm (mark (k.epoch i) (births k i) j),
    ← add _ _ _ j old kle]
  exact ⟨rfl,by unfold mark; split <;> decide⟩

-- h 是选定的入口，m 是求出返回值后的堆。src 可来自入口，也可来自本段创建。
theorem via_balance {outer : List Name} {hops : List Hop}
    (pre : Advances h m) (wf : NoFuture m) (ok : OwnOK env (project m))
    (bound : env src = some s) (fresh : env ret = none)
    (outside : ret ∉ localsOf outer hops) (distinct : (hops.map Hop.tmp).Nodup)
    (temps : ∀ hop ∈ hops, env hop.tmp = none ∧ hop.tmp ≠ ret ∧ hop.tmp ∉ hop.locals) :
    ∃ e ops k, via env src ret outer hops = some (e,ops) ∧
      execute Table.step (project m) ops = some (project k) ∧ execute Heap.step m ops = some k ∧
      e ret = some s ∧ k.epoch s = m.epoch s ∧ k.data s = m.data s ∧
      OwnOK e (project k) ∧ NoFuture k ∧ Balanced h k (s,m.epoch s) := by
  rw [collapse bound fresh outside distinct temps]
  obtain ⟨e,ops,k,lowered,typed,ran,dst,_,value,age,_,owns,safe⟩ :=
    stage_sound wf ok bound fresh outside
  exact ⟨e,ops,k,lowered,typed,ran,dst,age,value,owns,safe,
    balance (pre.trans (execution ran)) (live_iff.mpr ⟨age,(owns.cover s).mpr ⟨ret,dst⟩⟩)⟩

-- 同一个存活实例经过中间交接，没有新的创建或释放事件。
theorem relay (before : live h s g = 1) (after : live k s g = 1) :
    created h k s g = 0 ∧ freed h k s g = 0 := by
  obtain ⟨old,left⟩ := live_iff.mp before
  obtain ⟨new,right⟩ := live_iff.mp after
  simp [created,freed,mark,births,old,new,left,right]

-- 由入口和检查器接受的实际指令段推出守恒，无需调用方另证世代关系。
theorem checked {body : List Instr} {tab : Table} {outer : List Name} {hops : List Hop}
    (wf : NoFuture h) (ok : OwnOK env (project h))
    (pass : evalWith Table.step env (project h) body = some (e,tab))
    (bound : e src = some s) (fresh : e ret = none)
    (outside : ret ∉ localsOf outer hops) (distinct : (hops.map Hop.tmp).Nodup)
    (temps : ∀ hop ∈ hops, e hop.tmp = none ∧ hop.tmp ≠ ret ∧ hop.tmp ∉ hop.locals) :
    ∃ m dst ops k, evalWith Heap.step env h body = some (e,m) ∧
      via e src ret outer hops = some (dst,ops) ∧
      execute Table.step tab ops = some (project k) ∧ execute Heap.step m ops = some k ∧
      dst ret = some s ∧ k.epoch s = m.epoch s ∧ k.data s = m.data s ∧
      OwnOK dst (project k) ∧ NoFuture k ∧ Balanced h k (s,m.epoch s) := by
  obtain ⟨owns,m,ran,rfl,safe⟩ := Owner.sound wf ok pass
  obtain ⟨dst,ops,k,result⟩ := via_balance (segment ran) safe owns bound fresh outside distinct temps
  exact ⟨m,dst,ops,k,ran,result⟩

end SHITalgebra.Owner.ReturnBalance

namespace SHITalgebra.Owner

-- 完整退出仍可取得原来的参考堆见证。逐实例配平只在结论中观察。
abbrev ClosedRun (xs : List Instr) : Prop :=
  ∃ h, run xs = some (empty,h) ∧ NoFuture h ∧ (∀ s, h.data s = none) ∧
    ∀ s gen, ReturnBalance.created {} h s gen = ReturnBalance.freed {} h s gen

theorem closedRun_iff {xs : List Instr} :
    ClosedRun xs ↔ ∃ h, run xs = some (empty,h) := by
  constructor
  · rintro ⟨h,ran,_⟩
    exact ⟨h,ran⟩
  · rintro ⟨h,ran⟩
    obtain ⟨e,k,hit,owns,wf⟩ := safeRun_iff.mpr (Option.isSome_iff_exists.mpr ⟨_,ran⟩)
    rw [ran] at hit
    cases hit
    have cleared : ∀ s, h.data s = none := fun s => by simpa [project,empty] using owns.cover s
    refine ⟨h,ran,wf,cleared,fun s gen => ?_⟩
    simp [ReturnBalance.created,ReturnBalance.freed,ReturnBalance.births,cleared]

end SHITalgebra.Owner
