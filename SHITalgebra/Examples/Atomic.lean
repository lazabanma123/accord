import SHITalgebra.Core.Borrow.Borrow
import SHITalgebra.Derived.Owner.NamePermutation

/-! 原子槽的串行规格。平台负责将一次交换线性化，E 只看交换前后的所有者。
一个实例，0 是共享句柄，1 是私有载荷。访问者的借用名与自己的临时所有者名分开。 -/
namespace SHITalgebra.Owner.AtomicExample

open Borrow (Loans)

private def handle : Name := 0
private def cell : Name := 1

-- 临时名由调用帧分配。公开句柄的借读权限不能用于普通写入。
private def canRead (l : Loans) (view : Name) : Bool :=
  match Borrow.authorize l (.read view) with
  | some (.read root) => root == handle
  | _ => false

private def exchange (l : Loans) (e : Env) (view localName : Name) : Option Env :=
  if canRead l view && (e handle).isSome && localName > cell &&
      l.available cell && l.available localName then
    some (transfer e cell localName)
  else none

-- 任意载荷，含双方都有值的情况。交换不触碰堆，也不增减清理义务。
private theorem exchange_spec {l : Loans} {e out : Env} {v x : Name} {t : Table}
    (ok : OwnOK e t) (step : exchange l e v x = some out) :
    OwnOK out t ∧ out cell = e x ∧ out x = e cell ∧
    ∀ y, y ≠ cell → y ≠ x → out y = e y := by
  unfold exchange at step
  split at step <;> cases step
  refine ⟨ok.transfer _ _, by simp [transfer,swap], ?_, ?_⟩
  · by_cases h : x = cell <;> simp [transfer,swap,h]
  · intro y a b
    simp [transfer,swap,a,b]

-- 对照原有 Move 语义。只比较线性化点前后，不能把这些 Move 分开交错执行。
private theorem exchange_moves {l : Loans} {e out : Env} {v x tmp : Name}
    (step : exchange l e v x = some out)
    (fresh : tmp ∉ [cell,x]) (vacant : e tmp = none) :
    NamePermutation.Via [tmp,cell,x] e out := by
  unfold exchange at step
  split at step <;> cases step
  cases src : e cell with
  | some s => exact NamePermutation.exchange fresh (by simp) (by simp) src vacant
  | none =>
    cases dst : e x with
    | some s =>
      have rev : transfer e cell x = transfer e x cell := by
        funext z
        simp only [transfer,swap]
        grind
      rw [rev]
      exact NamePermutation.exchange fresh (by simp) (by simp) dst vacant
    | none =>
      refine ⟨[], by simp, ?_⟩
      have same : transfer e cell x = e := by
        funext z
        simp only [transfer,swap]
        grind
      simp [lower,same]

-- 测试帧为两个借用名 2、3 各自保留 4、5。调用者不能指定另一方的守卫。
private def guardName (v : Name) : Name := v + 2

-- Mutex 只暴露作用域操作。临时名必须为空，解锁不能用别的值覆盖满槽。
private def acquire (l : Loans) (e : Env) (v : Name) : Option Env := do
  let g := guardName v
  guard ((e cell).isSome && (e g).isNone)
  exchange l e v g

private def release (l : Loans) (e : Env) (v : Name) : Option Env := do
  let g := guardName v
  guard ((e cell).isNone && (e g).isSome)
  exchange l e v g

private theorem lock_spec {l : Loans} {e held : Env} {v : Name} {s : Slot}
    (full : e cell = some s) (step : acquire l e v = some held) :
    held (guardName v) = some s ∧ held cell = none ∧
    (∀ w, acquire l held w = none) ∧ release l held v = some e := by
  simp [acquire,full,guard,Option.bind_eq_some_iff] at step
  obtain ⟨vacant,step⟩ := step
  have room : guardName v > cell := Nat.lt_of_le_of_lt (Nat.le_add_left 1 v) (Nat.lt_succ_self _)
  have ne := Nat.ne_of_gt room
  unfold exchange at step
  split at step <;> cases step
  rename_i ready
  have gone : transfer e cell (guardName v) cell = none := by simp [transfer,swap,vacant]
  have here : transfer e cell (guardName v) (guardName v) = some s := by simp [transfer,swap,ne,full]
  have same : transfer e cell (guardName v) handle = e handle := by
    have diff : handle ≠ guardName v := Nat.ne_of_lt (Nat.lt_trans Nat.zero_lt_one room)
    simp [transfer,swap,diff,show handle ≠ cell by decide]
  refine ⟨here,gone,by simp [acquire,guard,gone],?_⟩
  have back : transfer (transfer e cell (guardName v)) cell (guardName v) = e := by
    funext x
    simp [transfer,swap_twice]
  simp [release,here,gone,guard]
  simp only [exchange,same,ready,ite_true,back]

-- 回调只能读写载荷，无法取走守卫。Err 与 Ok 共用唯一归还点。
private def withLock (l : Loans) (e : Env) (h : Heap) (v : Name)
    (body : Nat → Nat × Except Nat Nat) : Option (Env × Heap × Except Nat Nat) := do
  let g := guardName v
  let held ← acquire l e v
  let (_,read) ← evalWith Heap.step held h [.read g]
  let (n,result) := body read.acc
  let (current,written) ← evalWith Heap.step held read [.write g n]
  let out ← release l current v
  return (out,written,result)

-- 只要载荷存活并成功取得锁，所有返回分支都交还同一槽，保留回调的修改。
private theorem scope_spec {l : Loans} {e held : Env} {h : Heap} {v : Name} {s : Slot} {n : Nat}
    (full : e cell = some s) (live : h.data s = some n)
    (step : acquire l e v = some held) (body : Nat → Nat × Except Nat Nat) :
    withLock l e h v body =
      some (e, {h with acc := n, data := put h.data s (some (body n).1)}, (body n).2) := by
  obtain ⟨here,_,_,back⟩ := lock_spec full step
  simp [withLock,step,evalWith,lower,resolve,here,execute,Heap.step,Heap.lookup,live,Heap.applyAt,back]

-- 空槽 CAS 的串行规格。exchange 只计算候选出口，不写堆。
-- 无权操作返回 none。合法竞争失败返回 false 并保留整张入口表。
private def tryPut (l : Loans) (e : Env) (v : Name) : Option (Bool × Env) := do
  let _ ← e (guardName v)
  let next ← exchange l e v (guardName v)
  if (e cell).isNone then return (true,next)
  else return (false,e)

private theorem tryPut_spec {l : Loans} {e out : Env} {v : Name} {t : Table} {won : Bool}
    (ok : OwnOK e t) (step : tryPut l e v = some (won,out)) :
    OwnOK out t ∧
    (won = true ↔ e cell = none) ∧
    (won = false → out = e) ∧
    (won = true → out cell = e (guardName v) ∧ out cell ≠ none ∧
      out (guardName v) = none ∧ ∀ y, y ≠ cell → y ≠ guardName v → out y = e y) := by
  cases src : e (guardName v) with
  | none => simp [tryPut,src] at step
  | some s =>
    cases candidate : exchange l e v (guardName v) with
    | none => simp [tryPut,src,candidate] at step
    | some next =>
      cases old : e cell with
      | none =>
        simp [tryPut,src,candidate,old] at step
        obtain ⟨rfl,rfl⟩ := step
        obtain ⟨valid,here,gone,rest⟩ := exchange_spec ok candidate
        simp [valid,old,here,src,gone]
        exact rest
      | some _ =>
        simp [tryPut,src,candidate,old] at step
        obtain ⟨rfl,rfl⟩ := step
        simp [ok,old]

-- 调用帧先提供空的接收名。合法空取仍须通过 exchange 的权限检查。
private def tryTake (l : Loans) (e : Env) (v : Name) : Option (Bool × Env) := do
  guard (e (guardName v)).isNone
  let out ← exchange l e v (guardName v)
  return ((e cell).isSome,out)

private theorem tryTake_spec {l : Loans} {e out : Env} {v : Name} {t : Table} {got : Bool}
    (ok : OwnOK e t) (step : tryTake l e v = some (got,out)) :
    OwnOK out t ∧ (got = true ↔ e cell ≠ none) ∧
    out cell = none ∧ out (guardName v) = e cell ∧
    (got = false → out = e) ∧ ∀ y, y ≠ cell → y ≠ guardName v → out y = e y := by
  simp [tryTake,guard,Option.bind_eq_some_iff] at step
  obtain ⟨vacant,exch,rfl⟩ := step
  obtain ⟨valid,here,gone,rest⟩ := exchange_spec ok exch
  refine ⟨valid,by cases e cell <;> simp,here.trans vacant,gone,?_,rest⟩
  intro miss
  have empty : e cell = none := by simpa using miss
  funext y
  by_cases a : y = cell
  · exact a ▸ (here.trans vacant).trans empty.symm
  by_cases b : y = guardName v
  · exact b ▸ (gone.trans empty).trans vacant.symm
  exact rest y a b

-- 两个生产者各有一份输入，两个消费者各有一个空的接收名。
-- 对照两个先后次序。两份数据刻意取相同值，检查按槽身份进行。
private def race (first second reader other : Name) : Option Bool := do
  let (e,h) ← Owner.run [.create handle 10 0,.create 4 11 7,.create 5 12 7]
  let a ← Borrow.enter {} e .shared handle 2
  let b ← Borrow.enter a e .shared handle 3
  let c ← Borrow.enter b e .shared handle 6
  let l ← Borrow.enter c e .shared handle 7
  guard ((tryTake b e reader).isNone)
  let (false,e) ← tryTake l e reader | none
  let frozen ← Borrow.enter l e .shared (guardName first) 10
  guard ((tryPut frozen e first).isNone && (tryPut a e 3).isNone)
  let some x := e (guardName first) | none
  let some y := e (guardName second) | none
  let (true,full) ← tryPut l e first | none
  guard ((tryPut l full first).isNone)
  let (false,busy) ← tryPut l full second | none
  guard (busy cell == some x && busy (guardName second) == some y)
  let (true,taken) ← tryTake l busy reader | none
  guard (taken (guardName reader) == some x)
  let (false,miss) ← tryTake l taken other | none
  guard (miss (guardName reader) == some x && miss (guardName other) == none)
  let (true,retry) ← tryPut l miss second | none
  guard ((tryTake l retry reader).isNone)
  let (true,last) ← tryTake l retry other | none
  guard (last (guardName other) == some y && last cell == none)
  guard ((Borrow.authorize l (.free handle)).isNone)
  -- 四个共享视图退出后才清理句柄。
  let close ← Borrow.authorize {} (.free handle)
  let (_,h) ← evalWith Heap.step last h [.free (guardName reader),.free (guardName other),close]
  return h.epoch 10 == 1 && h.epoch 11 == 1 && h.epoch 12 == 1

#guard race 2 3 6 7 == some true
#guard race 2 3 7 6 == some true
#guard race 3 2 6 7 == some true
#guard race 3 2 7 6 == some true

-- 满槽换满槽，以及交换时的失败条件。
private def swapDemo : Option Bool := do
  let (e,h) ← Owner.run [.create handle 10 0,.create cell 11 12,.create 4 12 42]
  let l ← Borrow.enter {} e .shared handle 2
  let frozen ← Borrow.enter l e .shared 4 5
  guard ((exchange frozen e 2 4).isNone && (exchange l e 3 4).isNone)
  guard ((exchange l e 2 0).isNone && (exchange l e 2 2).isNone)
  let out ← exchange l e 2 4
  let (_,last) ← evalWith Heap.step out h (cleanup out [4,cell,handle])
  return out cell == some 12 && out 4 == some 11 && out handle == some 10 &&
    last.epoch 11 == 1 && last.epoch 12 == 1

#guard swapDemo == some true

-- 两个读者。即使一方提前返回错误，另一方也能接管同一实例和最新值。
private def demo : Option Nat := do
  let (e,h) ← Owner.run [.create handle 10 0,.create cell 11 12]
  let a ← Borrow.enter {} e .shared handle 2
  let l ← Borrow.enter a e .shared 2 3
  guard ((Borrow.authorize l (.write 2 0)).isNone && (Borrow.authorize l (.free handle)).isNone)
  let held ← acquire l e 2
  guard ((acquire l held 3).isNone && (release l held 3).isNone)
  let back ← release l held 2
  guard ((release l back 2).isNone)
  let (e,h,.error 7) ← withLock l back h 2 (fun n => (n + 10,.error 7)) | none
  let (e,h,.ok n) ← withLock l e h 3 (fun n => (n + 20,.ok (n + 20))) | none
  guard (e cell == some 11 && h.data 11 == some n && e 4 == none && e 5 == none)
  let (_,last) ← evalWith Heap.step e h (cleanup e [4,5,cell,handle])
  guard (last.data 11 == none && last.epoch 11 == 1 && last.epoch 10 == 1)
  return n

#guard demo == some 42

end SHITalgebra.Owner.AtomicExample
