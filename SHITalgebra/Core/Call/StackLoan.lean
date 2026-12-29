import SHITalgebra.Core.Call.StackCall

/-! 调用者的词法借用表覆盖一次完整调用。先按源名检查权限，
再把两臂交给同一套整槽检查和清理。作用域已标出，局部名已消除遮蔽。 -/
namespace SHITalgebra.Owner.StackLoan
open Aggregate (Value leaves)
open ScopeStack (Path)
open Borrow (Loans)
open Structured (Code Observe)

-- 根相同不代表原名可以混用。被暂停的名字即使列为实参也不能获得权限。
def Ready (l : Loans) (arg : Value) (ret : Name) (shared excl : List Name) : Prop :=
  l.available ret = true ∧ (leaves arg).all l.available = true ∧
  (∀ x ∈ shared, (l.gate (l.root x)).allows (l.root x) x .shared = true) ∧
  (∀ x ∈ excl, (l.gate (l.root x)).allows (l.root x) x .excl = true)

instance (l : Loans) (arg : Value) (ret : Name) (shared excl : List Name) :
    Decidable (Ready l arg ret shared excl) := by
  unfold Ready
  infer_instance

def resolveOp (l : Loans) (keep : Env) (shared excl : List Name) (i : Instr) : Option Instr := do
  match i with
  | .read z => guard ((l.alias z).isNone && (keep z).isNone || (shared ++ excl).contains z)
  | .write z _ => guard ((l.alias z).isNone && (keep z).isNone || excl.contains z)
  | _ => pure ()
  Borrow.authorize l i

def lower (l : Loans) (keep : Env) (shared excl : List Name) : Path → Option Path
  | .enter body inner => do
    let ops ← body.mapM (resolveOp l keep shared excl)
    return .enter ops (← lower l keep shared excl inner)
  | .leave rest => return .leave (← lower l keep shared excl rest)
  | .branch a b => return .branch (← lower l keep shared excl a) (← lower l keep shared excl b)
  | .give z => if l.available z then some (.give z) else none

def link (l : Loans) (f : Frame []) (arg : Value) (ret : Name) (path : Path)
    (shared : List Name := []) (excl : List Name := []) : Option (Frame [] × Code) := do
  if Ready l arg ret shared excl then
    let p ← lower l (StackCall.retained f arg) shared excl path
    StackCall.link f arg ret p (shared.map l.root) (excl.map l.root)
  else none

variable {l inner : Loans} {f out : Frame []} {arg : Value} {ret x y r : Name}
  {path : Path} {shared excl : List Name} {code : Code} {ops : List Instr}
  {h : Heap} {d : Option Structured.Port}

theorem resolved (ok : link l f arg ret path shared excl = some (out,code)) :
    Ready l arg ret shared excl ∧ ∃ p,
      lower l (StackCall.retained f arg) shared excl path = some p ∧
      StackCall.link f arg ret p (shared.map l.root) (excl.map l.root) = some (out,code) := by
  unfold link at ok
  split at ok
  · exact ⟨by assumption,Option.bind_eq_some_iff.mp ok⟩
  · contradiction

theorem named_reader {keep : Env} {i : Instr} (alias : l.alias y ≠ none)
    (pass : resolveOp l keep shared excl (.read y) = some i) :
    y ∈ shared ++ excl ∧ (l.gate (l.root y)).allows (l.root y) y .shared = true ∧
    i = .read (l.root y) := by
  simp [resolveOp,guard,alias,Borrow.authorize] at pass
  split at pass
  · rename_i listed
    simp at pass
    exact ⟨List.mem_append.mpr listed,pass.1,pass.2.symm⟩
  · contradiction

theorem no_transfer (ok : link l f arg ret path shared excl = some (out,code))
    (held : l.available r = false) : r ∉ leaves arg ∧ r ≠ ret := by
  obtain ⟨⟨dst,src,_,_⟩,_⟩ := resolved ok
  constructor
  · intro mem
    have used := List.all_eq_true.mp src r mem
    simp [held] at used
  · rintro rfl
    simp [held] at dst

-- 共享门阻止所有指向该根的写权限，包括未在函数体使用的实参。
theorem frozen (ok : link l f arg ret path shared excl = some (out,code))
    (ice : (l.gate r).frozen = true) : r ∉ excl.map l.root := by
  intro mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  have can := (resolved ok).1.2.2.2 z hz
  cases g : l.gate (l.root z) <;> simp [g,Borrow.Gate.frozen,Borrow.Gate.allows] at ice can

-- 禁止写入本身，包括写入相同值。只比较前后内容无法排除这种指令。
theorem no_write (entered : Borrow.enter l f.env .shared x y = some inner)
    (ok : link inner f arg ret path shared excl = some (out,code))
    (seen : Observe code ops d) (n : Nat) : Instr.write (l.root x) n ∉ ops := by
  obtain ⟨⟨s,bound⟩,_⟩ := Borrow.enter_iff.mp entered
  obtain ⟨_,_,held,ice⟩ := Borrow.access_granted entered
  have outside := (no_transfer ok (r := l.root x) (by simp [Loans.available,held])).1
  obtain ⟨_,_,_,pass⟩ := resolved ok
  intro mem
  have p := StackCall.permitted pass seen mem (z := l.root x) (by simp [Call.names])
  simp [StackCall.retained,outside,bound,frozen ok ice] at p

theorem shared_prefix (wf : NoFuture h) (entry : project h = f.table)
    (entered : Borrow.enter l f.env .shared x y = some inner)
    (ok : link inner f arg ret path shared excl = some (out,code)) (seen : Observe code ops d) :
    ∃ e k s, evalWith Heap.step f.env h ops = some (e,k) ∧ f.env (l.root x) = some s ∧
      e (l.root x) = some s ∧ k.epoch s = h.epoch s ∧ k.data s = h.data s := by
  obtain ⟨⟨s,bound⟩,_⟩ := Borrow.enter_iff.mp entered
  obtain ⟨_,_,held,ice⟩ := Borrow.access_granted entered
  have outside := (no_transfer ok (r := l.root x) (by simp [Loans.available,held])).1
  obtain ⟨_,_,_,pass⟩ := resolved ok
  obtain ⟨e,k,run,_,_,pinned,_⟩ := StackCall.prefix_sound wf entry pass seen
  obtain ⟨same,age,data⟩ := pinned _ _ bound ((Call.reserved_iff bound).mpr outside)
  exact ⟨e,k,s,run,bound,same,age,data (frozen ok ice)⟩

-- 退回直接父层时，使用实际的出口环境。临时读者在父层没有绑定。
theorem resume (wf : NoFuture h) (entry : project h = f.table)
    (writer : (l.gate (l.root x)).allows (l.root x) x .excl = true)
    (entered : Borrow.enter l f.env .shared x y = some inner)
    (ok : link inner f arg ret path shared excl = some (out,code))
    (seen : Observe code ops (some .caller)) (n : Nat) :
    ∃ s k, f.env (l.root x) = some s ∧ out.env (l.root x) = some s ∧
      evalWith Heap.step f.env h ops = some (out.env,k) ∧
      k.epoch s = h.epoch s ∧ k.data s = h.data s ∧
      Borrow.compile l out.env (.atom (.read y)) = none ∧
      Borrow.compile l out.env (.atom (.write x n)) = some (out.env,[.write (l.root x) n]) ∧
      evalWith Heap.step f.env h (ops ++ [.write (l.root x) n]) =
        some (out.env,{k with data := put k.data s (some n)}) := by
  obtain ⟨e,k,s,run,bound,same,age,data⟩ := shared_prefix wf entry entered ok seen
  obtain ⟨_,_,_,pass⟩ := resolved ok
  obtain ⟨last,_,ran,_,_,res,_⟩ := StackCall.returned wf entry pass seen
  rw [ran] at run
  cases run
  obtain ⟨_,vacant,fresh,_,eq⟩ := Borrow.enter_iff.mp entered
  have inactive : inner.available y = false := by
    rw [← eq]
    simp [Loans.available,Loans.extend,put]
  have gone : out.env y = none := by
    cases live : out.env y with
    | none => rfl
    | some t =>
      rcases res.only y t live with dest | ⟨prior,_⟩
      · exact ((no_transfer ok inactive).2 dest).elim
      · simp [vacant] at prior
  have live := (f.owns.cover s).mpr ⟨_,bound⟩
  rw [← entry] at live
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  refine ⟨s,k,bound,same,ran,age,data,?_,?_,?_⟩
  · have root : l.root y = y := by simp [Loans.root,fresh]
    cases g : (l.gate y).allows y y .shared <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,gone]
  · simp [Borrow.compile,Borrow.authorize,writer,resolve,same]
  · rw [eval_append,ran]
    simp [evalWith,Owner.lower,resolve,same,execute,Heap.step,Heap.lookup,data,hv,Heap.applyAt]

end SHITalgebra.Owner.StackLoan
