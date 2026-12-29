import SHITalgebra.Core.Call.SharedCall
import SHITalgebra.Derived.Data.Replacement

/-! 直接写入要求独占目标与共享输入不相交。整体赋值先完成只读计算，
结束本次读取后才在临时作用域里交接。两种操作对目标身份的承诺不同。 -/
namespace SHITalgebra.Owner.MixedCall
open Borrow Nested SharedCall

variable {aliases : List Alias} {f : Frame aliases} {l : Loans} {v : Verified}
  {args : List Name} {view : View} {h : Heap} {dst : Name} {s n : Nat}

-- 输入之间不比较。按解析后的真实槽检查写入冲突，包含未被某条路径读取的参数。
def direct (v : Verified) (l : Loans) (f : Frame aliases) (dst : Name)
    (args : List Name) : Option (Slot × View) := do
  let s ← f.env (l.root dst)
  let view ← SharedCall.link v l f args
  if (l.gate (l.root dst)).allows (l.root dst) dst .excl = true ∧
      ∀ a ∈ args, NamedLoan.lookup l f.env f.table a ≠ some s
    then some (s,view) else none

theorem linked (ok : direct v l f dst args = some (s,view)) :
    f.env (l.root dst) = some s ∧ SharedCall.link v l f args = some view ∧
    (l.gate (l.root dst)).allows (l.root dst) dst .excl = true ∧
    ∀ a ∈ args, NamedLoan.lookup l f.env f.table a ≠ some s := by
  unfold direct at ok
  obtain ⟨r,bound,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ρ,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq
  · cases eq; exact ⟨bound,pass,by assumption⟩
  · contradiction

theorem overlap {a : Name} (mem : a ∈ args) (bound : f.env (l.root dst) = some s)
    (read : NamedLoan.lookup l f.env f.table a = some s) :
    direct v l f dst args = none := by
  cases ok : direct v l f dst args with
  | none => rfl
  | some pair =>
    obtain ⟨r,ρ⟩ := pair
    obtain ⟨same,_,_,apart⟩ := linked ok
    rw [bound] at same
    cases same
    exact (apart a mem read).elim

theorem apart (ok : direct v l f dst args = some (s,view)) :
    ∀ x ∈ v.params, view x ≠ some s := by
  obtain ⟨_,pass,_,disjoint⟩ := linked ok
  intro x mem eq
  obtain ⟨a,ha,r,bound,access⟩ := authorized pass x mem
  rw [eq] at bound
  cases bound
  exact disjoint a ha (NamedLoan.lookup_iff.mpr access)

-- 计算出错时，绝不执行交接步骤。保留读结果寄存器的变化。
abbrev Outcome := Env × Heap × Except Scalar.Fault Nat
abbrev Commit := Heap → Nat → Option (Env × Heap)

def run (v : Verified) (view : View) (f : Frame aliases) (h : Heap)
    (ss : List Schedule) (commit : Commit) : Option Outcome := do
  let (mid,result) ← invoke v view h ss
  match result with
  | .error fault => return (f.env,mid,.error fault)
  | .ok value =>
    let (env,last) ← commit mid value
    return (env,last,.ok value)

theorem failed {err : Scalar.Fault}
    (pass : SharedCall.link v l f args = some view) (entry : project h = f.table)
    (fault : evaluate view h v.body.result = .error err) (ss : List Schedule) (commit : Commit) :
    err = .overflow ∧ ∃ acc, run v view f h ss commit =
      some (f.env,{h with acc := acc},.error .overflow) := by
  obtain ⟨acc,ran,safe⟩ := SharedCall.returned pass entry ss
  cases err with
  | invalid => exact (safe fault).elim
  | overflow => exact ⟨rfl,acc,by simp [run,ran,fault]⟩

-- 真正的原位写入不改变任何绑定、世代或别名。
def write (f : Frame aliases) (s : Slot) : Commit := fun mid value => do
  let last ← mid.step (.use (.slot s) (.write value))
  return (f.env,last)

theorem written (ok : direct v l f dst args = some (s,view)) (entry : project h = f.table)
    (value : evaluate view h v.body.result = .ok n) (ss : List Schedule) :
    ∃ acc last, run v view f h ss (write f s) = some (f.env,last,.ok n) ∧
      last = {h with acc := acc, data := put h.data s (some n)} ∧
      project last = f.table ∧ (∀ x ∈ v.params, ∀ r, view x = some r → last.data r = h.data r) := by
  obtain ⟨bound,pass,_,_⟩ := linked ok
  obtain ⟨acc,ran,_⟩ := SharedCall.returned pass entry ss
  have live := (f.owns.cover s).mpr ⟨_,bound⟩
  rw [← entry] at live
  obtain ⟨old,data⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  refine ⟨acc,_,?_,rfl,?_,?_⟩
  · simp [run,ran,value,write,Heap.step,Heap.lookup,Heap.applyAt,data]
  · rw [← entry]
    apply (Table.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext r
    by_cases eq : r = s <;> simp [put,eq,data]
  · intro x mem r atX
    have ne : r ≠ s := by intro eq; subst r; exact apart ok x mem atX
    simp [put,ne]


-- 目标是独立的整槽所有者。active 列出还在保护中的槽，
-- 包括外部依赖。临时名必须空闲，临时槽必须未分配。
structure Site where
  names : Replacement.Site
  fresh : Slot
  active : List Slot := []

namespace Site

def Ready (a : Site) (l : Loans) (f : Frame aliases) (src : Slot) : Prop :=
  l.available a.names.target = true ∧ l.available a.names.newName = true ∧
  l.available a.names.oldName = true ∧ src ∉ a.active ∧ a.fresh ∉ a.active ∧
  f.table.live a.fresh = false ∧ f.env a.names.newName = none ∧
  f.env a.names.oldName = none ∧ a.names.oldName ≠ a.names.newName

instance (a : Site) (l : Loans) (f : Frame aliases) (src : Slot) : Decidable (a.Ready l f src) := by
  unfold Ready
  infer_instance

def assign (a : Site) (v : Verified) (l : Loans) (f : Frame aliases) (args : List Name) :
    Option (Slot × View) := do
  let src ← f.env a.names.target
  let view ← SharedCall.link v l f args
  if a.Ready l f src then some (src,view) else none

def replace (a : Site) (l : Loans) (f : Frame aliases) : Commit := fun mid n => do
  let code ← Replacement.emit a.names l a.active f.env f.table a.fresh n
  evalWith Heap.step f.env mid code

variable {a : Site}

theorem checked (ok : a.assign v l f args = some (s,view)) :
    f.env a.names.target = some s ∧ SharedCall.link v l f args = some view ∧ a.Ready l f s := by
  unfold assign at ok
  obtain ⟨r,bound,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ρ,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq
  · cases eq; exact ⟨bound,pass,by assumption⟩
  · contradiction

-- 仅以静态条件判定能否交接。成功时任何计算结果都可用于初始化新槽。
theorem emits (ok : a.assign v l f args = some (s,view)) (n : Nat) :
    Replacement.emit a.names l a.active f.env f.table a.fresh n =
      some [.create a.names.newName a.fresh n, .move a.names.target a.names.oldName,
            .move a.names.newName a.names.target, .free a.names.oldName] := by
  obtain ⟨bound,_,target,newGate,oldGate,srcOK,dstOK,fresh,newName,oldName,ne⟩ := checked ok
  have live := (f.owns.cover s).mpr ⟨_,bound⟩
  obtain ⟨code,emitted⟩ := Replacement.possible bound newName oldName ne live fresh n
  have shape := (Replacement.lowered bound emitted).2.2.1
  have same : Replacement.emit a.names l a.active f.env f.table a.fresh n =
      Replacement.emit a.names {} [] f.env f.table a.fresh n := by
    have empty : ∀ x, Loans.available {} x = true := fun _ => rfl
    simp [Replacement.emit,bound,target,newGate,oldGate,srcOK,dstOK,fresh,live,empty]
  rw [same,emitted,shape]
  rfl

theorem replaced (ok : a.assign v l f args = some (s,view))
    (wf : NoFuture h) (entry : project h = f.table)
    (value : evaluate view h v.body.result = .ok n) (ss : List Schedule) :
    ∃ last, run v view f h ss (a.replace l f) =
        some (put f.env a.names.target (some a.fresh),last,.ok n) ∧
      OwnOK (put f.env a.names.target (some a.fresh)) (project last) ∧ NoFuture last ∧
      last.data a.fresh = some n ∧ last.data s = none ∧ last.epoch s = h.epoch s + 1 ∧
      ∀ r, r ≠ s → r ≠ a.fresh → last.data r = h.data r ∧ last.epoch r = h.epoch r := by
  obtain ⟨bound,pass,_⟩ := checked ok
  obtain ⟨acc,ran,_⟩ := SharedCall.returned pass entry ss
  let mid := {h with acc := acc}
  have proj : project mid = f.table := entry
  have safe : NoFuture mid := wf
  have build := emits ok n
  rw [← proj] at build
  obtain ⟨_,done,rest⟩ := Replacement.sound safe (proj.symm ▸ f.owns) bound build
  refine ⟨Replacement.replaceHeap mid s a.fresh n,?_,rest⟩
  rw [proj] at build
  simp [mid] at done
  simp [run,ran,value,replace,build,done,mid]

end Site


-- 即使旧目标也出现在右侧，真正接收新值的临时槽也不会与任何读者重叠。
theorem fresh_apart {a : Site} (ok : a.assign v l f args = some (s,view)) :
    ∀ x ∈ v.params, view x ≠ some a.fresh := by
  obtain ⟨_,pass,_,_,_,_,_,fresh,_⟩ := Site.checked ok
  intro x mem eq
  obtain ⟨_,_,r,bound,_,_,live⟩ := authorized pass x mem
  rw [eq] at bound
  cases bound
  simp [fresh] at live

-- 两种语义均由调用点明确选择。直接调用检查失败时没有替换回退。
inductive Target where
  | into (dst : Name)
  | assign (site : Site)

def prepare (t : Target) (v : Verified) (l : Loans) (f : Frame aliases)
    (args : List Name) : Option (View × Commit) := do
  match t with
  | .into dst =>
    let (slot,ρ) ← direct v l f dst args
    return (ρ,write f slot)
  | .assign a =>
    let (_,ρ) ← a.assign v l f args
    return (ρ,a.replace l f)

def invokeAt (t : Target) (v : Verified) (l : Loans) (f : Frame aliases)
    (args : List Name) (h : Heap) (ss : List Schedule) : Option Outcome := do
  let (ρ,commit) ← prepare t v l f args
  run v ρ f h ss commit

theorem rejects_overlap {a : Name} (mem : a ∈ args) (bound : f.env (l.root dst) = some s)
    (read : NamedLoan.lookup l f.env f.table a = some s) :
    prepare (.into dst) v l f args = none := by
  simp [prepare,overlap mem bound read]

theorem prepared {t : Target} {commit : Commit}
    (ok : prepare t v l f args = some (view,commit)) :
    SharedCall.link v l f args = some view := by
  cases t with
  | into dst =>
    obtain ⟨⟨_,_⟩,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact (linked pass).2.1
  | assign a =>
    obtain ⟨⟨_,_⟩,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact (Site.checked pass).2.1

theorem unchanged_on_error {t : Target} {commit : Commit}
    (ok : prepare t v l f args = some (view,commit)) (entry : project h = f.table)
    (fault : evaluate view h v.body.result = .error .overflow) (ss : List Schedule) :
    ∃ acc, invokeAt t v l f args h ss = some (f.env,{h with acc := acc},.error .overflow) := by
  obtain ⟨acc,ran⟩ := (failed (prepared ok) entry fault ss commit).2
  exact ⟨acc,by simp [invokeAt,ok,ran]⟩


-- 检查通过后，完整调用既不会因资源操作失败而卡住，也不会产生无主槽。
theorem sound {t : Target} {commit : Commit} (wf : NoFuture h) (entry : project h = f.table)
    (ok : prepare t v l f args = some (view,commit)) (ss : List Schedule) :
    ∃ e last, invokeAt t v l f args h ss = some (e,last,evaluate view h v.body.result) ∧
      OwnOK e (project last) ∧ NoFuture last := by
  cases value : evaluate view h v.body.result with
  | error err =>
    obtain ⟨rfl,acc,ran⟩ := failed (prepared ok) entry value ss commit
    exact ⟨f.env,{h with acc := acc},by simp [invokeAt,ok,ran],
      (show OwnOK f.env (project h) from entry.symm ▸ f.owns),wf⟩
  | ok n =>
    cases t with
    | into dst =>
      obtain ⟨⟨s,ρ⟩,checked,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨acc,last,ran,shape,proj,_⟩ := written checked entry value ss
      refine ⟨f.env,last,?_,proj.symm ▸ f.owns,?_⟩
      · simp [invokeAt,prepare,checked,ran]
      · intro a r g found
        rw [shape] at found ⊢
        exact wf a r g found
    | assign a =>
      obtain ⟨⟨s,ρ⟩,checked,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨last,ran,owns,safe,_⟩ := Site.replaced checked wf entry value ss
      exact ⟨_,_,by simpa [invokeAt,prepare,checked] using ran,owns,safe⟩

end SHITalgebra.Owner.MixedCall
