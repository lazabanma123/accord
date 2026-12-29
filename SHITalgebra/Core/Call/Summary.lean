import SHITalgebra.Core.Call.Call

/-! 对固定的形参名和槽位布局，只检查一次函数体。在任意相容的无别名入口上，
可以直接用摘要更新出口。范围表包括编译器分配的临时名和临时槽。 -/
namespace SHITalgebra.Owner.Summary
open Nested

structure Layout where
  names : List Name
  slots : List Slot

namespace Layout

variable (w : Layout)

def allows (i : Instr) : Bool :=
  (Call.names i).all w.names.contains && match i with
  | .create _ s _ => w.slots.contains s
  | _ => true

def Fits (e : Env) : Prop :=
  ∀ x ∈ w.names, ∀ s, e x = some s → s ∈ w.slots

def fits (e : Env) : Bool :=
  w.names.all fun x => (e x).all w.slots.contains

theorem fits_sound {e : Env} (ok : w.fits e = true) : w.Fits e := by
  intro x hx s atX
  have one := List.all_eq_true.mp ok x hx
  simpa [atX] using one

-- 把样板中的局部状态嵌入调用者。范围外始终沿用调用者的状态。
def env (c : Frame []) (e : Env) : Env :=
  fun x => if x ∈ w.names then e x else c.env x

def table (c : Frame []) (t : Table) : Table :=
  { live := fun s => if s ∈ w.slots then t.live s else c.table.live s,
    refs := t.refs }

variable {w} {x y : Name} {s : Slot} {e : Env} {t : Table} {c : Frame []}

private theorem update (hx : x ∈ w.names) (v : Option Slot) :
    put (w.env c e) x v = w.env c (put e x v) := by
  funext z
  by_cases eq : z = x <;> simp [put,env,eq,hx]

private theorem relocate (hx : x ∈ w.names) (hy : y ∈ w.names) :
    transfer (w.env c e) x y = w.env c (transfer e x y) := by
  funext z
  by_cases zx : z = x
  · simp [env,transfer,swap,zx,hx,hy]
  by_cases zy : z = y
  · subst z; simp [env,transfer,swap,zx,hx,hy]
  simp [env,transfer,swap,zx,zy]

private theorem changeLive (hs : s ∈ w.slots) (v : Bool) :
    put (w.table c t).live s v = (w.table c {t with live := put t.live s v}).live := by
  funext z
  by_cases eq : z = s <;> simp [put,table,eq,hs]

private theorem fits_put (fit : w.Fits e) {v : Option Slot}
    (valid : ∀ s, v = some s → s ∈ w.slots) : w.Fits (put e x v) := by
  intro z hz r hr
  by_cases eq : z = x
  · exact valid r (by simpa [put,eq] using hr)
  exact fit z hz r (by simpa [put,eq] using hr)

private theorem fits_move (fit : w.Fits e) (hx : x ∈ w.names) (hy : y ∈ w.names) :
    w.Fits (transfer e x y) := by
  intro z hz
  apply fit (swap x y z)
  unfold swap
  split <;> first | assumption | split <;> assumption


private theorem lift_one {i : Instr} {e' : Env} {t' : Table}
    (fit : w.Fits e) (permit : w.allows i = true)
    (ran : evalWith Table.step e t [i] = some (e',t')) :
    w.Fits e' ∧ evalWith Table.step (w.env c e) (w.table c t) [i] =
      some (w.env c e',w.table c t') := by
  cases i with
  | create x s n =>
    simp [allows,Call.names,touched] at permit
    obtain ⟨hx,hs⟩ := permit
    cases ex : e x <;> cases live : t.live s <;>
      simp [evalWith,lower,resolve,ex,execute,Table.step,live] at ran
    obtain ⟨rfl,rfl⟩ := ran
    refine ⟨fits_put fit (by intro r eq; cases eq; exact hs),?_⟩
    have ex' : w.env c e x = none := by simp [env,hx,ex]
    have live' : (w.table c t).live s = false := by simp [table,hs,live]
    simp [evalWith,lower,resolve,ex',execute,Table.step,live',update hx,changeLive hs]
    <;> rfl
  | move x y =>
    simp [allows,Call.names,touched] at permit
    obtain ⟨hx,hy⟩ := permit
    cases ex : e x <;> cases ey : e y <;> simp [evalWith,lower,resolve,ex,ey,execute] at ran
    obtain ⟨rfl,rfl⟩ := ran
    refine ⟨fits_move fit hx hy,?_⟩
    rw [← relocate hx hy]
    exact move_unchanged _ _ (by simpa [env,hx] using ex) (by simp [env,hy,ey])
  | read x | write x _ | free x =>
    simp [allows,Call.names,touched] at permit
    cases ex : e x with
    | none => simp [evalWith,lower,resolve,ex] at ran
    | some s =>
      have hs := fit x permit s ex
      cases live : t.live s <;>
        simp [evalWith,lower,resolve,ex,execute,Table.step,Table.lookup,live] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have ex' : w.env c e x = some s := by simp [env,permit,ex]
      have live' : (w.table c t).live s = true := by simp [table,hs,live]
      constructor
      · first | exact fit | exact fits_put fit (by simp)
      · simp [evalWith,lower,resolve,ex',execute,Table.step,Table.lookup,live',Table.applyAt]
        <;> rw [update permit,changeLive hs]
        <;> exact ⟨rfl,rfl⟩

theorem lift_path {code : List Instr} {e' : Env} {t' : Table}
    (fit : w.Fits e) (permit : code.all w.allows = true)
    (ran : evalWith Table.step e t code = some (e',t')) :
    evalWith Table.step (w.env c e) (w.table c t) code = some (w.env c e',w.table c t') := by
  induction code generalizing e t with
  | nil =>
    simp [evalWith,lower,execute] at ran
    obtain ⟨rfl,rfl⟩ := ran
    rfl
  | cons i rest ih =>
    rw [← List.singleton_append,eval_append] at ran ⊢
    obtain ⟨⟨mid,u⟩,head,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨one,later⟩ := Bool.and_eq_true_iff.mp permit
    obtain ⟨valid,step⟩ := lift_one (c := c) fit one head
    rw [step]
    exact ih valid later tail

end Layout

structure Contract where
  layout : Layout
  arg : Aggregate.Value
  input : Frame []
  output : Frame []

-- 定义处。用只含形参的入口即可。检查布局也覆盖生成的清理和所有出口。
def compile (w : Layout) (arg : Aggregate.Value) (f : Frame []) (p : Program) :
    Option (Contract × Plan) := do
  let (k,body) ← Call.check f ⟨.plain,arg,[]⟩ p
  if w.fits f.env && Call.inspect w.allows body then some (⟨w,arg,f,k⟩,body) else none

def Contract.matchesEntry (q : Contract) (c : Frame []) : Bool :=
  q.layout.names.all (fun z => c.env z == q.input.env z) &&
  q.layout.slots.all (fun s => c.table.live s == q.input.table.live s)

-- 调用点。只接收契约和调用者的信息，签名中没有函数体或执行计划。
def link (q : Contract) (c : Frame []) (keep : Aggregate.Value) (links : Bundle.Links) :
    Option (Env × Table) :=
  if q.matchesEntry c = true ∧ Call.Separate c ⟨keep,q.arg,links⟩ then
    some (q.layout.env c q.output.env,q.layout.table c q.output.table)
  else none

variable {q : Contract} {c f : Frame []} {keep arg : Aggregate.Value} {links : Bundle.Links}
  {w : Layout} {p : Program} {plan : Plan} {e : Env} {t : Table}

theorem compiled (ok : compile w arg f p = some (q,plan)) :
    Call.check q.input ⟨.plain,q.arg,[]⟩ p = some (q.output,plan) ∧
    q.layout.Fits q.input.env ∧ Call.inspect q.layout.allows plan = true := by
  unfold compile at ok
  obtain ⟨⟨k,body⟩,run,rest⟩ := Option.bind_eq_some_iff.mp ok
  change (if w.fits f.env && Call.inspect w.allows body then
    some (⟨w,arg,f,k⟩,body) else none) = some (q,plan) at rest
  split at rest
  · rename_i good
    cases rest
    exact ⟨run,w.fits_sound (Bool.and_eq_true_iff.mp good).1,
      (Bool.and_eq_true_iff.mp good).2⟩
  · contradiction

theorem linked (ok : link q c keep links = some (e,t)) :
    Call.Separate c ⟨keep,q.arg,links⟩ ∧
    q.layout.env c q.input.env = c.env ∧ q.layout.table c q.input.table = c.table ∧
    q.layout.env c q.output.env = e ∧ q.layout.table c q.output.table = t := by
  unfold link at ok
  split at ok
  · rename_i cond
    cases ok
    obtain ⟨same,sep⟩ := cond
    obtain ⟨names,slots⟩ := Bool.and_eq_true_iff.mp same
    refine ⟨sep,?_,?_,rfl,rfl⟩
    · funext z
      by_cases hz : z ∈ q.layout.names
      · simpa [Layout.env,hz] using (eq_of_beq (List.all_eq_true.mp names z hz)).symm
      · simp [Layout.env,hz]
    · apply (Table.mk.injEq ..).mpr
      constructor
      · funext s
        by_cases hs : s ∈ q.layout.slots
        · simpa [Layout.table,hs] using (eq_of_beq (List.all_eq_true.mp slots s hs)).symm
        · simp [hs]
      · funext a
        exact (q.input.covers a (by simp)).trans (c.covers a (by simp)).symm
  · contradiction

theorem path_checked (built : compile w arg f p = some (q,plan))
    (site : link q c keep links = some (e,t)) (cs : Schedule) :
    evalWith Table.step c.env c.table (Nested.run plan [cs]).code = some (e,t) := by
  obtain ⟨pass,fit,inspected⟩ := compiled built
  obtain ⟨_,ie,it,oe,ot⟩ := linked site
  have typed := Frame.advance_iff.mp (Nested.path_checked (Call.checked pass).2.1 cs)
  have lifted := Layout.lift_path (c := c) fit (Call.inspect_sound inspected [cs]) typed
  rwa [ie,it,oe,ot] at lifted


theorem hidden (built : compile w arg f p = some (q,plan))
    (site : link q c keep links = some (e,t)) (cs : Schedule)
    {z : Name} {s : Slot} (bound : c.env z = some s) (absent : z ∉ Aggregate.leaves q.arg) :
    ∀ i ∈ (Nested.run plan [cs]).code, z ∉ Call.names i := by
  intro i hi mem
  obtain ⟨pass,_,inspected⟩ := compiled built
  have allowed := List.all_eq_true.mp (Call.inspect_sound inspected [cs]) i hi
  have hz := List.all_eq_true.mp (Bool.and_eq_true_iff.mp allowed).1 z mem
  have same := congrFun (linked site).2.1 z
  have inside : q.input.env z = some s := by
    simpa [Layout.env,List.contains_iff_mem.mp hz,bound] using same
  exact Call.hidden pass inside absent cs i hi mem

theorem prefix_sound {h : Heap} {part : List Instr} {cs : Schedule}
    (wf : NoFuture h) (entry : project h = c.table)
    (built : compile w arg f p = some (q,plan)) (site : link q c keep links = some (e,t))
    (pre : part <+: (Nested.run plan [cs]).code) :
    ∃ mid k, evalWith Heap.step c.env h part = some (mid,k) ∧
      OwnOK mid (project k) ∧ NoFuture k ∧ Call.Intact c ⟨keep,q.arg,links⟩ h mid k := by
  have full := path_checked built site cs
  obtain ⟨tail,eq⟩ := pre
  rw [← eq,eval_append] at full
  obtain ⟨⟨mid,u⟩,typed,_⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨k,ran,_,rest⟩ := Call.stable (d := ⟨keep,q.arg,links⟩) wf entry typed
    (fun _ _ bound absent i hi => hidden built site cs bound absent i
      (eq ▸ List.mem_append_left tail hi))
  exact ⟨mid,k,ran,rest⟩

theorem returned {h : Heap} (wf : NoFuture h) (entry : project h = c.table)
    (built : compile w arg f p = some (q,plan)) (site : link q c keep links = some (e,t))
    (cs : Schedule) :
    ∃ k, evalWith Heap.step c.env h (Nested.run plan [cs]).code = some (e,k) ∧
      project k = t ∧ OwnOK e (project k) ∧ NoFuture k ∧
      Call.Intact c ⟨keep,q.arg,links⟩ h e k := by
  exact Call.stable wf entry (path_checked built site cs)
    (fun _ _ bound absent => hidden built site cs bound absent)


-- 只有通过定义处检查的摘要可以直接生成下一条指令所需的 Frame。
-- 证明字段在执行时擦除，调用者不接收函数体。
structure Verified where
  contract : Contract
  certified : ∃ w arg f p plan, compile w arg f p = some (contract,plan)

def verify (w : Layout) (arg : Aggregate.Value) (f : Frame []) (p : Program) :
    Option Verified :=
  match ok : compile w arg f p with
  | none => none
  | some (q,plan) => some ⟨q,⟨w,arg,f,p,plan,ok⟩⟩

theorem verified_plan {v : Verified} (ok : verify w arg f p = some v) :
    ∃ plan, compile w arg f p = some (v.contract,plan) := by
  unfold verify at ok
  split at ok
  · contradiction
  · rename_i q body ran
    cases ok
    exact ⟨body,ran⟩

theorem exit_ok {v : Verified} (site : link v.contract c keep links = some (e,t)) :
    OwnOK e t ∧ ∀ a, t.refs a = none := by
  obtain ⟨w,arg,f,p,plan,built⟩ := v.certified
  have typed := path_checked built site .done
  exact ⟨c.owns.after_eval typed, fun a => (frame_effect typed).2 a (c.covers a (by simp))⟩

def Verified.apply (v : Verified) (c : Frame []) (keep : Aggregate.Value)
    (links : Bundle.Links) : Option (Frame []) :=
  match site : link v.contract c keep links with
  | none => none
  | some (e,t) => some ⟨e,t,(exit_ok site).1,fun a _ => (exit_ok site).2 a⟩

theorem apply_iff {v : Verified} {k : Frame []} :
    v.apply c keep links = some k ↔ link v.contract c keep links = some (k.env,k.table) := by
  unfold Verified.apply
  split <;> rename_i site
  · simp [site]
  · cases k; simp [site]

theorem caller_sound {v : Verified} {mid last : Frame []} {h : Heap} {tail : List Instr}
    (wf : NoFuture h) (entry : project h = c.table)
    (built : compile w arg f p = some (v.contract,plan))
    (site : v.apply c keep links = some mid) (caller : mid.advance tail = some last)
    (cs : Schedule) :
    ∃ k, evalWith Heap.step c.env h ((Nested.run plan [cs]).code ++ tail) =
      some (last.env,k) ∧ project k = last.table ∧ OwnOK last.env (project k) ∧ NoFuture k := by
  have typed := path_checked built (apply_iff.mp site) cs
  have full : evalWith Table.step c.env c.table ((Nested.run plan [cs]).code ++ tail) =
      some (last.env,last.table) := by
    rw [eval_append,typed]
    exact Frame.advance_iff.mp caller
  rw [← entry] at full
  obtain ⟨owns,k,ran,proj,safe⟩ := sound wf (entry.symm ▸ c.owns) full
  exact ⟨k,ran,proj,proj.symm ▸ owns,safe⟩

end SHITalgebra.Owner.Summary
