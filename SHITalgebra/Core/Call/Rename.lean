import SHITalgebra.Core.Call.Summary

/-! 同一份已验证摘要可用于不同的实参名和存储槽。
两个编号空间各用一个双射。数据、分支选择、标签和实际堆都不搬动。 -/
namespace SHITalgebra.Owner.Rename
open Nested Aggregate

structure Numbering where
  toActual : Nat → Nat
  back : Nat → Nat
  left : ∀ x, back (toActual x) = x
  right : ∀ x, toActual (back x) = x

namespace Numbering

def identity : Numbering := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def inverse (p : Numbering) : Numbering := ⟨p.back,p.toActual,p.right,p.left⟩

theorem injective (p : Numbering) : Function.Injective p.toActual := by
  intro x y eq
  simpa only [p.left] using congrArg p.back eq

-- 把 x 目前的像与目标 y 交换。重叠的编号空间允许形成长度大于二的环。
def assign (p : Numbering) (x y : Nat) : Numbering where
  toActual z := swap (p.toActual x) y (p.toActual z)
  back z := p.back (swap (p.toActual x) y z)
  left z := by simp only [swap_twice,p.left]
  right z := by simp only [p.right,swap_twice]

abbrev Pairs := List (Nat × Nat)

def solve (pairs : Pairs) : Option Numbering :=
  let p := pairs.foldl (fun m xy => m.assign xy.1 xy.2) identity
  if pairs.all (fun xy => p.toActual xy.1 == xy.2) then some p else none

theorem solved {pairs : Pairs} {p : Numbering} (ok : solve pairs = some p)
    {x y : Nat} (mem : (x,y) ∈ pairs) : p.toActual x = y := by
  simp only [solve] at ok
  split at ok
  · rename_i matchesAll
    cases ok
    exact eq_of_beq (List.all_eq_true.mp matchesAll (x,y) mem)
  · contradiction

theorem no_collapse {pairs : Pairs} {p : Numbering} (ok : solve pairs = some p)
    {x y z : Nat} (a : (x,z) ∈ pairs) (b : (y,z) ∈ pairs) : x = y :=
  p.injective ((solved ok a).trans (solved ok b).symm)

-- 同一输入不能要求两个输出，两个不同输入也不能指向同一输出。
def Consistent (pairs : Pairs) : Prop :=
  ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 = b.1 ↔ a.2 = b.2

private theorem realize (p : Numbering) (pairs : Pairs) (a : Nat × Nat)
    (compatible : ∀ b ∈ pairs, a.1 = b.1 ↔ a.2 = b.2)
    (need : a ∈ pairs ∨ p.toActual a.1 = a.2) :
    (pairs.foldl (fun m xy => m.assign xy.1 xy.2) p).toActual a.1 = a.2 := by
  induction pairs generalizing p with
  | nil => exact need.resolve_left (by simp)
  | cons b tail ih =>
    apply ih _ (fun c hc => compatible c (List.mem_cons_of_mem _ hc))
    have same := compatible b (by simp)
    by_cases eq : a.1 = b.1
    · right
      simp [assign,swap,eq,same.mp eq]
    rcases need with mem | held
    · exact Or.inl ((List.mem_cons.mp mem).resolve_left (fun h => eq (congrArg Prod.fst h)))
    · right
      have ne : a.2 ≠ b.2 := mt same.mpr eq
      have diff := mt (@p.injective a.1 b.1) eq
      simp only [assign,swap]
      simp [held,ne,show a.2 ≠ p.toActual b.1 by rwa [held] at diff]

theorem solve_iff (pairs : Pairs) : (solve pairs).isSome = true ↔ Consistent pairs := by
  constructor
  · intro ok
    obtain ⟨p,pass⟩ := Option.isSome_iff_exists.mp ok
    intro a ha b hb
    exact p.injective.eq_iff.symm.trans (by rw [solved pass ha,solved pass hb])
  · intro good
    have allOk : pairs.all (fun xy =>
        (pairs.foldl (fun m ab => m.assign ab.1 ab.2) identity).toActual xy.1 == xy.2) = true :=
      List.all_eq_true.mpr fun a ha => beq_iff_eq.mpr (realize identity pairs a (good a ha) (.inl ha))
    simp only [solve,allOk,ite_true,Option.isSome_some]

end Numbering

structure Map where
  names : Numbering
  slots : Numbering

namespace Map

def inverse (r : Map) : Map := ⟨r.names.inverse,r.slots.inverse⟩

def env (r : Map) (e : Env) : Env :=
  fun x => (e (r.names.back x)).map r.slots.toActual

-- 只处理 Frame []。入口与出口的底层别名表均为空。
def table (r : Map) (t : Table) : Table :=
  { live := fun s => t.live (r.slots.back s) }

def instr (r : Map) : Instr → Instr
  | .create x s n => .create (r.names.toActual x) (r.slots.toActual s) n
  | .read x => .read (r.names.toActual x)
  | .write x n => .write (r.names.toActual x) n
  | .move x y => .move (r.names.toActual x) (r.names.toActual y)
  | .free x => .free (r.names.toActual x)

def value (r : Map) : Value → Value
  | .plain => .plain
  | .owned x => .owned (r.names.toActual x)
  | .pair a b => .pair (r.value a) (r.value b)
  | .variant tag a => .variant tag (r.value a)

theorem leaves_map (r : Map) (v : Value) :
    leaves (r.value v) = (leaves v).map r.names.toActual := by
  induction v <;> simp_all [value,leaves]

theorem names_map (r : Map) (i : Instr) :
    Call.names (r.instr i) = (Call.names i).map r.names.toActual := by
  cases i <;> rfl

theorem binding (r : Map) (e : Env) (x : Name) :
    r.env e (r.names.toActual x) = (e x).map r.slots.toActual := by
  simp [env,r.names.left]

def frame (r : Map) (f : Frame []) : Frame [] where
  env := r.env f.env
  table := r.table f.table
  covers := fun _ _ => rfl
  owns := by
    constructor
    · intro s
      rw [show (r.table f.table).live s = f.table.live (r.slots.back s) from rfl, f.owns.cover]
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨r.names.toActual x,by simp [binding,hx,r.slots.right]⟩
      · rintro ⟨z,hz⟩
        obtain ⟨_,bound,rfl⟩ := Option.map_eq_some_iff.mp hz
        exact ⟨r.names.back z,by rw [r.slots.left]; exact bound⟩
    · intro x y s h k
      obtain ⟨a,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b,hy,eq⟩ := Option.map_eq_some_iff.mp k
      cases r.slots.injective eq
      exact r.names.inverse.injective (f.owns.unique hx hy)

theorem roundtrip (r : Map) (f : Frame []) : r.frame (r.inverse.frame f) = f := by
  apply Frame.same_frame _ (by simp)
  funext x
  change ((f.env (r.names.toActual (r.names.back x))).map r.slots.back).map r.slots.toActual = _
  rw [r.names.right]
  cases f.env x <;> simp [r.slots.right]

variable (r : Map)

private theorem update (e : Env) (x : Name) (v : Option Slot) :
    put (r.env e) (r.names.toActual x) (v.map r.slots.toActual) = r.env (put e x v) := by
  funext z
  rw [← r.names.right z]
  simp [binding,put,r.names.injective.eq_iff]
  split <;> rfl

private theorem relocate (e : Env) (x y : Name) :
    transfer (r.env e) (r.names.toActual x) (r.names.toActual y) = r.env (transfer e x y) := by
  funext z
  rw [← r.names.right z]
  simp only [transfer,swap,r.names.injective.eq_iff,binding]
  split <;> first | exact binding .. | split <;> exact binding ..

private theorem live (t : Table) (s : Slot) (v : Bool) :
    put (r.table t).live (r.slots.toActual s) v =
      (r.table {t with live := put t.live s v}).live := by
  funext z
  rw [← r.slots.right z]
  simp [table,put,r.slots.left,r.slots.injective.eq_iff]

private theorem step {i : Instr} {e e' : Env} {t t' : Table}
    (ran : evalWith Table.step e t [i] = some (e',t')) :
    evalWith Table.step (r.env e) (r.table t) [r.instr i] =
      some (r.env e',r.table t') := by
  cases i with
  | create x s n =>
    cases ex : e x <;> cases hs : t.live s <;>
      simp [evalWith,lower,resolve,ex,execute,Table.step,hs] at ran
    obtain ⟨rfl,rfl⟩ := ran
    have yes : (r.table t).live (r.slots.toActual s) = false := by simp [table,r.slots.left,hs]
    simp [instr,evalWith,lower,resolve,binding,ex,execute,Table.step,yes,live]
    rw [← update]
    exact ⟨rfl,rfl⟩
  | move x y =>
    cases ex : e x <;> cases ey : e y <;> simp [evalWith,lower,resolve,ex,ey,execute] at ran
    obtain ⟨rfl,rfl⟩ := ran
    simp [instr,evalWith,lower,resolve,binding,ex,ey,execute,relocate]
  | read x | write x _ | free x =>
    cases ex : e x with
    | none => simp [evalWith,lower,resolve,ex] at ran
    | some s =>
      cases hs : t.live s <;>
        simp [evalWith,lower,resolve,ex,execute,Table.step,Table.lookup,hs] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have yes : (r.table t).live (r.slots.toActual s) = true := by simp [table,r.slots.left,hs]
      simp [instr,evalWith,lower,resolve,binding,ex,execute,Table.step,Table.lookup,yes,Table.applyAt]
        <;> rw [← update,live]
        <;> exact ⟨rfl,rfl⟩

theorem path {code : List Instr} {e e' : Env} {t t' : Table}
    (ran : evalWith Table.step e t code = some (e',t')) :
    evalWith Table.step (r.env e) (r.table t) (code.map r.instr) =
      some (r.env e',r.table t') := by
  induction code generalizing e t with
  | nil =>
    simp [evalWith,lower,execute] at ran
    obtain ⟨rfl,rfl⟩ := ran
    rfl
  | cons i rest ih =>
    rw [← List.singleton_append,eval_append] at ran
    obtain ⟨⟨m,u⟩,one,tail⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.map_cons,← List.singleton_append,eval_append,r.step one]
    exact ih tail

end Map


-- 实参按所有权叶子的位置对应。返回名、临时名和临时槽可指定目标编号。
-- 已绑定形参的槽号从两张入口表推得，不要求用户手写。
structure Site where
  args : List Name
  names : Numbering.Pairs := []
  slots : Numbering.Pairs := []

def constraints (q : Summary.Contract) (c : Frame []) (names : Numbering) : Numbering.Pairs :=
  q.layout.names.filterMap fun x => do
    let src ← q.input.env x
    let dst ← c.env (names.toActual x)
    return (src,dst)

def align (q : Summary.Contract) (c : Frame []) (site : Site) : Option Map := do
  let names ← Numbering.solve (((leaves q.arg).zip site.args) ++ site.names)
  let slots ← Numbering.solve (constraints q c names ++ site.slots)
  if (leaves q.arg).map names.toActual == site.args then some ⟨names,slots⟩ else none

variable {v : Summary.Verified} {r : Map} {c k f : Frame []} {site : Site}
  {keep arg : Value} {links : Bundle.Links} {w : Summary.Layout} {p : Program} {plan : Plan}

theorem aligned {q : Summary.Contract} (ok : align q c site = some r) :
    leaves (r.value q.arg) = site.args ∧
    (∀ xy ∈ site.names, r.names.toActual xy.1 = xy.2) ∧
    ∀ xy ∈ constraints q c r.names ++ site.slots, r.slots.toActual xy.1 = xy.2 := by
  unfold align at ok
  obtain ⟨n,hn,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,hs,eq⟩ := Option.bind_eq_some_iff.mp rest
  change (if (leaves q.arg).map n.toActual == site.args then some ⟨n,s⟩ else none) =
    some r at eq
  split at eq
  · rename_i good
    cases eq
    exact ⟨(Map.leaves_map ..).trans (eq_of_beq good),
      fun _ h => Numbering.solved hn (List.mem_append_right _ h),
      fun _ h => Numbering.solved hs h⟩
  · contradiction

def boundary (r : Map) (v : Summary.Verified) (keep : Value) (links : Bundle.Links) :
    Call.Boundary := ⟨keep,r.value v.contract.arg,links⟩

-- 在调用者坐标下检查真实依赖边，只有固定布局的摘要应用转到样板坐标。
def link (v : Summary.Verified) (c : Frame []) (site : Site) (keep : Value)
    (links : Bundle.Links) : Option (Map × Frame []) := do
  let r ← align v.contract c site
  if Call.Separate c (boundary r v keep links) then
    let out ← v.apply (r.inverse.frame c) .plain []
    return (r,r.frame out)
  else none

theorem linked (ok : link v c site keep links = some (r,k)) :
    align v.contract c site = some r ∧ Call.Separate c (boundary r v keep links) ∧
    ∃ out, v.apply (r.inverse.frame c) .plain [] = some out ∧ r.frame out = k := by
  unfold link at ok
  obtain ⟨m,solved,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · obtain ⟨out,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨solved,by assumption,out,pass,rfl⟩
  · contradiction

def code (r : Map) (plan : Plan) (cs : Schedule) :=
  (Nested.run plan [cs]).code.map r.instr

theorem path_checked (built : Summary.compile w arg f p = some (v.contract,plan))
    (ok : link v c site keep links = some (r,k)) (cs : Schedule) :
    evalWith Table.step c.env c.table (code r plan cs) = some (k.env,k.table) := by
  obtain ⟨_,_,out,pass,rfl⟩ := linked ok
  have actual := r.path (Summary.path_checked built (Summary.apply_iff.mp pass) cs)
  change evalWith Table.step (r.frame (r.inverse.frame c)).env
    (r.frame (r.inverse.frame c)).table (code r plan cs) =
      some ((r.frame out).env,(r.frame out).table) at actual
  rwa [r.roundtrip] at actual

theorem hidden (built : Summary.compile w arg f p = some (v.contract,plan))
    (ok : link v c site keep links = some (r,k)) (cs : Schedule)
    {z : Name} {s : Slot} (bound : c.env z = some s) (absent : z ∉ site.args) :
    ∀ i ∈ code r plan cs, z ∉ Call.names i := by
  obtain ⟨found,_,out,pass,_⟩ := linked ok
  have inside : (r.inverse.frame c).env (r.names.back z) = some (r.slots.back s) := by
    change (c.env (r.names.toActual (r.names.back z))).map r.slots.back = _
    simp [r.names.right,bound]
  have no : r.names.back z ∉ leaves v.contract.arg := by
    intro mem
    apply absent
    rw [← (aligned found).1,r.leaves_map]
    exact List.mem_map.mpr ⟨_,mem,r.names.right z⟩
  intro i hi uses
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  rw [r.names_map] at uses
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp uses
  apply Summary.hidden built (Summary.apply_iff.mp pass) cs inside no a ha
  rwa [← eq,r.names.left]


theorem prefix_sound {h : Heap} {part : List Instr} {cs : Schedule}
    (wf : NoFuture h) (entry : project h = c.table)
    (built : Summary.compile w arg f p = some (v.contract,plan))
    (ok : link v c site keep links = some (r,k)) (pre : part <+: code r plan cs) :
    ∃ mid last, evalWith Heap.step c.env h part = some (mid,last) ∧
      OwnOK mid (project last) ∧ NoFuture last ∧
      Call.Intact c (boundary r v keep links) h mid last := by
  have full := path_checked built ok cs
  obtain ⟨tail,eq⟩ := pre
  rw [← eq,eval_append] at full
  obtain ⟨⟨mid,u⟩,typed,_⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨last,ran,_,rest⟩ := Call.stable (d := boundary r v keep links) wf entry typed
    (fun _ _ bound absent i hi => hidden built ok cs bound
      (by rwa [← (aligned (linked ok).1).1]) i (eq ▸ List.mem_append_left tail hi))
  exact ⟨mid,last,ran,rest⟩

theorem returned {h : Heap} (wf : NoFuture h) (entry : project h = c.table)
    (built : Summary.compile w arg f p = some (v.contract,plan))
    (ok : link v c site keep links = some (r,k)) (cs : Schedule) :
    ∃ last, evalWith Heap.step c.env h (code r plan cs) = some (k.env,last) ∧
      project last = k.table ∧ OwnOK k.env (project last) ∧ NoFuture last ∧
      Call.Intact c (boundary r v keep links) h k.env last := by
  exact Call.stable wf entry (path_checked built ok cs)
    (fun _ _ bound absent => hidden built ok cs bound (by rwa [← (aligned (linked ok).1).1]))

-- 在实际调用者的编号下，任意相容的后续代码都能直接接上。
theorem caller_sound {h : Heap} {last : Frame []} {tail : List Instr}
    (wf : NoFuture h) (entry : project h = c.table)
    (built : Summary.compile w arg f p = some (v.contract,plan))
    (ok : link v c site keep links = some (r,k)) (next : k.advance tail = some last)
    (cs : Schedule) :
    ∃ u, evalWith Heap.step c.env h (code r plan cs ++ tail) = some (last.env,u) ∧
      project u = last.table ∧ OwnOK last.env (project u) ∧ NoFuture u := by
  have full : evalWith Table.step c.env c.table (code r plan cs ++ tail) =
      some (last.env,last.table) := by
    rw [eval_append,path_checked built ok cs]
    exact Frame.advance_iff.mp next
  rw [← entry] at full
  obtain ⟨owns,k',ran,proj,safe⟩ := sound wf (entry.symm ▸ c.owns) full
  exact ⟨k',ran,proj,proj.symm ▸ owns,safe⟩

-- 两个调用点独立选择编号与路径。第二个调用只要求第一个的静态出口。
theorem twice_sound {h : Heap} {next : Frame []} {r₂ : Map} {site₂ : Site}
    {keep₂ : Value} {links₂ : Bundle.Links}
    (wf : NoFuture h) (entry : project h = c.table)
    (built : Summary.compile w arg f p = some (v.contract,plan))
    (first : link v c site keep links = some (r,k))
    (second : link v k site₂ keep₂ links₂ = some (r₂,next)) (a b : Schedule) :
    ∃ mid last, evalWith Heap.step c.env h (code r plan a) = some (k.env,mid) ∧
      evalWith Heap.step c.env h (code r plan a ++ code r₂ plan b) = some (next.env,last) ∧
      project last = next.table ∧ OwnOK next.env (project last) ∧ NoFuture last ∧
      Call.Intact c (boundary r v keep links) h k.env mid ∧
      Call.Intact k (boundary r₂ v keep₂ links₂) mid next.env last := by
  obtain ⟨mid,runA,proj,_,safe,keptA⟩ := returned wf entry built first a
  obtain ⟨last,runB,out,owns,final,keptB⟩ := returned safe proj built second b
  refine ⟨mid,last,runA,?_,out,owns,final,keptA,keptB⟩
  rw [eval_append,runA]
  exact runB

end SHITalgebra.Owner.Rename
