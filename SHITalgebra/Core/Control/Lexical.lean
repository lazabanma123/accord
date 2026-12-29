import SHITalgebra.Core.Control.Scoped
import SHITalgebra.Core.Call.Call

/-! 一条返回路径上的活动作用域，从函数入口到当前层排列。
每层只含进入下一层之前执行的整槽指令。传入的所有者在最外层交接。 -/
namespace SHITalgebra.Owner.Lexical
open Aggregate (Value leaves)

abbrev Levels := List (List Instr)

def collect (outer : List Name) : Levels → List Name
  | [] => outer
  | body :: inner => collect (bindings body ++ outer) inner

theorem collected (outer : List Name) (levels : Levels) (x : Name) :
    x ∈ collect outer levels ↔ x ∈ bindings levels.flatten ∨ x ∈ outer := by
  induction levels generalizing outer with
  | nil => simp [collect,bindings]
  | cons body inner ih =>
    rw [collect,ih]
    simp only [List.flatten_cons,bindings,List.filterMap_append,List.mem_append]
    rw [or_assoc,or_left_comm]

def boundary (arg : Value) : Call.Boundary := ⟨.plain,arg,[]⟩

variable {aliases : List Alias} {f m : Frame aliases} {levels : Levels} {arg : Value}
  {src ret x : Name} {s : Slot} {code : List Instr} {h : Heap}

-- 参数只含整槽所有者。禁止接触未传入的入口名，返回名必须是调用者的新名字。
def compile (f : Frame aliases) (arg : Value) (levels : Levels) (src ret : Name) :
    Option (List Instr) := do
  let body := levels.flatten
  let names := collect (leaves arg) levels
  if Call.Separate f (boundary arg) ∧ Scoped.allowed body = true ∧
      body.all (Call.allowed f.env (leaves arg)) = true ∧
      src ∈ names ∧ ret ∉ names ∧ f.env ret = none then
    let mid ← f.advance body
    if mid.env src ≠ none ∧ mid.env ret = none then
      let tail ← Scoped.give mid.env [] names src ret
      return body ++ tail
    else none
  else none

-- 名单外的活名只能来自调用者。旧名在移交后不再拥有一个槽。
theorem origin (pass : f.advance levels.flatten = some m) (bound : m.env x = some s)
    (outside : x ∉ collect (leaves arg) levels) :
    f.env x = some s ∧ x ∉ leaves arg := by
  have typed := Frame.advance_iff.mp pass
  unfold evalWith at typed
  obtain ⟨⟨e,ops⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [collected,not_or] at outside
  exact ⟨(binding_origin lo bound).resolve_left outside.1,outside.2⟩

private theorem hidden (vis : levels.flatten.all (Call.allowed f.env (leaves arg)) = true)
    (bound : f.env x = some s) (keep : x ∉ leaves arg) :
    ∀ i ∈ levels.flatten, x ∉ Call.names i := by
  intro i hi mem
  have allowed := List.all_eq_true.mp vis i hi
  have see := List.all_eq_true.mp allowed x mem
  simp [bound,keep] at see

theorem excluded (vis : levels.flatten.all (Call.allowed f.env (leaves arg)) = true)
    (bound : f.env x = some s) (keep : x ∉ leaves arg) :
    x ∉ collect (leaves arg) levels := by
  rw [collected]
  rintro (localName | passed)
  · obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp localName
    apply hidden vis bound keep i hi
    cases i <;> simp [Call.names,touched] at eq ⊢ <;> grind
  · exact keep passed

-- 在真实堆上比较函数入口和最终出口。只保留未传入的槽和返回的那一个槽。
structure Result (f out : Frame aliases) (arg : Value) (ret : Name) (s : Slot)
    (h last : Heap) (writable : List Name := []) : Prop where
  returned : out.env ret = some s
  kept : ∀ z t, f.env z = some t → z ∉ leaves arg →
    out.env z = some t ∧ (z ∉ writable → last.data t = h.data t) ∧ last.epoch t = h.epoch t
  only : ∀ z t, out.env z = some t → z = ret ∨ (f.env z = some t ∧ z ∉ leaves arg)

theorem sound (wf : NoFuture h) (entry : project h = f.table)
    (ok : compile f arg levels src ret = some code) :
    ∃ mid before out last s, (∀ g, Structured.E f (.block code .caller) g out) ∧
      evalWith Heap.step f.env h levels.flatten = some (mid,before) ∧ mid src = some s ∧
      evalWith Heap.step f.env h code = some (out.env,last) ∧ project last = out.table ∧
      Result f out arg ret s h last ∧ last.data s = before.data s ∧
      last.epoch s = before.epoch s ∧
      Exit (collect (leaves arg) levels) (transfer mid src ret) before out.env last := by
  unfold compile at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i guard
  obtain ⟨_,_,vis,localSrc,outside,fresh⟩ := guard
  obtain ⟨m,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  case isFalse => contradiction
  rename_i ready
  obtain ⟨s,bound⟩ := Option.ne_none_iff_exists'.mp ready.1
  obtain ⟨tail,gen,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨before,ran,proj,_,safe,intact⟩ :=
    Call.stable (d := boundary arg) wf entry (Frame.advance_iff.mp pass)
      (fun _ _ b k => hidden vis b k)
  obtain ⟨suffix,initial,out,last,built,typed,idle,done,final,result,_,data,epoch,spec⟩ :=
    Scoped.give_sound (body := []) (outer := collect (leaves arg) levels)
      safe proj rfl (Frame.advance_iff.mpr rfl) bound ready.2 outside
  rw [gen] at built
  cases built
  change some (m.env,before) = some (m.env,initial) at idle
  cases idle
  change Exit (collect (leaves arg) levels) (transfer m.env src ret) before out.env last at spec
  have checked := Structured.checked (typed m) .done
  have endFrame : m.advance tail = some out := checked
  refine ⟨m.env,before,out,last,s,fun _ => .caller (Target.cat pass endFrame),
    ran,bound,?_,final,⟨result,?_,?_⟩,data,epoch,spec⟩
  · rw [eval_append,ran]
    exact done
  · intro z t live keep
    have absent := excluded vis live keep
    have ne : z ≠ src := fun eq => absent (eq.symm ▸ localSrc)
    have nr : z ≠ ret := by rintro rfl; simp [live] at fresh
    obtain ⟨mid,age,value⟩ := intact z t live ((Call.reserved_iff live).mpr keep)
    obtain ⟨_,owns,_,_,other⟩ := move_spec m.owns bound ready.2
    have still := (other z ne nr).trans mid
    have protectedSlot : ¬ localSlot (transfer m.env src ret) (collect (leaves arg) levels) t := by
      rintro ⟨y,mem,here⟩
      exact absent (owns.unique here still ▸ mem)
    obtain ⟨same,unchanged⟩ := spec.kept t protectedSlot
    exact ⟨by rw [spec.names,ite_eq_right absent,still],fun _ => same.trans value,unchanged.trans age⟩
  · intro z t live
    by_cases nr : z = ret
    · exact .inl nr
    rw [spec.names] at live
    split at live
    · contradiction
    rename_i absent
    have ne : z ≠ src := fun eq => absent (eq.symm ▸ localSrc)
    rw [(move_spec m.owns bound ready.2).2.2.2.2 z ne nr] at live
    exact .inr (origin pass live absent)

variable {out : Frame aliases} {last before : Heap} {t : Slot}

theorem Result.live_iff {writable : List Name} (res : Result f out arg ret s h last writable)
    (final : project last = out.table) :
    (last.data t).isSome = true ↔
      t = s ∨ ∃ z, f.env z = some t ∧ z ∉ leaves arg := by
  change (project last).live t = true ↔ _
  rw [final,out.owns.cover]
  constructor
  · rintro ⟨z,hz⟩
    rcases res.only z t hz with rfl | prior
    · exact .inl (Option.some.inj (hz.symm.trans res.returned))
    · exact .inr ⟨z,prior⟩
  · rintro (rfl | ⟨z,live,keep⟩)
    · exact ⟨ret,res.returned⟩
    · exact ⟨z,(res.kept z t live keep).1⟩

-- 从清理前仍存活的槽出发，无需另行假设资源已在清理名单中。
theorem Result.released {locals : List Name} {mid : Env}
    (res : Result f out arg ret s h last) (final : project last = out.table)
    (exit : Exit locals mid before out.env last) (live : (before.data t).isSome = true)
    (other : t ≠ s) (localOnly : ¬ ∃ z, f.env z = some t ∧ z ∉ leaves arg) :
    last.data t = none ∧ last.epoch t = before.epoch t + 1 := by
  apply exit.freed
  apply Classical.byContradiction
  intro absent
  have same := (exit.kept t absent).1
  exact ((res.live_iff final).mp (same.symm ▸ live)).elim other localOnly

end SHITalgebra.Owner.Lexical
