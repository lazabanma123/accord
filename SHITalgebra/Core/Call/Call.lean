import SHITalgebra.Core.Control.Nested
import SHITalgebra.Core.Data.Aggregate
import SHITalgebra.Core.Borrow.Borrow

/-! 一个直接调用点。参数树列出可用的入口所有者，局部名已经消除遮蔽。
检查覆盖所有分支及生成的清理。保留树的存储祖先也留在调用者一侧。 -/
namespace SHITalgebra.Owner.Call
open Aggregate Nested

structure Boundary where
  keep : Value
  arg : Value
  links : Bundle.Links := []

variable {aliases : List Alias} {f out : Frame aliases} {d : Boundary}
  {p : Program} {plan : Plan} {x : Name} {s r : Slot}

def reserved (f : Frame aliases) (d : Boundary) (s : Slot) : Bool :=
  f.table.live s && !(leaves d.arg).any (fun z => f.env z == some s)

-- 保守地保护所有未传入的活槽。逐条检查依赖边即可覆盖任意长的祖先链。
def Separate (f : Frame aliases) (d : Boundary) : Prop :=
  let names := leaves d.keep ++ leaves d.arg
  names.Nodup ∧ (∀ z ∈ names, f.env z ≠ none) ∧ Bundle.valid d.links f.table = true ∧
    ∀ e ∈ d.links, reserved f d e.1 = true → reserved f d e.2 = true

instance (f : Frame aliases) (d : Boundary) : Decidable (Separate f d) := by
  unfold Separate
  infer_instance

-- Join.touched 只记录绑定变化；隔离还要检查读写。
def names : Instr → List Name
  | .read z | .write z _ => [z]
  | i => touched i

def allowed (env : Env) (args : List Name) (i : Instr) : Bool :=
  (names i).all fun z => (env z).isNone || args.contains z

def inspect (ok : Instr → Bool) : Plan → Bool
  | .leaf a => a.code.all ok
  | .leading xs rest => xs.all ok && inspect ok rest
  | .loop entry arms rest =>
    entry.all ok && inspect ok (arms true) && inspect ok (arms false) && inspect ok rest

def check (f : Frame aliases) (d : Boundary) (p : Program) :
    Option (Frame aliases × Plan) := do
  if Separate f d then
    let (k,body) ← Nested.check f p
    if inspect (allowed f.env (leaves d.arg)) body then some (k,body) else none
  else none

theorem checked (pass : check f d p = some (out,plan)) :
    Separate f d ∧ Nested.check f p = some (out,plan) ∧
      inspect (allowed f.env (leaves d.arg)) plan = true := by
  unfold check at pass
  split at pass
  · obtain ⟨⟨k,body⟩,ran,rest⟩ := Option.bind_eq_some_iff.mp pass
    change (if inspect (allowed f.env (leaves d.arg)) body then some (k,body) else none) =
      some (out,plan) at rest
    split at rest
    · cases rest; exact ⟨by assumption,ran,by assumption⟩
    · contradiction
  · contradiction

theorem reserved_iff (bound : f.env x = some s) :
    reserved f d s = true ↔ x ∉ leaves d.arg := by
  have live := (f.owns.cover s).mpr ⟨x,bound⟩
  simp only [reserved,live,Bool.true_and,Bool.not_eq_true']
  constructor
  · intro no mem
    have hit : (leaves d.arg).any (fun z => f.env z == some s) = true :=
      List.any_eq_true.mpr ⟨x,mem,by simp [bound]⟩
    simp [no] at hit
  · intro absent
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨z,mem,eq⟩ := List.any_eq_true.mp yes
    exact absent (f.owns.unique (eq_of_beq eq) bound ▸ mem)

theorem ancestors (sep : Separate f d) (leaf : x ∈ leaves d.keep)
    (bound : f.env x = some s) (path : Bundle.Needs d.links s r) :
    reserved f d r = true := by
  induction path with
  | self =>
    apply (reserved_iff bound).mpr
    intro mem
    exact (List.nodup_append.mp sep.1).2.2 x leaf x mem rfl
  | parent _ edge ih => exact sep.2.2.2 _ edge ih

private theorem rounds_ok {ok : Instr → Bool} {arm : Bool → List Schedule → Target.Arm}
    (each : ∀ b ss, (arm b ss).code.all ok = true) (cs : Schedule) :
    (rounds arm cs).code.all ok = true := by
  cases cs with
  | done => rfl
  | round b children more =>
    have later := rounds_ok each more
    rw [rounds]
    cases (arm b children).dest <;> simp [prepend,each,later]

theorem inspect_sound {ok : Instr → Bool} (pass : inspect ok plan = true)
    (ss : List Schedule) : (Nested.run plan ss).code.all ok = true := by
  induction plan generalizing ss with
  | leaf a => exact pass
  | leading xs rest ih =>
    obtain ⟨pre,next⟩ := Bool.and_eq_true_iff.mp pass
    simp [Nested.run,prepend,pre,ih next]
  | loop entry arms rest children tail =>
    simp only [inspect,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨first,left⟩,right⟩,after⟩ := pass
    have valid : ∀ b sub, (Nested.run (arms b) sub).code.all ok = true := by
      intro b sub
      cases b
      · exact children false right sub
      · exact children true left sub
    have loop := rounds_ok (arm := fun b => Nested.run (arms b)) valid (ss.headD .done)
    rw [Nested.run]
    split <;> simp only [prepend,List.all_append,first,loop,tail after,Bool.true_and]

-- 任一可达指令都不能使用未传入的入口名，包含只读操作。
theorem hidden (pass : check f d p = some (out,plan)) (bound : f.env x = some s)
    (absent : x ∉ leaves d.arg) (cs : Schedule) :
    ∀ i ∈ (Nested.run plan [cs]).code, x ∉ names i := by
  intro i hi mem
  have ok := List.all_eq_true.mp (inspect_sound (checked pass).2.2 [cs]) i hi
  have visible := List.all_eq_true.mp ok x mem
  simp [bound,absent] at visible

-- 同一名字仍持有原槽的同一世代，载荷也没有变化。
def Intact (f : Frame aliases) (d : Boundary) (h : Heap) (env : Env) (k : Heap) : Prop :=
  ∀ z r, f.env z = some r → reserved f d r = true →
    env z = some r ∧ k.epoch r = h.epoch r ∧ k.data r = h.data r

theorem protected_tree {h k : Heap} {env : Env} (sep : Separate f d)
    (intact : Intact f d h env k) (leaf : x ∈ leaves d.keep) :
    ∃ s, f.env x = some s ∧ env x = some s ∧ k.epoch s = h.epoch s ∧ k.data s = h.data s ∧
      ∀ r, Bundle.Needs d.links s r →
        ∃ z, f.env z = some r ∧ env z = some r ∧ k.epoch r = h.epoch r ∧ k.data r = h.data r := by
  obtain ⟨s,bound⟩ := Option.ne_none_iff_exists'.mp
    (sep.2.1 x (List.mem_append_left _ leaf))
  obtain ⟨held,gen,value⟩ := intact x s bound (ancestors sep leaf bound .self)
  refine ⟨s,bound,held,gen,value,fun r path => ?_⟩
  have keep := ancestors sep leaf bound path
  obtain ⟨z,hz⟩ := (f.owns.cover r).mp (Bool.and_eq_true_iff.mp keep).1
  exact ⟨z,hz,intact z r hz keep⟩

-- 独占借用只放开载荷，所有保留槽仍须保持原绑定和世代。
def Pinned (f : Frame aliases) (d : Boundary) (h : Heap) (env : Env) (k : Heap)
    (writable : List Name) : Prop :=
  ∀ z r, f.env z = some r → reserved f d r = true →
    env z = some r ∧ k.epoch r = h.epoch r ∧ (z ∉ writable → k.data r = h.data r)

theorem stable_with {h : Heap} {code : List Instr} {env : Env} {t : Table}
    {writable : List Name}
    (wf : NoFuture h) (entry : project h = f.table)
    (typed : evalWith Table.step f.env f.table code = some (env,t))
    (guarded : ∀ z r, f.env z = some r → z ∉ leaves d.arg →
      ∀ i ∈ code, Borrow.Protect z (decide (z ∉ writable)) i) :
    ∃ k, evalWith Heap.step f.env h code = some (env,k) ∧ project k = t ∧
      OwnOK env (project k) ∧ NoFuture k ∧ Pinned f d h env k writable := by
  rw [← entry] at typed
  have ok : OwnOK f.env (project h) := entry.symm ▸ f.owns
  obtain ⟨owns,k,ran,proj,safe⟩ := Owner.sound wf ok typed
  refine ⟨k,ran,proj,proj.symm ▸ owns,safe,?_⟩
  intro z r bound keep
  have guard := guarded z r bound ((reserved_iff bound).mp keep)
  obtain ⟨last,runLast,held,gen,data⟩ := Borrow.stable wf ok bound guard typed
  rw [ran] at runLast
  cases runLast
  exact ⟨held,gen,fun frozen => data (decide_eq_true frozen)⟩

theorem stable_protected {h : Heap} {code : List Instr} {env : Env} {t : Table}
    (wf : NoFuture h) (entry : project h = f.table)
    (typed : evalWith Table.step f.env f.table code = some (env,t))
    (guarded : ∀ z r, f.env z = some r → z ∉ leaves d.arg →
      ∀ i ∈ code, Borrow.Protect z true i) :
    ∃ k, evalWith Heap.step f.env h code = some (env,k) ∧ project k = t ∧
      OwnOK env (project k) ∧ NoFuture k ∧ Intact f d h env k := by
  simpa [Pinned,Intact] using stable_with (d := d) (writable := []) wf entry typed (by simpa using guarded)

theorem stable {h : Heap} {code : List Instr} {env : Env} {t : Table}
    (wf : NoFuture h) (entry : project h = f.table)
    (typed : evalWith Table.step f.env f.table code = some (env,t))
    (privateNames : ∀ z r, f.env z = some r → z ∉ leaves d.arg → ∀ i ∈ code, z ∉ names i) :
    ∃ k, evalWith Heap.step f.env h code = some (env,k) ∧ project k = t ∧
      OwnOK env (project k) ∧ NoFuture k ∧ Intact f d h env k := by
  apply stable_protected wf entry typed
  intro z r bound outside i hi
  have absent := privateNames z r bound outside i hi
  cases i <;> simp [names,touched,Borrow.Protect] at absent ⊢ <;> grind

theorem prefix_sound {h : Heap} {part : List Instr} {cs : Schedule}
    (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f d p = some (out,plan)) (pre : part <+: (Nested.run plan [cs]).code) :
    ∃ e k, evalWith Heap.step f.env h part = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ Intact f d h e k := by
  have full := Frame.advance_iff.mp (Nested.path_checked (checked pass).2.1 cs)
  obtain ⟨tail,eq⟩ := pre
  rw [← eq,eval_append] at full
  obtain ⟨⟨e,t⟩,typed,_⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨k,ran,_,rest⟩ := stable (d := d) wf entry typed
    (fun _ _ bound absent i hi => hidden pass bound absent cs i
      (eq ▸ List.mem_append_left tail hi))
  exact ⟨e,k,ran,rest⟩

theorem returned {h : Heap} (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f d p = some (out,plan)) (cs : Schedule) :
    ∃ k, evalWith Heap.step f.env h (Nested.run plan [cs]).code = some (out.env,k) ∧
      project k = out.table ∧ OwnOK out.env (project k) ∧ NoFuture k ∧
      Intact f d h out.env k := by
  exact stable wf entry (Frame.advance_iff.mp (Nested.path_checked (checked pass).2.1 cs))
    (fun _ _ bound absent => hidden pass bound absent cs)

-- 调用者接上一条读指令，读到的就是入口值。无需假设调用前已知载荷。
theorem caller_read {h : Heap} (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f d p = some (out,plan)) (cs : Schedule) (leaf : x ∈ leaves d.keep) :
    ∃ s k, f.env x = some s ∧ out.env x = some s ∧
      evalWith Heap.step f.env h ((Nested.run plan [cs]).code ++ [.read x]) = some (out.env,k) ∧
      k.epoch s = h.epoch s ∧ h.data s = some k.acc := by
  obtain ⟨last,ran,_,_,_,intact⟩ := returned wf entry pass cs
  obtain ⟨s,bound,held,gen,value,_⟩ := protected_tree (checked pass).1 intact leaf
  have live := (f.owns.cover s).mpr ⟨x,bound⟩
  rw [← entry] at live
  obtain ⟨n,data⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  refine ⟨s,{last with acc := n},bound,held,?_,gen,data⟩
  rw [eval_append,ran]
  simp [evalWith,lower,resolve,held,execute,Heap.step,Heap.lookup,
    value,data,Heap.applyAt]

end SHITalgebra.Owner.Call
