import SHITalgebra.Core.Control.ScopeStack
import SHITalgebra.Core.Call.SharedCall

/-! 调用者只移交参数树的叶子。检查每条路径，包括生成的移动和释放。
整槽模型没有外部借用和分配依赖边。 -/
namespace SHITalgebra.Owner.StackCall
open Aggregate (Value leaves)
open Structured (Code Observe)
open ScopeStack (Path FixedBindings)

def retained (f : Frame []) (arg : Value) : Env :=
  fun z => if z ∈ leaves arg then none else f.env z

def inspect (ok : Instr → Bool) : Code → Bool
  | .block ops _ => ops.all ok
  | .branch a b | .seq a b => inspect ok a && inspect ok b
  | .nested plan => Call.inspect ok plan

-- 实参已解析为调用者的所有者名。只有移交的叶子进入清理栈。
def access (keep : Env) (shared excl : List Name) (i : Instr) : Bool :=
  Call.allowed keep [] i || SharedCall.accepts (shared ++ excl) i ||
    match i with
    | .write z _ => excl.contains z
    | _ => false

-- 借用即使未被使用也要检查，重复共享读者可以指向同一槽。
def Ready (f : Frame []) (arg : Value) (shared excl : List Name) : Prop :=
  ((shared ++ excl).all fun z => (retained f arg z).isSome) = true ∧
  (excl.map f.env).Nodup ∧ ∀ z ∈ shared, z ∉ excl

instance (f : Frame []) (arg : Value) (shared excl : List Name) :
    Decidable (Ready f arg shared excl) := by
  unfold Ready
  infer_instance

def link (f : Frame []) (arg : Value) (ret : Name) (path : Path)
    (shared : List Name := []) (excl : List Name := []) : Option (Frame [] × Code) := do
  if Call.Separate f (Lexical.boundary arg) ∧ f.env ret = none ∧ Ready f arg shared excl then
    let (out,code) ← ScopeStack.compile ret f [leaves arg] path
    if inspect (access (retained f arg) shared excl) code then some (out,code) else none
  else none

variable {f out : Frame []} {arg : Value} {ret : Name} {path : Path} {code : Code}
  {ops : List Instr} {d : Option Structured.Port} {h : Heap} {shared excl : List Name}

theorem inspected {ok : Instr → Bool} (pass : inspect ok code = true) (seen : Observe code ops d) :
    ops.all ok = true := by
  induction seen with
  | cut pre =>
    exact List.all_eq_true.mpr fun _ mem => List.all_eq_true.mp pass _ (pre.subset mem)
  | done => exact pass
  | yes _ ih | pause _ ih | leave _ ih => exact ih (Bool.and_eq_true_iff.mp pass).1
  | no _ ih => exact ih (Bool.and_eq_true_iff.mp pass).2
  | pass _ _ a b =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    simp only [List.all_append,a left,b right,Bool.true_and]
  | inside s pre =>
    exact List.all_eq_true.mpr fun _ mem =>
      List.all_eq_true.mp (Call.inspect_sound pass [s]) _ (pre.subset mem)
  | returned s => exact Call.inspect_sound pass [s]

private theorem validated (ok : link f arg ret path shared excl = some (out,code)) :
    Call.Separate f (Lexical.boundary arg) ∧
    Ready f arg shared excl ∧
    ScopeStack.compile ret f [leaves arg] path = some (out,code) ∧
    inspect (access (retained f arg) shared excl) code = true := by
  unfold link at ok
  split at ok
  case isFalse => contradiction
  rename_i valid
  obtain ⟨⟨last,k⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
  change (if inspect (access (retained f arg) shared excl) k then some (last,k) else none) =
    some (out,code) at rest
  split at rest
  case isFalse => contradiction
  rename_i inspectedCode
  cases rest
  exact ⟨valid.1,valid.2.2,pass,inspectedCode⟩

theorem borrowed_live {z : Name} (ok : link f arg ret path shared excl = some (out,code))
    (listed : z ∈ shared ++ excl) :
    ∃ s, f.env z = some s ∧ z ∉ leaves arg ∧ f.table.live s = true := by
  have live := List.all_eq_true.mp (validated ok).2.1.1 z listed
  by_cases owned : z ∈ leaves arg
  · simp [retained,owned] at live
  cases bound : f.env z with
  | none => simp [retained,owned,bound] at live
  | some s => exact ⟨s,rfl,owned,(f.owns.cover s).mpr ⟨z,bound⟩⟩

theorem shared_live {z : Name} (ok : link f arg ret path shared excl = some (out,code))
    (listed : z ∈ shared) :
    ∃ s, f.env z = some s ∧ z ∉ leaves arg ∧ f.table.live s = true :=
  borrowed_live ok (List.mem_append_left _ listed)

theorem exclusive_slots (ok : link f arg ret path shared excl = some (out,code)) :
    (excl.map f.env).Nodup ∧ ∀ x ∈ shared, ∀ y ∈ excl, f.env x ≠ f.env y := by
  obtain ⟨_,unique,separate⟩ := (validated ok).2.1
  refine ⟨unique,?_⟩
  intro x sx y ey eq
  obtain ⟨s,bound,_,_⟩ := shared_live ok sx
  exact separate x sx (f.owns.unique (eq.symm.trans bound) bound ▸ ey)

theorem disjoint {x z : Name} (ok : link f arg ret path shared excl = some (out,code))
    (listed : z ∈ shared ++ excl) (owned : x ∈ leaves arg) : f.env x ≠ f.env z := by
  obtain ⟨s,bound,outside,_⟩ := borrowed_live ok listed
  intro eq
  exact outside (f.owns.unique (eq.trans bound) bound ▸ owned)

-- 即使未传入的资源读后原样返回，也不能通过这条检查。
theorem permitted {i : Instr} {z : Name} (ok : link f arg ret path shared excl = some (out,code))
    (seen : Observe code ops d) (mem : i ∈ ops) (use : z ∈ Call.names i) :
    retained f arg z = none ∨ (i = .read z ∧ z ∈ shared ++ excl) ∨
      ((∃ n, i = .write z n) ∧ z ∈ excl) := by
  have allowed := List.all_eq_true.mp (inspected (validated ok).2.2.2 seen) i mem
  simp only [access,Bool.or_eq_true] at allowed
  rcases allowed with (hidden | reader) | writer
  · left
    simpa using List.all_eq_true.mp hidden z use
  · right; left
    cases i <;> simp [SharedCall.accepts,Call.names] at reader use ⊢ <;> grind
  · right; right
    cases i <;> simp [Call.names] at writer use ⊢ <;> grind

theorem linked (ok : link f arg ret path shared excl = some (out,code)) :
    Call.Separate f (Lexical.boundary arg) ∧ FixedBindings (retained f arg) code ∧
    ScopeStack.Only out ret (retained f arg) ∧ ∀ g, Structured.E f code g out := by
  obtain ⟨sep,_,pass,_⟩ := validated ok
  have fixed : FixedBindings (retained f arg) code := by
    intro xs dest seen i mem z use
    have named : z ∈ Call.names i := by cases i <;> simp [Call.names,touched] at use ⊢ <;> assumption
    apply (permitted ok seen mem named).resolve_right
    rintro (⟨rfl,_⟩ | ⟨⟨n,rfl⟩,_⟩) <;> simp [touched] at use
  exact ⟨sep,fixed,ScopeStack.checked_with (by simp [ScopeStack.Partition,retained]) fixed pass⟩

theorem no_next (ok : link f arg ret path shared excl = some (out,code)) (xs : List Instr) :
    ¬ Observe code xs (some .next) := by
  obtain ⟨_,_,only,typed⟩ := linked ok
  exact only.no_next typed xs

-- 在弹栈前后以及指令块内部截断都成立。只有独占参数的内容可以改变。
theorem prefix_sound (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (seen : Observe code ops d) :
    ∃ e k, evalWith Heap.step f.env h ops = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
      Call.Pinned f (Lexical.boundary arg) h e k excl ∧
      (d = some .caller → e = out.env ∧ project k = out.table) := by
  obtain ⟨_,_,_,typed⟩ := linked ok
  have step := Structured.checked (typed out) seen
  have finish : ∃ m, f.advance ops = some m ∧ (d = some .caller → m = out) := by
    cases d with
    | none =>
      obtain ⟨m,pass⟩ := step
      exact ⟨m,pass,by simp⟩
    | some port => cases port <;> exact ⟨out,step,fun _ => rfl⟩
  obtain ⟨m,pass,ending⟩ := finish
  have guarded : ∀ z t, f.env z = some t → z ∉ leaves arg →
      ∀ i ∈ ops, Borrow.Protect z (decide (z ∉ excl)) i := by
    intro z t bound keep i mem
    have valid := fun hit => (permitted ok seen mem (z := z) hit).resolve_left
      (by simp [retained,keep,bound])
    cases i <;> simp [Call.names,touched,Borrow.Protect] at valid ⊢ <;> grind
  obtain ⟨k,run,proj,owns,safe,intact⟩ :=
    Call.stable_with (d := Lexical.boundary arg) (writable := excl) wf entry (Frame.advance_iff.mp pass) guarded
  exact ⟨m.env,k,run,owns,safe,intact,fun eq => ending eq ▸ ⟨rfl,proj⟩⟩

theorem shared_intact {z : Name} (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (listed : z ∈ shared)
    (seen : Observe code ops d) :
    ∃ e k s, evalWith Heap.step f.env h ops = some (e,k) ∧ f.env z = some s ∧
      e z = some s ∧ k.epoch s = h.epoch s ∧ k.data s = h.data s := by
  obtain ⟨s,bound,outside,_⟩ := shared_live ok listed
  obtain ⟨e,k,run,_,_,kept,_⟩ := prefix_sound wf entry ok seen
  obtain ⟨same,age,data⟩ := kept z s bound ((Call.reserved_iff bound).mpr outside)
  exact ⟨e,k,s,run,bound,same,age,data ((validated ok).2.1.2.2 z listed)⟩

theorem exclusive_pinned {z : Name} (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (listed : z ∈ excl)
    (seen : Observe code ops d) :
    ∃ e k s, evalWith Heap.step f.env h ops = some (e,k) ∧ f.env z = some s ∧
      e z = some s ∧ k.epoch s = h.epoch s ∧ (k.data s).isSome = true := by
  obtain ⟨s,bound,outside,_⟩ := borrowed_live ok (List.mem_append_right _ listed)
  obtain ⟨e,k,run,owns,_,kept,_⟩ := prefix_sound wf entry ok seen
  obtain ⟨same,age,_⟩ := kept z s bound ((Call.reserved_iff bound).mpr outside)
  exact ⟨e,k,s,run,bound,same,age,(owns.cover s).mpr ⟨z,same⟩⟩

theorem returned (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (seen : Observe code ops (some .caller)) :
    ∃ k s, evalWith Heap.step f.env h ops = some (out.env,k) ∧ project k = out.table ∧
      NoFuture k ∧ Lexical.Result f out arg ret s h k excl ∧
      ∀ t, (k.data t).isSome = true ↔ t = s ∨ ∃ z, f.env z = some t ∧ z ∉ leaves arg := by
  obtain ⟨_,_,⟨⟨s,bound⟩,only⟩,_⟩ := linked ok
  obtain ⟨e,k,ran,_,safe,kept,done⟩ := prefix_sound wf entry ok seen
  obtain ⟨rfl,final⟩ := done rfl
  have res : Lexical.Result f out arg ret s h k excl := by
    refine ⟨bound,?_,?_⟩
    · intro z t live outside
      obtain ⟨same,age,data⟩ := kept z t live ((Call.reserved_iff live).mpr outside)
      exact ⟨same,data,age⟩
    · intro z t live
      by_cases eq : z = ret
      · exact .inl eq
      rw [only z eq,retained] at live
      split at live
      · contradiction
      · exact .inr ⟨live,by assumption⟩
  exact ⟨k,s,ran,final,safe,res,fun _ => res.live_iff final⟩

-- 返回后读到的是所选分支留下的值。无需保存或恢复调用前的载荷。
theorem readback {z : Name} (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (listed : z ∈ excl)
    (seen : Observe code ops (some .caller)) :
    ∃ s k n, f.env z = some s ∧ out.env z = some s ∧ k.epoch s = h.epoch s ∧
      evalWith Heap.step f.env h ops = some (out.env,k) ∧ k.data s = some n ∧
      evalWith Heap.step f.env h (ops ++ [.read z]) = some (out.env,{k with acc := n}) := by
  obtain ⟨s,bound,outside,_⟩ := borrowed_live ok (List.mem_append_right _ listed)
  obtain ⟨k,_,ran,_,_,res,live⟩ := returned wf entry ok seen
  obtain ⟨held,_,age⟩ := res.kept z s bound outside
  obtain ⟨n,data⟩ := Option.isSome_iff_exists.mp ((live s).mpr (.inr ⟨z,bound,outside⟩))
  refine ⟨s,k,n,bound,held,age,ran,data,?_⟩
  rw [eval_append,ran]
  simp [evalWith,lower,resolve,held,execute,Heap.step,Heap.lookup,data,Heap.applyAt]

-- 调用者只用公共出口表检查后段一次，实际执行沿用所选分支留下的堆。
theorem resume {tail : List Instr} {last : Frame []}
    (wf : NoFuture h) (entry : project h = f.table)
    (ok : link f arg ret path shared excl = some (out,code)) (seen : Observe code ops (some .caller))
    (after : out.advance tail = some last) :
    ∃ k, evalWith Heap.step f.env h (ops ++ tail) = some (last.env,k) ∧
      project k = last.table ∧ OwnOK last.env (project k) ∧ NoFuture k := by
  obtain ⟨mid,_,ran,proj,safe,_⟩ := returned wf entry ok seen
  have typed := Frame.advance_iff.mp after
  rw [← proj] at typed
  obtain ⟨owns,k,done,final,valid⟩ := Owner.sound safe (proj.symm ▸ out.owns) typed
  refine ⟨k,?_,final,final.symm ▸ owns,valid⟩
  rw [eval_append,ran]
  exact done

end SHITalgebra.Owner.StackCall
