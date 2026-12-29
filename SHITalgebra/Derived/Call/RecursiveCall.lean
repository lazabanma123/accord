import SHITalgebra.Derived.Call.RecursiveArg
import SHITalgebra.Core.Call.Call

/-! 把递归组的一份独占参数接到普通调用者。分离与重组是逻辑投影，
只处理无活底层别名的整槽和固定的依赖边。挂起期间不执行调用者。 -/
namespace SHITalgebra.Owner.RecursiveCall
open RecursiveArg (Arg Held)
open Recursion (Group)

structure Site where
  name : Name
  keep : Aggregate.Value := .plain
  links : Bundle.Links := []

def Site.boundary (p : Site) : Call.Boundary := ⟨p.keep,.owned p.name,p.links⟩

-- 静态入口只看名字、权限、存活和依赖，载荷和世代只在参考执行中出现。
def prepare (f : Frame []) (loans : Borrow.Loans) (p : Site) : Option Slot :=
  if loans.available p.name ∧ Call.Separate f p.boundary then f.env p.name else none

def isolate (h : Heap) (s : Slot) : Arg :=
  ⟨put empty 0 (some s),
    {data := put (fun _ => none) s (h.data s), epoch := put (fun _ => 0) s (h.epoch s)}⟩

def waiting (f : Frame []) (h : Heap) (x : Name) (s : Slot) : Arg :=
  ⟨put f.env x none,{h with data := put h.data s none}⟩

def restore (rest : Heap) (s : Slot) (v : Nat) : Heap :=
  {rest with data := put rest.data s (some v)}

-- 执行前缀耗尽和真正返回必须分开。仅在弹空栈时把当前值交回外部。
inductive Outcome (n : Nat) where
  | paused (caller : Arg) (active : RecursiveArg.State n)
  | returned (caller : Arg)

def invoke {n : Nat} (g : Group n) (j : Fin n) (f : Frame []) (h : Heap)
    (loans : Borrow.Loans) (p : Site) (bits : List Bool) : Option (Outcome n) := do
  let s ← prepare f loans p
  let rest := waiting f h p.name s
  let last ← RecursiveArg.run g j (isolate h s) bits
  if last.stack.isEmpty then
    let v ← last.arg.heap.data s
    return .returned ⟨f.env,restore rest.heap s v⟩
  else return .paused rest last

variable {n : Nat} {g : Group n} {f : Frame []} {h : Heap} {p : Site}
  {l : Borrow.Loans} {x : Name} {s : Slot}

theorem prepared (site : prepare f l p = some s) :
    l.available p.name = true ∧ Call.Separate f p.boundary ∧ f.env p.name = some s := by
  unfold prepare at site
  split at site
  · rename_i hp
    exact ⟨hp.1,hp.2,site⟩
  · contradiction

theorem isolated (entry : project h = f.table) (src : f.env x = some s) :
    Held (isolate h s) 0 s (h.epoch s) ∧ (isolate h s).heap.data s = h.data s ∧
    ∀ r, r ≠ s → (isolate h s).heap.data r = none := by
  have live := (f.owns.cover s).mpr ⟨x,src⟩
  rw [← entry] at live
  change (h.data s).isSome = true at live
  refine ⟨⟨⟨?_,?_⟩,?_,by simp [isolate,put],?_,by simp [isolate,put]⟩,
    by simp [isolate,put],fun r ne => by simp [isolate,put,ne]⟩
  · intro r
    by_cases eq : r = s
    · subst r; simp [project,isolate,put,empty,live]
    · simp [project,isolate,put,empty,eq,Ne.symm eq]
  · intro a b r ha hb
    simp [isolate,put,empty] at ha hb
    exact ha.1.trans hb.1.symm
  · intro z r k absent
    cases absent
  · intro r ne; simp [isolate,put,empty,ne]

-- 这里只隐藏选择的名字和载荷，不推进世代，未执行 F。
theorem suspended (entry : project h = f.table) (src : f.env x = some s) :
    let rest := waiting f h x s
    OwnOK rest.env (project rest.heap) ∧ rest.env x = none ∧ rest.heap.data s = none ∧
    rest.heap.epoch = h.epoch ∧ (∀ y, y ≠ x → rest.env y = f.env y) ∧
    (∀ r, r ≠ s → rest.heap.data r = h.data r) := by
  have own : OwnOK f.env (project h) := entry.symm ▸ f.owns
  refine ⟨⟨?_,?_⟩,by simp [waiting,put],by simp [waiting,put],rfl,
    fun y ne => by simp [waiting,put,ne],fun r ne => by simp [waiting,put,ne]⟩
  · intro r
    by_cases eq : r = s
    · subst r
      constructor
      · simp [project,waiting,put]
      · rintro ⟨y,bound⟩
        by_cases same : y = x
        · simp [waiting,put,same] at bound
        · simp [waiting,put,same] at bound
          exact (same (own.unique bound src)).elim
    · have outside : (project (waiting f h x s).heap).live r = (project h).live r := by
        simp [waiting,project,put,eq]
      rw [outside,own.cover]
      constructor
      · rintro ⟨y,bound⟩
        have ne : y ≠ x := by rintro rfl; simp [src,Ne.symm eq] at bound
        exact ⟨y,by simp [waiting,put,ne,bound]⟩
      · rintro ⟨y,bound⟩
        by_cases ne : y = x
        · simp [waiting,put,ne] at bound
        exact ⟨y,by simpa [waiting,put,ne] using bound⟩
  · intro y z r hy hz
    simp only [waiting,put] at hy hz
    split at hy <;> split at hz <;> first | contradiction | exact own.unique hy hz

-- 重组等价于在原调用者上进行一次普通写入。借此沿用 Call.stable 的隔离结论。
theorem restored (wf : NoFuture h) (entry : project h = f.table)
    (site : prepare f l p = some s) (v : Nat) :
    let k := restore (waiting f h p.name s).heap s v
    evalWith Heap.step f.env h [.write p.name v] = some (f.env,k) ∧
    project k = f.table ∧ OwnOK f.env (project k) ∧ NoFuture k ∧
    Call.Intact f p.boundary h f.env k ∧ k.data s = some v ∧ k.epoch = h.epoch ∧
    (∀ r, r ≠ s → k.data r = h.data r) := by
  obtain ⟨_,_,src⟩ := prepared site
  have live := (f.owns.cover s).mpr ⟨p.name,src⟩
  have typed : evalWith Table.step f.env f.table [.write p.name v] = some (f.env,f.table) := by
    simp [evalWith,lower,resolve,src,execute,Table.step,Table.lookup,live,Table.applyAt]
  obtain ⟨out,ran,proj,owns,safe,intact⟩ := Call.stable (d := p.boundary) wf entry typed (by
    intro z r bound away i hi
    simp [Site.boundary,Aggregate.leaves] at away
    simp at hi
    subst i
    simp [Call.names,away])
  rw [← entry] at live
  obtain ⟨prior,data⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  have overwrite : put (put h.data s none) s (some v) = put h.data s (some v) := by
    funext r
    by_cases eq : r = s <;> simp [put,eq]
  have written : evalWith Heap.step f.env h [.write p.name v] =
      some (f.env,restore (waiting f h p.name s).heap s v) := by
    simp [evalWith,lower,resolve,src,execute,Heap.step,Heap.lookup,data,Heap.applyAt,
      restore,waiting,overwrite]
  rw [written] at ran
  cases ran
  exact ⟨written,proj,owns,safe,intact,by simp [restore,put],rfl,
    fun r ne => by simp [restore,waiting,put,ne]⟩

variable {j : Fin n} {bits : List Bool}

-- 任意有限前缀。栈未空时只留下被遮去一个槽的调用者，不能提前提交。
theorem prefix_sound (checked : RecursiveArg.checkGroup g = true)
    (entry : project h = f.table) (site : prepare f l p = some s)
    (j : Fin n) (bits : List Bool) :
    ∃ last, RecursiveArg.run g j (isolate h s) bits = some last ∧
      RecursiveArg.Valid last s (h.epoch s) ∧
      ((last.stack ≠ [] ∧
        invoke g j f h l p bits = some (.paused (waiting f h p.name s) last)) ∨
       (last.stack = [] ∧ ∃ v, last.arg.heap.data s = some v ∧
        invoke g j f h l p bits =
          some (.returned ⟨f.env,restore (waiting f h p.name s).heap s v⟩))) := by
  have src := (prepared site).2.2
  obtain ⟨last,ran,valid,done⟩ := RecursiveArg.group_sound checked j (isolated entry src).1 bits
  refine ⟨last,ran,valid,?_⟩
  cases eq : last.stack with
  | nil =>
    obtain ⟨_,_,v,data⟩ := done eq
    exact .inr ⟨rfl,v,data,by simp [invoke,site,ran,eq,data]⟩
  | cons a tail =>
    exact .inl ⟨by simp,by simp [invoke,site,ran,eq]⟩

-- 暂停时，两个视图没有共同的活槽。递归侧只拥有参数。
theorem paused {rest : Arg} {st : RecursiveArg.State n}
    (checked : RecursiveArg.checkGroup g = true) (entry : project h = f.table)
    (site : prepare f l p = some s) (ran : invoke g j f h l p bits = some (.paused rest st)) :
    rest.env p.name = none ∧ rest.heap.data s = none ∧
    OwnOK rest.env (project rest.heap) ∧
    (∀ r, r ≠ s → rest.heap.data r = h.data r) ∧
    RecursiveArg.Held st.arg st.stack.length s (h.epoch s) ∧ st.arg.env 0 = none ∧
    (∀ r, st.arg.heap.data r ≠ none → rest.heap.data r = none) := by
  obtain ⟨last,_,valid,split⟩ := prefix_sound checked entry site j bits
  rcases split with ⟨nonempty,eq⟩ | ⟨_,_,_,eq⟩
  · rw [eq] at ran
    cases ran
    obtain ⟨own,gone,hidden,_,_,outside⟩ := suspended entry (prepared site).2.2
    have depth : 0 ≠ st.stack.length := fun h => nonempty (List.length_eq_zero_iff.mp h.symm)
    refine ⟨gone,hidden,own,outside,valid.1,valid.1.alone 0 depth,?_⟩
    intro r live
    have occupied : (project st.arg.heap).live r = true := by
      cases data : st.arg.heap.data r <;> simp [data,project] at live ⊢
    obtain ⟨z,bound⟩ := (valid.1.owns.cover r).mp occupied
    have same : z = st.stack.length := by
      by_cases hz : z = st.stack.length
      · exact hz
      simp [valid.1.alone z hz] at bound
    rw [same,valid.1.atDepth] at bound
    cases bound
    exact hidden
  · rw [eq] at ran; cases ran

variable {out : Arg}

-- 写回值必须来自本次递归真正返回时的参数，而非入口快照。
theorem returned (wf : NoFuture h) (entry : project h = f.table)
    (checked : RecursiveArg.checkGroup g = true) (site : prepare f l p = some s)
    (ran : invoke g j f h l p bits = some (.returned out)) :
    out.env = f.env ∧ project out.heap = f.table ∧ OwnOK out.env (project out.heap) ∧
    NoFuture out.heap ∧ Call.Intact f p.boundary h out.env out.heap ∧
    out.heap.epoch = h.epoch ∧ (∀ r, r ≠ s → out.heap.data r = h.data r) ∧
    ∃ last v, RecursiveArg.run g j (isolate h s) bits = some last ∧ last.stack = [] ∧
      last.arg.heap.data s = some v ∧ out.heap.data s = some v ∧
      evalWith Heap.step f.env h [.write p.name v] = some (out.env,out.heap) := by
  obtain ⟨last,exec,_,split⟩ := prefix_sound checked entry site j bits
  rcases split with ⟨_,eq⟩ | ⟨done,v,data,eq⟩
  · rw [eq] at ran; cases ran
  · rw [eq] at ran
    cases ran
    obtain ⟨write,proj,owns,safe,intact,value,epoch,other⟩ := restored wf entry site v
    exact ⟨rfl,proj,owns,safe,intact,epoch,other,last,v,exec,done,data,value,write⟩

theorem kept_tree (wf : NoFuture h) (entry : project h = f.table)
    (checked : RecursiveArg.checkGroup g = true) (site : prepare f l p = some s)
    (ran : invoke g j f h l p bits = some (.returned out)) (leaf : x ∈ Aggregate.leaves p.keep) :
    ∃ t, f.env x = some t ∧ out.env x = some t ∧ out.heap.epoch t = h.epoch t ∧
      out.heap.data t = h.data t ∧ ∀ r, Bundle.Needs p.links t r →
        ∃ y, f.env y = some r ∧ out.env y = some r ∧ out.heap.epoch r = h.epoch r ∧
          out.heap.data r = h.data r := by
  obtain ⟨_,_,_,_,intact,_⟩ := returned wf entry checked site ran
  exact Call.protected_tree (prepared site).2.1 intact leaf

-- 后续检查仍从调用点原有资源表继续，不需要再看函数体。
theorem continuation {code : List Instr} {env : Env} {t : Table}
    (wf : NoFuture h) (entry : project h = f.table)
    (checked : RecursiveArg.checkGroup g = true) (site : prepare f l p = some s)
    (ran : invoke g j f h l p bits = some (.returned out))
    (pass : evalWith Table.step f.env f.table code = some (env,t)) :
    OwnOK env t ∧ ∃ k, evalWith Heap.step out.env out.heap code = some (env,k) ∧
      project k = t ∧ NoFuture k := by
  obtain ⟨names,proj,owns,safe,_⟩ := returned wf entry checked site ran
  exact Owner.sound safe owns (by rw [names,proj]; exact pass)

-- 从同一段入口代码产生静态表和参考堆，避免额外假设两者恰好对齐。
theorem from_setup {setup : List Instr} (init : Frame.start.advance setup = some f)
    (checked : RecursiveArg.checkGroup g = true) (site : prepare f l p = some s)
    (j : Fin n) (bits : List Bool) :
    ∃ h result, Owner.run setup = some (f.env,h) ∧
      invoke g j f h l p bits = some result ∧
      match result with
      | .paused rest st => rest.env p.name = none ∧ rest.heap.data s = none ∧
          RecursiveArg.Held st.arg st.stack.length s (h.epoch s)
      | .returned caller => caller.env = f.env ∧ project caller.heap = f.table ∧
          NoFuture caller.heap ∧ Call.Intact f p.boundary h caller.env caller.heap ∧
          caller.heap.epoch = h.epoch ∧ ∀ r, r ≠ s → caller.heap.data r = h.data r := by
  obtain ⟨_,heap,ran,entry,wf⟩ := Owner.sound (h := {}) (by intro a r k h; cases h)
    empty_ok (Frame.advance_iff.mp init)
  obtain ⟨last,_,_,cases⟩ := prefix_sound checked entry site j bits
  rcases cases with ⟨_,pass⟩ | ⟨_,_,_,pass⟩
  · obtain ⟨gone,hidden,_,_,held,_⟩ := paused checked entry site pass
    exact ⟨heap,_,ran,pass,gone,hidden,held⟩
  · obtain ⟨names,proj,_,safe,intact,epochs,others,_⟩ := returned wf entry checked site pass
    exact ⟨heap,_,ran,pass,names,proj,safe,intact,epochs,others⟩

end SHITalgebra.Owner.RecursiveCall
