import SHITalgebra.Derived.L1.L1Resume
import SHITalgebra.Core.Call.StackCall

/-! 已解析的多参数直接调用。调用点将形参替换为实参名，局部名已消除遮蔽。
    共享参数可以重复，所有权参数进入本次调用的清理名单。 -/
namespace SHITalgebra.L1.Direct
open Owner Creation Bundle
open Aggregate (Value leaves)
open Unwind (Context)

structure Site where
  shared : List Name := []
  owned : Value := .plain
  body : List Event := []
  result : Value := .plain
  into : Value := .plain

def Site.head (a : Site) := a.body.map Event.instr
def Site.locals (a : Site) := (leaves a.owned ++ bindings a.head).eraseDups
def Site.fields (a : Site) := (Unwind.connect a.result a.into).getD []
def Site.source (a : Site) := a.head ++ moves a.fields
def Site.boundary (a : Site) (st : State) : Call.Boundary := ⟨.plain,a.owned,st.history.links⟩

def keep (st : State) (a : Site) : Env :=
  fun x => if x ∈ leaves a.owned then none else st.env x

def reserved (st : State) (a : Site) (s : Slot) :=
  st.table.live s && !(leaves a.owned).any (fun x => st.env x == some s)

-- 先检查全部实参，包括函数体没有读到的名字。不能只移走保留资源的分配器。
def Ready (st : State) (a : Site) : Prop :=
  (leaves a.owned).Nodup ∧ (∀ x ∈ leaves a.owned, st.env x ≠ none) ∧
  (∀ x ∈ a.shared, keep st a x ≠ none) ∧
  ∀ e ∈ st.history.links, reserved st a e.1 = true → reserved st a e.2 = true

instance (st : State) (a : Site) : Decidable (Ready st a) := by
  unfold Ready
  infer_instance

-- alloc 的提供者在擦除为 create 后不可见，在此单独核对它的使用权限。
def providerOK (st : State) (a : Site) : Event → Bool
  | .alloc _ _ _ _ via => (keep st a via).isNone
  | _ => true

def lower (st : State) (a : Site) : Option (State × List Instr) := do
  if Ready st a ∧ a.body.all (providerOK st a) = true then
    let fs ← Unwind.connect a.result a.into
    let mid ← scan st a.body
    let (out,tail) ← Unwind.unwind mid a.locals fs
    let ops := a.head ++ tail
    if ops.all (StackCall.access (keep st a) a.shared []) then return (out,ops)
    else none
  else none

variable {st mid out : State} {a : Site} {ops tail : List Instr} {ns : List Name}
  {f : E.State} {h : Heap}

theorem lowered (pass : lower st a = some (out,ops)) :
    Ready st a ∧ a.body.all (providerOK st a) = true ∧
    Unwind.connect a.result a.into = some a.fields ∧
    ops.all (StackCall.access (keep st a) a.shared []) = true ∧
    ∃ mid tail, scan st a.body = some mid ∧
      Unwind.unwind mid a.locals a.fields = some (out,tail) ∧ ops = a.head ++ tail := by
  unfold lower at pass
  split at pass
  case isFalse => contradiction
  rename_i gate
  obtain ⟨fs,shape,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨m,scanOK,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨q,xs⟩,clean,done⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at done
  split at done
  case isFalse => contradiction
  cases done
  have eq : a.fields = fs := by simp [Site.fields,shape]
  rw [eq]
  exact ⟨gate.1,gate.2,shape,by assumption,m,xs,scanOK,clean,rfl⟩

theorem separate (ctx : Context st ns f) (pass : lower st a = some (out,ops)) :
    Call.Separate f (a.boundary st) ∧ StackCall.Ready f a.owned a.shared [] := by
  obtain ⟨once,live,shared,edges⟩ := (lowered pass).1
  constructor
  · simp only [Call.Separate,Site.boundary,leaves,List.nil_append,Call.reserved,ctx.env,ctx.table]
    exact ⟨once,live,(valid_iff ..).mpr ctx.good.recorded.valid,edges⟩
  · simp [StackCall.Ready]
    intro x mem
    simpa [StackCall.retained,ctx.env,keep,Option.isSome_iff_ne_none] using shared x mem

theorem source_unwind {fs : Fields} (clean : Unwind.unwind st ns fs = some (out,ops)) :
    Resume.source ops = moves fs := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp clean
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have noFree (fs : Fields) : Resume.source (moves fs) = moves fs := by
    induction fs with
    | nil => rfl
    | cons pair rest ih => cases pair; simp [Resume.source,moves] at ih ⊢; exact ih
  have erased (env : Env) (names : List Name) : Resume.source (cleanup env names) = [] := by
    induction names generalizing env with
    | nil => rfl
    | cons x names ih =>
      cases hx : env x <;> simp [Resume.source,cleanup,hx] at ih ⊢ <;> apply ih
  rw [Resume.source_append,noFree,erased,List.append_nil]

theorem source (pass : lower st a = some (out,ops)) : Resume.source ops = a.source := by
  obtain ⟨_,_,_,_,_,_,_,clean,rfl⟩ := lowered pass
  rw [Resume.source_append,source_unwind clean]
  unfold Site.head
  rw [Resume.source_events]
  rfl

-- 只退出被调者。其余外层绑定与返回包一起进入后段。
theorem advance (ctx : Context st ns f) (pass : lower st a = some (out,ops)) :
    ∃ g, Context out (ns ++ leaves a.into) g ∧ f.advance ops = some g := by
  obtain ⟨_,_,shape,_,m,_,scanOK,clean,rfl⟩ := lowered pass
  obtain ⟨_,inner,head⟩ := Unwind.enter ctx scanOK
  obtain ⟨typed,_,_,_,done⟩ := Unwind.bridge inner.good clean
  obtain ⟨heap,wf,proj⟩ := inner.heap
  obtain ⟨good,origin,_⟩ := finish_sound inner.good wf proj done
  have cover : ∀ x s, out.env x = some s → x ∈ ns ++ leaves a.into := by
    intro x s hit
    rcases origin x s hit with result | ⟨outside,bound⟩
    · rw [(Unwind.connected shape).2] at result
      exact List.mem_append_right _ result
    · have prior := List.mem_append.mp (inner.live x s bound)
      exact List.mem_append_left _ (prior.resolve_right fun bad =>
        outside (by simp [Site.locals,Site.head,bad]))
  obtain ⟨_,next,tail⟩ := Unwind.advance inner good typed cover
  exact ⟨_,next,Target.cat head tail⟩

theorem protected_access {x : Name} {s : Slot} {i : Instr}
    (preserve : keep st a x = some s) (ok : StackCall.access (keep st a) a.shared [] i = true) :
    Borrow.Protect x true i ∧ (x ∈ Call.names i → i = .read x ∧ x ∈ a.shared) := by
  by_cases touched : x ∈ Call.names i
  · have denied : Call.allowed (keep st a) [] i ≠ true := by
      intro yes
      have gate := List.all_eq_true.mp yes x touched
      simp [preserve] at gate
    cases i <;> simp [StackCall.access,denied,SharedCall.accepts,Call.names,Borrow.Protect]
      at ok touched ⊢ <;> grind
  · cases i <;> simp [Call.names,Owner.touched,Borrow.Protect] at touched ⊢ <;> grind

theorem guarded {x : Name} {s : Slot} (ctx : Context st ns f)
    (pass : lower st a = some (out,ops)) (bound : f.env x = some s)
    (outside : x ∉ leaves a.owned) {i : Instr} (mem : i ∈ ops) :
    Borrow.Protect x true i ∧ (x ∈ Call.names i → i = .read x ∧ x ∈ a.shared) := by
  have preserve : keep st a x = some s := by simp [keep,outside,← ctx.env,bound]
  exact protected_access preserve (List.all_eq_true.mp (lowered pass).2.2.2.1 i mem)

theorem prefix_safe {part : List Instr} (ctx : Context st ns f)
    (pass : lower st a = some (out,ops)) (wf : NoFuture h) (entry : project h = f.table)
    (pre : List.IsPrefix part ops) :
    ∃ env k, evalWith Heap.step f.env h part = some (env,k) ∧ OwnOK env (project k) ∧
      NoFuture k ∧ Call.Intact f (a.boundary st) h env k := by
  obtain ⟨_,_,step⟩ := advance ctx pass
  have full := Frame.advance_iff.mp step
  obtain ⟨rest,eq⟩ := pre
  rw [← eq,eval_append] at full
  obtain ⟨⟨e,t⟩,typed,_⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨k,ran,_,safe⟩ := Call.stable_protected (d := a.boundary st) wf entry typed
    (fun _ _ bound outside _ mem => (guarded ctx pass bound outside
      (eq ▸ List.mem_append_left rest mem)).1)
  exact ⟨e,k,ran,safe⟩

theorem shared_intact {part : List Instr} {x : Name} (ctx : Context st ns f)
    (pass : lower st a = some (out,ops)) (wf : NoFuture h) (entry : project h = f.table)
    (listed : x ∈ a.shared) (pre : List.IsPrefix part ops) :
    ∃ env k s, evalWith Heap.step f.env h part = some (env,k) ∧ f.env x = some s ∧
      env x = some s ∧ k.epoch s = h.epoch s ∧ k.data s = h.data s := by
  have avail := (lowered pass).1.2.2.1 x listed
  have outside : x ∉ leaves a.owned := by intro mem; simp [keep,mem] at avail
  obtain ⟨s,bound⟩ := Option.ne_none_iff_exists'.mp
    (show f.env x ≠ none by simpa [ctx.env,keep,outside] using avail)
  obtain ⟨env,k,ran,_,_,intact⟩ := prefix_safe ctx pass wf entry pre
  exact ⟨env,k,s,ran,bound,intact x s bound ((Call.reserved_iff bound).mpr outside)⟩

-- 在调用体结束时划分两类资源。结果字段移动到外层，其余局部实例在本次出口释放。
theorem delivered (ctx : Context st ns f) (pass : lower st a = some (out,ops))
    (wf : NoFuture h) (entry : project h = f.table) :
    ∃ m before k, scan st a.body = some m ∧
      evalWith Heap.step st.env h a.head = some (m.env,before) ∧
      evalWith Heap.step st.env h ops = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧
      ResultExit.Delivered m before a.locals a.fields out k := by
  obtain ⟨_,_,_,_,m,_,scanned,clean,rfl⟩ := lowered pass
  obtain ⟨ok,typed⟩ := scan_sound ctx.good scanned
  rw [ctx.table] at entry
  have owns := ctx.good.owns
  rw [← entry] at owns typed
  obtain ⟨_,before,head,same,safe⟩ := Owner.sound wf owns typed
  obtain ⟨_,k,tail,post⟩ := Unwind.delivered ok safe same clean
  change evalWith Heap.step st.env h a.head = _ at head
  exact ⟨m,before,k,scanned,head,by rw [eval_append,head]; exact tail,post⟩

-- 名字不同也要给出槽位级结论。共享参数之间不要求互异。
theorem disjoint (ctx : Context st ns f) (pass : lower st a = some (out,ops)) :
    ((leaves a.owned).map f.env).Nodup ∧
    ∀ x ∈ a.shared, ∀ y ∈ leaves a.owned, f.env x ≠ f.env y := by
  obtain ⟨once,live,shared,_⟩ := (lowered pass).1
  have bound (x) (mem : x ∈ leaves a.owned) : ∃ s, f.env x = some s := by
    rw [ctx.env]
    exact Option.ne_none_iff_exists'.mp (live x mem)
  constructor
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ once
    intro x y hx _ ne eq
    obtain ⟨s,hit⟩ := bound x hx
    exact ne (f.owns.unique hit (eq.symm.trans hit))
  · intro x hx y hy eq
    obtain ⟨s,hit⟩ := bound y hy
    have same : x = y := f.owns.unique (eq.trans hit) hit
    subst y
    exact shared x hx (by simp [keep,hy])

-- 所有入口所有者的旧名都退出。对外只暴露匹配成功的结果名和原来保留的绑定。
theorem names (ctx : Context st ns f) (pass : lower st a = some (out,ops)) :
    (∀ x ∈ leaves a.owned, out.env x = none) ∧
    ∀ y s, out.env y = some s → y ∈ leaves a.into ∨
      (y ∉ leaves a.owned ∧ st.env y = some s) := by
  obtain ⟨heap,wf,entry⟩ := ctx.heap
  obtain ⟨m,_,_,scanned,_,_,_,_,gone,_⟩ := delivered ctx pass wf (entry.trans ctx.table.symm)
  have inner (x) (mem : x ∈ leaves a.owned) : x ∈ a.locals := by simp [Site.locals,mem]
  refine ⟨fun x mem => gone x (inner x mem),?_⟩
  obtain ⟨_,_,shape,_,_,_,other,clean,_⟩ := lowered pass
  rw [scanned] at other
  cases other
  obtain ⟨_,midCtx,_⟩ := Unwind.enter ctx scanned
  obtain ⟨k,safe,same⟩ := midCtx.heap
  obtain ⟨_,_,_,_,done⟩ := Unwind.bridge midCtx.good clean
  have origin := (finish_sound midCtx.good safe same done).2.1
  intro y s hit
  rcases origin y s hit with result | ⟨outside,bound⟩
  · exact .inl (by rwa [← (Unwind.connected shape).2])
  · obtain ⟨⟨_,_⟩,lo,tail⟩ := Option.bind_eq_some_iff.mp (scan_sound ctx.good scanned).2
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have prior := binding_origin lo bound
    exact .inr ⟨fun mem => outside (inner y mem),
      prior.resolve_left (fun mem => outside (by simp [Site.locals,Site.head,mem]))⟩

end SHITalgebra.L1.Direct
