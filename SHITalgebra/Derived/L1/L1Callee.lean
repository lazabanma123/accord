import SHITalgebra.Derived.L1.L1Control

/-! 多参数函数的内部控制流。每个 return 只退出被调者，按返回标签接上调用者
    的后段。被调者的临时资源按本条路径的实际创建记录清理。 -/
namespace SHITalgebra.L1.Callee
open Owner Creation Bundle
open Owner.Aggregate (Value leaves)
open Owner.Dispatch (Tag Cases)
open Unwind (Piece Handler Context)
open Loop (Body Route Exit EdgesAt)
open E.Capability (Key Trace)

-- 返回交接只依赖参数与目标布局，函数体和后段可以使用不同阶段的语法树。
structure ArmF (β : Type) where
  into : Value
  rest : β

structure SiteF (β : Type) where
  shared : List Name := []
  owned : Value := .plain
  body : β
  arms : Cases (ArmF β)

abbrev Arm := ArmF Body
abbrev Site := SiteF Body

variable {β : Type}

def SiteF.args (a : SiteF β) : Direct.Site := {shared := a.shared, owned := a.owned}

def access (st : State) (a : SiteF β) :=
  StackCall.access (Direct.keep st a.args) a.shared []

-- 嵌套直接调用还须核对其接口和分配器来源，不能只检查擦除后的指令。
def allowed (st : State) (a : Site) : Body → Bool
  | .leave _ => true
  | .step es rest =>
    es.all (Direct.providerOK st a.args) && (es.map Event.instr).all (access st a) &&
      allowed st a rest
  | .direct child rest =>
    (leaves child.owned).all (fun x => (Direct.keep st a.args x).isNone) &&
    child.shared.all (fun x => access st a (.read x)) &&
    child.body.all (Direct.providerOK st a.args) && child.source.all (access st a) &&
    allowed st a rest
  | .branch x l r | .loop x l r =>
    access st a (.read x) && allowed st a l && allowed st a r
  | .scope inner next => allowed st a inner && allowed st a next

def locals (st : State) (a : SiteF β) (ns : List Name) :=
  (ns.filter fun x => (Direct.keep st a.args x).isNone).eraseDups

-- 未移交的入口绑定留在调用者。结果只可来自本次移交的参数或局部创建的资源。
def handoff (st : State) (outer : List Name) (a : SiteF β) (t : Tag) (v : Value)
    (mid : State) (ns : List Name) : Option (State × List Instr) := do
  let fields ← Unwind.connect v (a.arms.get t).into
  let (out,ops) ← Unwind.unwind mid (locals st a ns) fields
  if ops.all (access st a) &&
      outer.all (fun x => (Direct.keep st a.args x).isNone || out.env x == st.env x)
    then return (out,ops)
    else none

def resume {α : Type} (st : State) (outer : List Name) (a : Site)
    (k : Loop.KontAt α) : Loop.KontAt α
  | .jump _, _, _ => none
  | .ret t v, mid, ns => do
    let (out,ops) ← handoff st outer a t v mid ns
    let arm := a.arms.get t
    return Loop.prepend ops (← Loop.emit out (ns ++ leaves arm.into) k arm.rest)

def emit {α : Type} (st : State) (outer : List Name) (a : Site)
    (k : Loop.KontAt α) : Option (EdgesAt α) :=
  if Direct.Ready st a.args ∧ allowed st a a.body = true then
    Loop.emit st outer (resume st outer a k) a.body
  else none

structure Program where
  setup : List Event
  call : Site

def Program.ops (p : Program) := p.setup.map Event.instr

def compile (host : List Key) (hs : Cases Handler) (p : Program) : Option Piece := do
  let st ← scan {} p.setup
  let edges ← emit st (bindings p.ops) p.call (Control.finish host hs)
  return (Piece.block p.ops).seq (← edges ())

variable {α : Type} {st mid out : State} {outer ns : List Name} {a : Site} {t : Tag}
  {v : Value} {f g : E.State} {xs ys ops : List Instr} {k : Loop.KontAt α}
  {edges : EdgesAt α} {host : List Key} {hs : Cases Handler} {p : Program} {piece : Piece}

theorem handed {a : SiteF β} (pass : handoff st outer a t v mid ns = some (out,ops)) :
    (∃ fields, Unwind.connect v (a.arms.get t).into = some fields ∧
      Unwind.unwind mid (locals st a ns) fields = some (out,ops)) ∧
    ops.all (access st a) = true ∧
    ∀ x ∈ outer, Direct.keep st a.args x ≠ none → out.env x = st.env x := by
  obtain ⟨fields,shape,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_,_⟩,clean,eq⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i ok
  cases eq
  obtain ⟨accessOK,kept⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨⟨_,shape,clean⟩,accessOK,?_⟩
  intro x mem present
  simpa [present] using List.all_eq_true.mp kept x mem

theorem advance {a : SiteF β} (ctx : Context mid ns f)
    (pass : handoff st outer a t v mid ns = some (out,ops)) :
    ∃ g, Context out (ns ++ leaves (a.arms.get t).into) g ∧ f.advance ops = some g := by
  obtain ⟨⟨_,shape,clean⟩,_⟩ := handed pass
  obtain ⟨typed,_,_,_,done⟩ := Unwind.bridge ctx.good clean
  obtain ⟨h,wf,proj⟩ := ctx.heap
  obtain ⟨ok,origin,_⟩ := finish_sound ctx.good wf proj done
  apply Unwind.advance ctx ok typed
  intro x s hit
  rcases origin x s hit with result | prior
  · rw [(Unwind.connected shape).2] at result
    exact List.mem_append_right _ result
  · exact List.mem_append_left _ (ctx.live x s prior.2)

theorem resumed {target : α → E.State} (good : Loop.GoodAt host target k) :
    Loop.GoodAt host target (resume st outer a k) := by
  intro m names frame r d ctx pass
  cases d with
  | jump => contradiction
  | ret =>
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,next,step⟩ := advance ctx call
    exact Loop.prefixed step (Loop.emitted next good tail)

theorem accepted (pass : emit st outer a k = some edges) :
    Direct.Ready st a.args ∧ allowed st a a.body = true ∧
    Loop.emit st outer (resume st outer a k) a.body = some edges := by
  unfold emit at pass
  split at pass
  · rename_i ok; exact ⟨ok.1,ok.2,pass⟩
  · contradiction

theorem emitted {target : α → E.State} (ctx : Context st outer f)
    (good : Loop.GoodAt host target k) (pass : emit st outer a k = some edges) :
    Loop.ReadyAt host target f edges :=
  Loop.emitted ctx (resumed good) (accepted pass).2.2

theorem checked (pass : compile host hs p = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,setup,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,compiled,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,edge,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,ctx,head⟩ := Unwind.enter Unwind.start setup
  have tail := emitted ctx Control.finish_ok compiled () _ edge
  have ok := (Unwind.block_checked head).seq tail
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

theorem route_allowed {body : Body} {d : Exit} (ok : allowed st a body = true)
    (path : Route body xs d) : xs.all (access st a) = true := by
  induction path <;> simp only [allowed,Bool.and_eq_true,List.all_append,List.all_cons,
    List.all_nil] at * <;> grind

-- 源轨迹抹去了自动 free。若保留名在出口仍有绑定，且其间没有任何指令
-- 可以重新绑定它，则它在内部也不可能被自动释放。
private theorem never_freed {x : Name} {s : Slot}
    (step : f.advance ops = some g) (bound : g.env x = some s)
    (safe : ∀ i ∈ Resume.source ops, Borrow.Protect x true i) : Instr.free x ∉ ops := by
  intro mem
  obtain ⟨front,rest,rfl⟩ := List.append_of_mem mem
  have typed := Frame.advance_iff.mp step
  obtain ⟨⟨env,_⟩,lo,tail⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  rw [lower_append] at lo
  obtain ⟨⟨before,_⟩,_,later⟩ := Option.bind_eq_some_iff.mp lo
  obtain ⟨⟨_,_⟩,after,eq⟩ := Option.bind_eq_some_iff.mp later
  cases eq
  rw [Owner.lower] at after
  obtain ⟨⟨_,_⟩,freed,more⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨⟨_,_⟩,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  cases prev : before x <;> simp [resolve,prev] at freed
  obtain ⟨rfl,rfl⟩ := freed
  have origin := (binding_origin last bound).resolve_right (by simp [put])
  obtain ⟨i,inside,defines⟩ := List.mem_filterMap.mp origin
  have keeps : i ∈ Resume.source (front ++ Instr.free x :: rest) → Borrow.Protect x true i :=
    safe i
  cases i <;> simp [Resume.source,inside,Borrow.Protect] at defines keeps <;> grind

theorem guarded {bodyOps clean : List Instr}
    (ctx : Context st outer f) (last : Context out names g)
    (ok : allowed st a a.body = true) (path : Route a.body xs (.ret t v))
    (src : Resume.source bodyOps = xs) (step : f.advance (bodyOps ++ clean) = some g)
    (exit : handoff st outer a t v mid ns = some (out,clean))
    {x : Name} {s : Slot} (bound : f.env x = some s) (outside : x ∉ leaves a.owned) :
    ∀ i ∈ bodyOps ++ clean, Borrow.Protect x true i := by
  have keep : Direct.keep st a.args x = some s := by
    simp [Direct.keep,SiteF.args,outside,← ctx.env,bound]
  obtain ⟨_,tail,kept⟩ := handed exit
  rw [ctx.env] at bound
  have final : g.env x = some s := by
    rw [last.env,kept x (ctx.live x s bound) (by simp [keep]),bound]
  have safe : ∀ i ∈ Resume.source (bodyOps ++ clean), Borrow.Protect x true i := by
    rw [Resume.source_append,src]
    intro i mem
    apply (Direct.protected_access (i := i) keep _).1
    rcases List.mem_append.mp mem with head | after
    · exact List.all_eq_true.mp (route_allowed ok path) i head
    · exact List.all_eq_true.mp tail i (List.mem_filter.mp after).1
  have absent := never_freed step final safe
  intro i mem
  cases i with
  | free y =>
    change y ≠ x
    rintro rfl
    contradiction
  | _ => exact safe _ (List.mem_filter.mpr ⟨mem,rfl⟩)

-- 调用只捕获自己的 return。未被内层循环处理的跳转不能穿过函数边界。
theorem no_jump {flow : Jump.Flow} (ctx : Context st outer f)
    (pass : emit st outer a k = some edges) (path : Route a.body xs (.jump flow)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := Loop.selected ctx (accepted pass).2.2 path
  contradiction

-- 只断言存在一条有限的抽象返回路径，条件选择不依赖具体数值。
theorem returns (ctx : Context st outer f) (pass : emit st outer a k = some edges) :
    ∃ ops tag value, Route a.body ops (.ret tag value) := by
  obtain ⟨ops,d,path⟩ := Control.route_exists a.body
  cases d with
  | jump => exact (no_jump ctx pass path).elim
  | ret => exact ⟨_,_,_,path⟩

def Located (st : State) (outer : List Name) (f : E.State) (a : Site) (k : Loop.KontAt α)
    (edges : EdgesAt α) (xs : List Instr) (t : Tag) (v : Value) : Prop :=
  ∃ mid ns m bodyOps clean out g next,
    Context mid ns m ∧ Resume.source bodyOps = xs ∧ f.advance bodyOps = some m ∧
    handoff st outer a t v mid ns = some (out,clean) ∧ m.advance clean = some g ∧
    Context out (ns ++ leaves (a.arms.get t).into) g ∧
    Loop.emit out (ns ++ leaves (a.arms.get t).into) k (a.arms.get t).rest = some next ∧
    ∀ i ys ks, Loop.Seen next i ys ks → Loop.Seen edges i (bodyOps ++ clean ++ ys) ks

theorem located (ctx : Context st outer f) (pass : emit st outer a k = some edges)
    (path : Route a.body xs (.ret t v)) : Located st outer f a k edges xs t v := by
  obtain ⟨_,_,_,_,_,inner,src,step,ret,extend⟩ := Loop.selected ctx (accepted pass).2.2 path
  obtain ⟨⟨_,_⟩,exit,more⟩ := Option.bind_eq_some_iff.mp ret
  obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,last,clean⟩ := advance inner exit
  refine ⟨_,_,_,_,_,_,_,_,inner,src,step,exit,clean,last,next,?_⟩
  intro i ys ks seen
  rw [List.append_assoc]
  exact extend i _ _ (seen.add _)

-- 在被调者内部的任一指令后截断，未移交的实例都保留原值和世代。
theorem prefix_safe {h : Heap} (ctx : Context st outer f)
    (pass : emit st outer a k = some edges) (path : Route a.body xs (.ret t v))
    (wf : NoFuture h) (entry : project h = f.table) :
    ∃ bodyOps clean mid ns out, Resume.source bodyOps = xs ∧
      handoff st outer a t v mid ns = some (out,clean) ∧
      ∀ part, List.IsPrefix part (bodyOps ++ clean) →
        ∃ e heap, evalWith Heap.step f.env h part = some (e,heap) ∧
          OwnOK e (project heap) ∧ NoFuture heap ∧ Call.Intact f (a.args.boundary st) h e heap := by
  obtain ⟨_,_,_,_,_,_,_,_,_,src,step,exit,clean,last,_⟩ := located ctx pass path
  have full := Target.cat step clean
  refine ⟨_,_,_,_,_,src,exit,?_⟩
  intro part pre
  obtain ⟨rest,eq⟩ := pre
  have typed := Frame.advance_iff.mp full
  rw [← eq,eval_append] at typed
  obtain ⟨⟨_,_⟩,front,_⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_,ran,_,ok⟩ := Call.stable_protected (d := a.args.boundary st) wf entry front
    (fun _ _ bound outside _ mem => guarded ctx last (accepted pass).2.1 path src full exit
      bound outside _ (eq ▸ List.mem_append_left rest mem))
  exact ⟨_,_,ran,ok⟩

theorem shared_intact {h : Heap} {x : Name} (ctx : Context st outer f)
    (pass : emit st outer a k = some edges) (path : Route a.body xs (.ret t v))
    (wf : NoFuture h) (entry : project h = f.table) (shared : x ∈ a.shared) :
    ∃ s bodyOps clean mid ns out, f.env x = some s ∧ Resume.source bodyOps = xs ∧
      handoff st outer a t v mid ns = some (out,clean) ∧
      ∀ part, List.IsPrefix part (bodyOps ++ clean) →
        ∃ e heap, evalWith Heap.step f.env h part = some (e,heap) ∧
          e x = some s ∧ heap.epoch s = h.epoch s ∧ heap.data s = h.data s := by
  have avail := (accepted pass).1.2.2.1 x shared
  have outside : x ∉ leaves a.args.owned := by intro mem; simp [Direct.keep,mem] at avail
  obtain ⟨s,bound⟩ := Option.ne_none_iff_exists'.mp
    (show f.env x ≠ none by simpa [ctx.env,Direct.keep,outside] using avail)
  obtain ⟨_,_,_,_,_,src,exit,safe⟩ := prefix_safe ctx pass path wf entry
  refine ⟨s,_,_,_,_,_,bound,src,exit,?_⟩
  intro part pre
  obtain ⟨e,heap,ran,_,_,intact⟩ := safe part pre
  exact ⟨e,heap,ran,intact x s bound ((Call.reserved_iff bound).mpr outside)⟩

-- 先回放被调者，再交接载荷，最后回放匹配该标签的调用者后段。
theorem execution {z : Tag} {value : Value} {work : List Instr} {ks : List Key}
    (pass : compile host hs p = some piece)
    (path : Route p.call.body xs (.ret t v))
    (after : Route (p.call.arms.get t).rest ys (.ret z value))
    (use : Run (hs.get z).body work ks) :
    ∃ st mid ns out bodyOps clean rest names before received fields,
      scan {} p.setup = some st ∧ Resume.source bodyOps = xs ∧ Resume.source rest = ys ∧
      Unwind.connect v (p.call.arms.get t).into = some fields ∧
      Owner.run (p.ops ++ bodyOps) = some (mid.env,before) ∧
      Owner.run (p.ops ++ (bodyOps ++ clean)) = some (out.env,received) ∧
      ResultExit.Delivered mid before (locals st p.call ns) fields out received ∧
      Unwind.Complete host piece (hs.get z) value names
        (p.ops ++ ((bodyOps ++ clean) ++ rest)) work ks := by
  obtain ⟨st,setup,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,compiled,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,edge,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,ctx,head⟩ := Unwind.enter Unwind.start setup
  obtain ⟨m,ns,_,bodyOps,clean,out,_,_,inner,src,step,exit,handoffStep,last,next,extend⟩ :=
    located ctx compiled path
  obtain ⟨⟨fields,shape,done⟩,_⟩ := handed exit
  obtain ⟨_,names,_,rest,_,final,src',ran,ret,extend'⟩ := Loop.selected last next after
  obtain ⟨exitPiece,closed,eq⟩ := Option.bind_eq_some_iff.mp ret
  cases eq
  have wf : NoFuture {} := by intro x s gen bad; cases bad
  have called := Target.cat head step
  obtain ⟨_,before,run,proj,safe⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp called)
  rw [inner.env] at run
  rw [inner.table] at proj
  obtain ⟨_,received,handedOff,_,_,delivered⟩ := Unwind.delivered inner.good safe proj done
  have both : Owner.run (p.ops ++ (bodyOps ++ clean)) = some (out.env,received) := by
    unfold Owner.run Program.ops
    rw [← List.append_assoc,eval_append,run]
    exact handedOff
  have all := Target.cat head (Target.cat (Target.cat step handoffStep) ran)
  refine ⟨st,m,ns,out,bodyOps,clean,rest,names.eraseDups,before,received,fields,setup,src,src',shape,
    run,both,delivered,?_⟩
  apply Unwind.complete_from (checked pass) (Resume.dedup final) all closed _ use
  intro tail keys seen
  obtain ⟨_,found,trace⟩ := extend () _ _ (extend' () tail keys ⟨exitPiece,rfl,seen⟩)
  rw [edge] at found
  cases found
  simp only [List.append_assoc] at trace ⊢
  exact Trace.next (ks := []) (.resource .done) trace

end SHITalgebra.L1.Callee
