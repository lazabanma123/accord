import SHITalgebra.Derived.L1.L1Callee
import SHITalgebra.Derived.L1.L1Calls

/-! 多参数相互递归。组内调用沿用同一组已解析形参，局部槽分帧。
    栈顶独占传入的所有者，返回后由上一帧继续。栈清空才进入结构化结果交接。 -/
namespace SHITalgebra.L1.RecGroup
open Owner Creation
open Recursion (Code Group Activation Stack)
open Aggregate (Value leaves)
open Dispatch (Cases Tag)
open Unwind (Handler Piece)
open E.Capability (Key)

variable {n : Nat}

structure Program (n : Nat) where
  base : Callee.Program
  defs : Fin n → Calls.Proc n
  target : Fin n

def Program.group (p : Program n) : Group n := fun j => (p.defs j).lower

def param (a : Direct.Site) (x : Name) :=
  (leaves a.owned).contains x || a.shared.contains x

def permitted (a : Direct.Site) : Event → Bool
  | .read x => param a x
  | .write x _ => (leaves a.owned).contains x
  | _ => false

inductive Access where
  | frame
  | arg (e : Event)
  | denied

def classify (a : Direct.Site) (i : Instr) : Access :=
  if (Call.names i).any (param a) then
    match i with
    | .read x => .arg (.read x)
    | .write x v => .arg (.write x v)
    | _ => .denied
  else .frame

-- 只从帧内检查中擦去参数操作。权限检查仍遍历所有分支和组内所有定义。
def localCode (a : Direct.Site) : Code n → Code n
  | .ret => .ret
  | .call j k => .call j (localCode a k)
  | .branch l r => .branch (localCode a l) (localCode a r)
  | .op i k => match classify a i with
    | .frame => .op i (localCode a k)
    | _ => localCode a k

def rights (a : Direct.Site) : Code n → Bool
  | .ret => true
  | .call _ k => rights a k
  | .branch l r => rights a l && rights a r
  | .op i k => match classify a i with
    | .frame => rights a k
    | .arg e => permitted a e && rights a k
    | .denied => false

def checkGroup (a : Direct.Site) (g : Group n) :=
  Recursion.checkGroup (fun j => localCode a (g j)) &&
    (List.finRange n).all fun j => rights a (g j)

def localFrame (a : Direct.Site) (f : Activation n) : Activation n :=
  {f with code := localCode a f.code}

def Ready (a : Direct.Site) (f : Activation n) :=
  Recursion.Valid (localFrame a f) ∧ rights a f.code = true

def Valid (a : Direct.Site) (s : Stack n) := ∀ f ∈ s, Ready a f

-- 分支由参考执行的选择位给定，读写按实际调用和返回顺序投影。
def run (a : Direct.Site) (g : Group n) (s : Stack n) :
    List Bool → Option (Stack n × List Event)
  | [] => some (s, [])
  | bit :: bits => do
    match s with
    | [] => return ([], [])
    | f :: tail =>
      if let .op i k := f.code then
        match classify a i with
        | .denied => none
        | .arg e => do
          guard (permitted a e)
          let (last,es) ← run a g ({f with code := k} :: tail) bits
          return (last,e :: es)
        | .frame => run a g (← Recursion.tick g bit s) bits
      else run a g (← Recursion.tick g bit s) bits

variable {a : Direct.Site} {g : Group n} {s : Stack n} {f : Activation n}

theorem entry (ok : checkGroup a g = true) (j : Fin n) :
    Ready a ({code := g j} : Activation n) := by
  obtain ⟨locals,allowed⟩ := Bool.and_eq_true_iff.mp ok
  simp at allowed
  exact ⟨Recursion.entry locals j,allowed j⟩

private theorem push (head : Ready a f) (tail : Valid a s) : Valid a (f :: s) := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact head
  · exact tail t mem

private theorem local_step {i : Instr} {k : Code n}
    (checked : checkGroup a g = true) (head : Ready a f) (op : f.code = .op i k)
    (kind : classify a i = .frame) :
    ∃ e h, evalWith Heap.step f.env f.heap [i] = some (e,h) ∧
      Ready a ⟨k,e,h,bindings [i] ++ f.locals⟩ := by
  have ok : Recursion.StackOK [localFrame a f] := by
    intro t mem
    simp only [List.mem_singleton] at mem
    exact mem.symm ▸ head.1
  obtain ⟨next,ran,valid⟩ := Recursion.step_safe (Bool.and_eq_true_iff.mp checked).1 ok false
  cases stp : evalWith Heap.step f.env f.heap [i] with
  | none => simp [Recursion.tick,localFrame,op,localCode,kind,stp] at ran
  | some pair =>
    obtain ⟨e,h⟩ := pair
    simp [Recursion.tick,localFrame,op,localCode,kind,stp] at ran
    subst next
    have allowed := head.2
    simp [op,rights,kind] at allowed
    exact ⟨e,h,rfl,valid _ (List.mem_cons_self ..),allowed⟩

theorem run_safe (ok : checkGroup a g = true) (valid : Valid a s) (bits : List Bool) :
    ∃ last es, run a g s bits = some (last,es) ∧ Valid a last ∧ es.all (permitted a) = true := by
  induction bits generalizing s with
  | nil => exact ⟨s,[],rfl,valid,rfl⟩
  | cons bit bits ih =>
    cases s with
    | nil => exact ⟨[],[],rfl,valid,rfl⟩
    | cons f tail =>
      have head := valid f (List.mem_cons_self ..)
      have rest : Valid a tail := fun t mem => valid t (List.mem_cons_of_mem _ mem)
      obtain ⟨localOK,allowed⟩ := head
      have code := localOK.rest
      simp only [localFrame] at code
      cases h : f.code with
      | ret =>
        have clean := (Recursion.return_clean localOK (by simp [localFrame,h,localCode]) g bit tail).1
        obtain ⟨_,_,done,_⟩ := clean
        change Recursion.finish f = _ at done
        simpa [run,h,Recursion.tick,done] using ih rest
      | call j k =>
        simp [h,localCode,Recursion.accepts,rights] at code allowed
        have next : Ready a {f with code := k} :=
          ⟨⟨localOK.safe,localOK.owns,localOK.covers,code⟩,allowed⟩
        simpa [run,h,Recursion.tick] using ih (push (entry ok j) (push next rest))
      | branch l r =>
        simp [h,localCode,Recursion.accepts,rights] at code allowed
        have next : Ready a {f with code := if bit then l else r} := by
          refine ⟨⟨localOK.safe,localOK.owns,localOK.covers,?_⟩,?_⟩
          · cases bit
            · exact code.2
            · exact code.1
          · cases bit
            · exact allowed.2
            · exact allowed.1
        simpa [run,h,Recursion.tick] using ih (push next rest)
      | op i k =>
        cases kind : classify a i with
        | denied => simp [h,rights,kind] at allowed
        | frame =>
          obtain ⟨_,_,done,next⟩ := local_step ok ⟨localOK,allowed⟩ h kind
          simpa [run,h,kind,Recursion.tick,done] using ih (push next rest)
        | arg e =>
          simp [h,localCode,rights,kind] at code allowed
          have next : Ready a {f with code := k} :=
            ⟨⟨localOK.safe,localOK.owns,localOK.covers,code⟩,allowed.2⟩
          obtain ⟨last,es,ran,lastOK,legal⟩ := ih (push next rest)
          exact ⟨last,e :: es,by simp [run,h,kind,allowed.1,ran,guard],lastOK,
            Bool.and_eq_true_iff.mpr ⟨allowed.1,legal⟩⟩

-- 权限随栈顶移动。未传入的名字只在外部可见，挂起帧没有第二份所有权。
def view (a : Direct.Site) (env : Env) (depth who : Nat) : Env := fun x =>
  if x ∈ leaves a.owned then if who = depth then env x else none
  else if who = 0 ∨ (who ≤ depth ∧ x ∈ a.shared) then env x else none

variable {st : State} {site : Callee.Site} {es : List Event}
  {host : List Key} {hs : Cases Handler} {p : Program n} {q : Piece}

theorem held (ready : Direct.Ready st a) (depth : Nat) :
    (∀ x ∈ leaves a.owned, ∃ slot, st.env x = some slot ∧
      ∀ who, view a st.env depth who x = if who = depth then some slot else none) ∧
    (∀ x ∈ a.shared, ∃ slot, st.env x = some slot ∧
      ∀ who ≤ depth, view a st.env depth who x = some slot) := by
  constructor
  · intro x mem
    obtain ⟨slot,src⟩ := Option.ne_none_iff_exists'.mp (ready.2.1 x mem)
    exact ⟨slot,src,fun who => by simp [view,mem,src]⟩
  · intro x mem
    have bound := ready.2.2.1 x mem
    have outside : x ∉ leaves a.owned := by intro bad; simp [Direct.keep,bad] at bound
    simp [Direct.keep,outside] at bound
    obtain ⟨slot,src⟩ := Option.ne_none_iff_exists'.mp bound
    exact ⟨slot,src,fun who le => by simp [view,outside,le,mem,src]⟩

theorem stable (good : OK st) (ready : Direct.Ready st site.args)
    (legal : es.all (permitted site.args) = true) :
    scan st es = some st ∧ bindings (es.map Event.instr) = [] ∧
    es.all (Direct.providerOK st site.args) = true ∧
    (es.map Event.instr).all (Callee.access st site) = true := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨permit,rest⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨scanned,names,providers,access⟩ := ih rest
    have bound : ∀ x, param site.args x = true → ∃ s, st.env x = some s ∧ st.table.live s = true := by
      intro x mem
      have present : st.env x ≠ none := by
        by_cases own : x ∈ leaves site.args.owned
        · exact ready.2.1 x own
        simp [param,own] at mem
        simpa [Direct.keep,own] using ready.2.2.1 x mem
      obtain ⟨s,src⟩ := Option.ne_none_iff_exists'.mp present
      exact ⟨s,src,(good.owns.cover s).mpr ⟨x,src⟩⟩
    have one : step st e = some st ∧
        Direct.providerOK st site.args e = true ∧ Callee.access st site e.instr = true := by
      cases e with
      | read x =>
        obtain ⟨s,src,live⟩ := bound x permit
        simp [step,History.record,Event.instr,evalWith,Owner.lower,resolve,src,execute,
          Table.step,Table.lookup,live,Table.applyAt,Direct.providerOK,Callee.access,
          StackCall.access,Call.allowed,Call.names,Direct.keep,SharedCall.accepts]
        simpa [permitted,param,Callee.SiteF.args] using permit
      | write x v =>
        simp [permitted] at permit
        obtain ⟨s,src,live⟩ := bound x (by simp [param,permit])
        simp [step,History.record,Event.instr,evalWith,Owner.lower,resolve,src,execute,
          Table.step,Table.lookup,live,Table.applyAt,Direct.providerOK,Callee.access,
          StackCall.access,Call.allowed,Call.names,Direct.keep,permit]
      | _ => contradiction
    refine ⟨by simp [scan,one.1,scanned],?_,Bool.and_eq_true_iff.mpr ⟨one.2.1,providers⟩,
      Bool.and_eq_true_iff.mpr ⟨one.2.2,access⟩⟩
    cases e <;> simp [permitted] at permit <;> exact names

structure Plan where
  state : State
  tail : Piece

def compile (host : List Key) (hs : Cases Handler) (p : Program n) : Option Plan := do
  guard (checkGroup p.base.call.args p.group)
  let st ← scan {} p.base.setup
  let edges ← Callee.emit st (bindings p.base.ops) p.base.call (Control.finish host hs)
  return ⟨st,← edges ()⟩

def Program.observe (p : Program n) (bits : List Bool) :=
  run p.base.call.args p.group [{code := p.group p.target}] bits

def Program.wrap (p : Program n) (events : List Event) : Callee.Program :=
  {p.base with call := {p.base.call with body := .step events p.base.call.body}}

def Plan.instantiate (plan : Plan) (ops : List Instr) (events : List Event) :=
  (Piece.block ops).seq ((Piece.block (events.map Event.instr)).seq plan.tail)

variable {plan : Plan} {bits : List Bool}

theorem linked (pass : compile host hs p = some plan) :
    checkGroup p.base.call.args p.group = true ∧ scan {} p.base.setup = some plan.state ∧
    ∃ edges, Callee.emit plan.state (bindings p.base.ops) p.base.call (Control.finish host hs) =
      some edges ∧ edges () = some plan.tail := by
  obtain ⟨_,group,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,setup,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,body,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,edge,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  unfold guard at group
  split at group
  · exact ⟨by assumption,setup,_,body,edge⟩
  · contradiction

theorem observed (pass : compile host hs p = some plan) (bits : List Bool) :
    ∃ last events, p.observe bits = some (last,events) ∧ Valid p.base.call.args last ∧
      events.all (permitted p.base.call.args) = true :=
  run_safe (linked pass).1 (push (entry (linked pass).1 p.target) (by simp [Valid])) bits

-- 在任意深度，下一条参数操作都能从当前帧取得权限。写入位置对挂起帧不可见。
theorem active_access {i : Instr} {k : Code n} {e : Event}
    (pass : compile host hs p = some plan) (ran : p.observe bits = some (f :: s,es))
    (op : f.code = .op i k) (arg : classify p.base.call.args i = .arg e) :
    ∃ x slot, plan.state.env x = some slot ∧
      view p.base.call.args plan.state.env (s.length + 1) (s.length + 1) x = some slot ∧
      (e = .read x ∨ (∃ v, e = .write x v ∧ ∀ d ≤ s.length,
        view p.base.call.args plan.state.env (s.length + 1) d x = none)) := by
  obtain ⟨_,_,hit,valid,_⟩ := observed pass bits
  rw [ran] at hit
  cases hit
  have legal := (valid f (List.mem_cons_self ..)).2
  simp [op,rights,arg] at legal
  obtain ⟨_,_,_,body,_⟩ := linked pass
  obtain ⟨own,shared⟩ := held (Callee.accepted body).1 (s.length + 1)
  cases e with
  | read x =>
    simp [permitted,param] at legal
    rcases legal.1 with mem | mem
    · obtain ⟨slot,src,visible⟩ := own x mem
      exact ⟨x,slot,src,by simpa using visible (s.length + 1),.inl rfl⟩
    · obtain ⟨slot,src,visible⟩ := shared x mem
      exact ⟨x,slot,src,visible _ (Nat.le_refl _),.inl rfl⟩
  | write x v =>
    simp [permitted] at legal
    obtain ⟨slot,src,visible⟩ := own x legal.1
    refine ⟨x,slot,src,by simpa using visible (s.length + 1),.inr ⟨v,rfl,?_⟩⟩
    intro d le
    rw [visible,ite_eq_right (by omega)]
  | _ => simp [permitted] at legal

theorem frame_exit (pass : compile host hs p = some plan)
    (ran : p.observe bits = some (f :: s,es)) (ret : f.code = .ret) :
    ∃ env heap, Recursion.finish f = some (env,heap) ∧ ∀ slot, heap.data slot = none := by
  obtain ⟨_,_,hit,valid,_⟩ := observed pass bits
  rw [ran] at hit
  cases hit
  obtain ⟨_,_,done,_,clean⟩ := (Recursion.return_clean (valid f (List.mem_cons_self ..)).1
    (by simp [localFrame,ret,localCode]) p.group false s).1
  exact ⟨_,_,done,clean⟩

-- 实际堆上的有限前缀，包括还在递归的情形。保留所有世代和未移交槽的内容。
theorem prefix_safe (pass : compile host hs p = some plan) (bits : List Bool) :
    ∃ last events h k, p.observe bits = some (last,events) ∧ Valid p.base.call.args last ∧
      Owner.run p.base.ops = some (plan.state.env,h) ∧
      Owner.run (p.base.ops ++ events.map Event.instr) = some (plan.state.env,k) ∧
      project k = plan.state.table ∧ OwnOK plan.state.env (project k) ∧ NoFuture k ∧
      k.epoch = h.epoch ∧
      ∀ x slot, Direct.keep plan.state p.base.call.args x = some slot → k.data slot = h.data slot := by
  obtain ⟨last,events,ran,valid,legal⟩ := observed pass bits
  obtain ⟨_,setup,_,body,_⟩ := linked pass
  obtain ⟨f,ctx,head⟩ := Unwind.enter Unwind.start setup
  have wf : NoFuture {} := by intro _ _ _ bad; cases bad
  obtain ⟨_,h,start,proj,safe⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp head)
  obtain ⟨scanOK,_,_,access⟩ := stable ctx.good (Callee.accepted body).1 legal
  have typed := (scan_sound ctx.good scanOK).2
  rw [← ctx.env,← ctx.table] at typed
  obtain ⟨k,replay,projected,owns,ok,intact⟩ :=
    Call.stable_protected (d := p.base.call.args.boundary plan.state) safe proj typed (by
      intro x slot bound outside i mem
      rw [ctx.env] at bound
      have kept : Direct.keep plan.state p.base.call.args x = some slot := by
        change x ∉ leaves p.base.call.args.owned at outside
        simp [Direct.keep,outside,bound]
      exact (Direct.protected_access kept (List.all_eq_true.mp access i mem)).1)
  have epoch := Deferred.body_epoch replay
  rw [ctx.env] at start replay owns
  rw [ctx.table] at projected
  refine ⟨last,events,h,k,ran,valid,start,?_,projected,owns,ok,epoch,?_⟩
  · unfold Owner.run
    rw [eval_append]
    change Owner.run p.base.ops = _ at start
    unfold Owner.run at start
    rw [start]
    exact replay
  · intro x slot keep
    by_cases own : x ∈ leaves p.base.call.args.owned
    · simp [Direct.keep,own] at keep
    have bound : f.env x = some slot := by simpa [ctx.env,Direct.keep,own] using keep
    exact (intact x slot bound ((Call.reserved_iff bound).mpr own)).2.2

private theorem same_rights (body : Loop.Body) :
    Callee.allowed st (p.wrap es).call body = Callee.allowed st p.base.call body := by
  induction body <;> simp_all only [Callee.allowed] <;> rfl

theorem projected (pass : compile host hs p = some plan)
    (legal : es.all (permitted p.base.call.args) = true) :
    Callee.compile host hs (p.wrap es) = some (plan.instantiate p.base.ops es) := by
  obtain ⟨_,setup,edges,body,last⟩ := linked pass
  obtain ⟨ready,allowed,emitted⟩ := Callee.accepted body
  obtain ⟨scanOK,names,providers,access⟩ := stable (scan_sound start_ok setup).1 ready legal
  have expanded : Callee.emit plan.state (bindings p.base.ops) (p.wrap es).call
      (Control.finish host hs) = some (Loop.prepend (es.map Event.instr) edges) := by
    have ok : Callee.allowed plan.state (p.wrap es).call (p.wrap es).call.body = true := by
      rw [same_rights]
      change Callee.allowed plan.state p.base.call (.step es p.base.call.body) = true
      simp [Callee.allowed,providers,access,allowed]
    unfold Callee.emit
    rw [ite_eq_left ⟨ready,ok⟩]
    change Loop.emit plan.state (bindings p.base.ops)
      (Callee.resume plan.state (bindings p.base.ops) p.base.call (Control.finish host hs))
      (.step es p.base.call.body) = _
    simp [Loop.emit,scanOK,names,emitted]
  unfold Callee.compile
  change scan {} (p.wrap es).setup = _ at setup
  rw [setup]
  dsimp only [Bind.bind,Option.bind]
  change Callee.emit plan.state (bindings (p.wrap es).ops) (p.wrap es).call _ = _ at expanded
  simp [expanded,Loop.prepend,last,Plan.instantiate]
  <;> rfl

-- 静态计划不展开递归。只有栈已清空才可把实际轨迹接到后段上。
theorem static_checked (pass : compile host hs p = some plan) :
    let piece := plan.instantiate p.base.ops []
    E.Capability.check host piece.code = some piece.plan :=
  Callee.checked (projected (es := []) pass rfl)

def resume (p : Program n) (plan : Plan) (bits : List Bool) : Option Piece := do
  let (last,events) ← p.observe bits
  if last.isEmpty then return plan.instantiate p.base.ops events else none

theorem paused (ran : p.observe bits = some (f :: s,es)) :
    resume p plan bits = none := by simp [resume,ran]

theorem returned (pass : compile host hs p = some plan)
    (ran : p.observe bits = some ([],es)) :
    Callee.compile host hs (p.wrap es) = some (plan.instantiate p.base.ops es) := by
  obtain ⟨_,_,hit,_,legal⟩ := observed pass bits
  rw [ran] at hit
  cases hit
  exact projected pass legal

theorem checked (pass : compile host hs p = some plan)
    (done : resume p plan bits = some q) :
    E.Capability.check host q.code = some q.plan := by
  obtain ⟨⟨last,events⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp done
  cases last with
  | cons => contradiction
  | nil =>
    cases eq
    exact Callee.checked (returned pass ran)

theorem execution {t z : Tag} {v value : Value} {xs ys work : List Instr} {ks : List Key}
    (pass : compile host hs p = some plan)
    (ran : p.observe bits = some ([],es))
    (path : Loop.Route p.base.call.body xs (.ret t v))
    (after : Loop.Route (p.base.call.arms.get t).rest ys (.ret z value))
    (use : Run (hs.get z).body work ks) :
    ∃ mid ns out bodyOps clean rest names before received fields,
      Resume.source bodyOps = es.map Event.instr ++ xs ∧ Resume.source rest = ys ∧
      Unwind.connect v (p.base.call.arms.get t).into = some fields ∧
      Owner.run (p.base.ops ++ bodyOps) = some (mid.env,before) ∧
      Owner.run (p.base.ops ++ (bodyOps ++ clean)) = some (out.env,received) ∧
      ResultExit.Delivered mid before (Callee.locals plan.state p.base.call ns) fields out received ∧
      Unwind.Complete host (plan.instantiate p.base.ops es) (hs.get z) value names
        (p.base.ops ++ ((bodyOps ++ clean) ++ rest)) work ks := by
  obtain ⟨st,_,_,_,_,_,_,_,_,_,_,setup,details⟩ :=
    Callee.execution (returned pass ran) (.step (es := es) path) after use
  change scan {} p.base.setup = some st at setup
  rw [(linked pass).2.1] at setup
  cases setup
  exact ⟨_,_,_,_,_,_,_,_,_,_,details⟩

end SHITalgebra.L1.RecGroup
