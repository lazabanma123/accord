import SHITalgebra.Derived.L1.L1Control
import SHITalgebra.Derived.Call.RecursiveCall

/-! 调用组共用一个整槽参数，正常返回时交还原实例。组内调用只引用
    函数编号，调用者的后段复用 Control。写回的值由参考执行给出。 -/
namespace SHITalgebra.L1.Calls
open Owner Creation
open Owner.Dispatch (Cases Tag)
open Owner.RecursiveCall (Site prepare invoke)
open SHITalgebra.L1.Unwind (Handler Piece Context enter start Complete)

-- 形参使用局部编号 0，显式的返回操作只交还该参数。临时量在帧退出时清理。
inductive Proc (n : Nat) where
  | ret
  | init (x : Name) (s : Slot) (val : Nat) (next : Proc n)
  | move (src dst : Name) (next : Proc n)
  | read (x : Name) (next : Proc n)
  | write (x : Name) (val : Nat) (next : Proc n)
  | branch (x : Name) (left right : Proc n)
  | call (target : Fin n) (next : Proc n)

variable {n : Nat}

def Proc.lower : Proc n → Recursion.Code n
  | .ret => .ret
  | .init x s v rest => .op (.create x s v) rest.lower
  | .move x y rest => .op (.move x y) rest.lower
  | .read x rest => .op (.read x) rest.lower
  | .write x v rest => .op (.write x v) rest.lower
  | .branch x l r => .op (.read x) (.branch l.lower r.lower)
  | .call j rest => .call j rest.lower

structure Request (n : Nat) where
  target : Fin n
  arg : Name

structure Program (n : Nat) where
  defs : Fin n → Proc n
  setup : List Event
  calls : List (Request n)
  after : Loop.Body

def Program.group (p : Program n) : Recursion.Group n := fun j => (p.defs j).lower
def Program.ops (p : Program n) := p.setup.map Event.instr

-- Separate 自动保护其余所有活槽。调用者不另交一份依赖清单。
def site (st : State) (r : Request n) : Site := {name := r.arg, links := st.history.links}

def allowed (f : E.State) (st : State) (r : Request n) : Bool :=
  (prepare f {} (site st r)).isSome

structure Plan where
  frame : E.State
  state : State
  tail : Piece

def compile (host : List E.Capability.Key) (hs : Cases Handler) (p : Program n) :
    Option Plan := do
  guard (RecursiveArg.checkGroup p.group)
  let st ← scan {} p.setup
  let f ← Frame.start.advance p.ops
  guard (p.calls.all (allowed f st))
  let exits ← Loop.emit st (bindings p.ops) (Control.finish host hs) p.after
  return ⟨f,st,← exits ()⟩

variable {p : Program n} {q : Plan} {host : List E.Capability.Key} {hs : Cases Handler}
  {f : E.State} {st : State} {rs : List (Request n)} {r : Request n}

structure Linked (host : List E.Capability.Key) (hs : Cases Handler) (p : Program n)
    (q : Plan) : Prop where
  group : RecursiveArg.checkGroup p.group = true
  scanned : scan {} p.setup = some q.state
  frame : Frame.start.advance p.ops = some q.frame
  ctx : Context q.state (bindings p.ops) q.frame
  sites : p.calls.all (allowed q.frame q.state) = true
  after : ∃ a, Loop.emit q.state (bindings p.ops) (Control.finish host hs) p.after = some a ∧
    a () = some q.tail

theorem linked (pass : compile host hs p = some q) : Linked host hs p q := by
  unfold compile at pass
  obtain ⟨_,group,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨st,scanOK,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨f,frame,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,sites,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨a,body,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨tail,out,eq⟩ := Option.bind_eq_some_iff.mp more
  unfold guard at group sites
  split at group
  case isFalse => contradiction
  split at sites
  case isFalse => contradiction
  cases eq
  obtain ⟨g,ctx,step⟩ := enter start scanOK
  change Frame.start.advance p.ops = some g at step
  rw [frame] at step
  cases step
  exact ⟨by assumption,scanOK,frame,ctx,by assumption,a,body,out⟩

-- 写回只是一次完整调用对调用者的可见效果。按调用顺序逐一对应，不能漏项。
inductive Writes : List (Request n) → List Event → Prop where
  | nil : Writes [] []
  | cons : Writes rest es → Writes (req :: rest) (.write req.arg v :: es)

variable {es : List Event}

theorem Writes.stable (w : Writes rs es) (ctx : Context st ns f)
    (ok : rs.all (allowed f st) = true) :
    scan st es = some st ∧ bindings (es.map Event.instr) = [] := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | @cons rest events req v _ ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp yes
    have src := (RecursiveCall.prepared found).2.2
    change f.env req.arg = some s at src
    have live := (f.owns.cover s).mpr ⟨req.arg,src⟩
    rw [ctx.env] at src
    rw [ctx.table] at live
    have one : step st (.write req.arg v) = some st := by
      simp [step,History.record,Event.instr,evalWith,Owner.lower,resolve,src,execute,
        Table.step,Table.lookup,live,Table.applyAt]
    have restOK := ih more
    exact ⟨by simp [scan,one,restOK.1],restOK.2⟩

def Program.projected (p : Program n) (es : List Event) : Loop.Body :=
  .step p.setup (.step es p.after)

def Plan.instantiate (q : Plan) (setup : List Instr) (es : List Event) : Piece :=
  (Piece.block setup).seq ((Piece.block (es.map Event.instr)).seq q.tail)

-- 后段在静态检查时只生成一次，任意合法写回值都复用同一份计划。
theorem projected (pass : compile host hs p = some q) (w : Writes p.calls es) :
    Control.compile host hs (p.projected es) = some (q.instantiate p.ops es) := by
  have cert := linked pass
  obtain ⟨a,body,last⟩ := cert.after
  obtain ⟨scanned,names⟩ := w.stable cert.ctx cert.sites
  simp [Control.compile,Program.projected,Loop.emit,cert.scanned,scanned,names,
    Program.ops,Plan.instantiate] at body last ⊢
  simp [body,Loop.prepend,last]

theorem checked (pass : compile host hs p = some q) (w : Writes p.calls es) :
    let piece := q.instantiate p.ops es
    E.Capability.check host piece.code = some piece.plan :=
  Control.checked (projected pass w)

-- 编译时可先用任意占位值生成可检查的投影，哪怕调用永远不返回。
-- 这份投影只用于静态检查，不能拿占位值执行调用者的计算。
def Program.template (p : Program n) := p.calls.map fun r => Event.write r.arg 0

theorem static_checked (pass : compile host hs p = some q) :
    let piece := q.instantiate p.ops p.template
    E.Capability.check host piece.code = some piece.plan := by
  apply checked pass
  unfold Program.template
  generalize p.calls = requests
  induction requests with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih

-- 每个调用有自己的有限步选择。耗尽时保留挂起状态，不合成返回值。
inductive Outcome (n : Nat) where
  | paused (caller : RecursiveArg.Arg) (active : RecursiveArg.State n)
  | done (heap : Heap) (writes : List Event)

def Outcome.record (e : Event) : Outcome n → Outcome n
  | .paused caller active => .paused caller active
  | .done h tail => .done h (e :: tail)

def run (group : Recursion.Group n) (f : E.State) (st : State) (h : Heap)
    (choices : List (List Bool)) : List (Request n) → Option (Outcome n)
  | [] => some (.done h [])
  | r :: rest => do
    let s ← f.env r.arg
    match ← invoke group r.target f h {} (site st r) (choices.headD []) with
    | .paused caller active => return .paused caller active
    | .returned out =>
      let v ← out.heap.data s
      return (← run group f st out.heap choices.tail rest).record (.write r.arg v)

def observe (p : Program n) (q : Plan) (choices : List (List Bool)) : Option (Outcome n) := do
  let (_,h) ← Owner.run p.ops
  run p.group q.frame q.state h choices p.calls

-- 未完成时，调用者和递归栈之间没有共同活槽。已完成时，调用者所见的
-- 堆恰好等于顺序执行摘要的结果，所有槽的世代不变，未传入的槽保留原值。
def Safe (f : E.State) (h : Heap) (rs : List (Request n)) : Outcome n → Prop
  | .paused caller active =>
    ∃ r ∈ rs, ∃ s, f.env r.arg = some s ∧ caller.env r.arg = none ∧
      caller.heap.data s = none ∧ OwnOK caller.env (project caller.heap) ∧
      RecursiveArg.Valid active s (h.epoch s) ∧ active.stack ≠ [] ∧
      (∀ z, active.arg.heap.data z ≠ none → caller.heap.data z = none)
  | .done last events =>
    Writes rs events ∧ evalWith Heap.step f.env h (events.map Event.instr) = some (f.env,last) ∧
      project last = f.table ∧ NoFuture last ∧ last.epoch = h.epoch ∧
      ∀ s, (∀ r ∈ rs, f.env r.arg ≠ some s) → last.data s = h.data s

variable {group : Recursion.Group n} {h : Heap} {choices : List (List Bool)}

theorem run_safe (groupOK : RecursiveArg.checkGroup group = true)
    (ok : rs.all (allowed f st) = true) (wf : NoFuture h) (entry : project h = f.table)
    (choices : List (List Bool)) :
    ∃ out, run group f st h choices rs = some out ∧ Safe f h rs out := by
  induction rs generalizing h choices with
  | nil => exact ⟨.done h [],rfl,.nil,rfl,entry,wf,rfl,fun _ _ => rfl⟩
  | cons r rest ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨s,ready⟩ := Option.isSome_iff_exists.mp yes
    have src : f.env r.arg = some s := (RecursiveCall.prepared ready).2.2
    obtain ⟨active,_,valid,split⟩ :=
      RecursiveCall.prefix_sound groupOK entry ready r.target (choices.headD [])
    rcases split with ⟨nonempty,paused⟩ | ⟨_,_,_,returned⟩
    · obtain ⟨gone,hidden,owns,_,_,_,disjoint⟩ := RecursiveCall.paused groupOK entry ready paused
      refine ⟨.paused _ active,?_,r,by simp,s,src,gone,hidden,owns,valid,nonempty,disjoint⟩
      simp only [run,src,paused,pure,bind,Option.bind]
    · obtain ⟨names,same,_,safe,_,epochs,kept,_,v,_,_,_,value,write⟩ :=
        RecursiveCall.returned wf entry groupOK ready returned
      rw [names] at write
      obtain ⟨out,ran,post⟩ := ih more safe same choices.tail
      refine ⟨out.record (.write r.arg v),?_,?_⟩
      · dsimp only at value
        simp only [run,src,returned,value,ran,pure,bind,Option.bind]
      cases out with
      | paused caller current =>
        obtain ⟨z,mem,t,bound,gone,hidden,owns,still,live,disjoint⟩ := post
        rw [epochs] at still
        exact ⟨z,List.mem_cons_of_mem _ mem,t,bound,gone,hidden,owns,still,live,disjoint⟩
      | done last events =>
        obtain ⟨writes,exec,proj,final,eq,other⟩ := post
        refine ⟨.cons writes,?_,proj,final,eq.trans epochs,?_⟩
        · change evalWith Heap.step f.env h ([.write (site st r).name v] ++ events.map Event.instr) = _
          rw [eval_append,write]
          exact exec
        · intro t untouched
          exact (other t fun z mem => untouched z (List.mem_cons_of_mem _ mem)).trans
            (kept t (fun e => untouched r (by simp) (e.symm ▸ src)))

theorem prefix_safe (pass : compile host hs p = some q) (choices : List (List Bool)) :
    ∃ h out, Owner.run p.ops = some (q.frame.env,h) ∧ observe p q choices = some out ∧
      Safe q.frame h p.calls out := by
  have cert := linked pass
  have wf : NoFuture {} := by intro a s gen hit; cases hit
  obtain ⟨_,heap,init,entry,safe⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp cert.frame)
  obtain ⟨out,ran,post⟩ := run_safe cert.group cert.sites safe entry choices
  change Owner.run p.ops = some (q.frame.env,heap) at init
  exact ⟨heap,out,init,by simp [observe,init,ran],post⟩

theorem returned (pass : compile host hs p = some q) (runOK : observe p q choices = some (.done h es)) :
    Writes p.calls es ∧ Owner.run (p.ops ++ es.map Event.instr) = some (q.frame.env,h) := by
  obtain ⟨_,_,init,seen,ok⟩ := prefix_safe pass choices
  rw [runOK] at seen
  cases seen
  refine ⟨ok.1,?_⟩
  unfold Owner.run at init ⊢
  rw [eval_append,init]
  exact ok.2.1

theorem after_safe {xs : List Instr} {d : Loop.Exit}
    (pass : compile host hs p = some q) (ran : observe p q choices = some (.done h es))
    (path : Loop.Route p.after xs d) :
    ∃ ops, Resume.source ops = p.ops ++ (es.map Event.instr ++ xs) ∧
      ∀ cut, List.IsPrefix cut ops →
        Owner.SafeRun cut :=
  Control.safe_prefix (projected pass (returned pass ran).1) (.step (.step path))

-- 用实际弹栈后的写回值实例化 E，再接上任意嵌套控制流和返回包。
theorem execution {xs ys : List Instr} {ks : List E.Capability.Key} {t : Tag} {v : Aggregate.Value}
    (pass : compile host hs p = some q) (runOK : observe p q choices = some (.done h es))
    (path : Loop.Route p.after xs (.ret t v)) (use : Run (hs.get t).body ys ks) :
    let piece := q.instantiate p.ops es
    E.Capability.check host piece.code = some piece.plan ∧
    Owner.run (p.ops ++ es.map Event.instr) = some (q.frame.env,h) ∧
    ∃ ops names, Resume.source ops = p.ops ++ (es.map Event.instr ++ xs) ∧
      Complete host piece (hs.get t) v names ops ys ks := by
  obtain ⟨w,same⟩ := returned pass runOK
  exact ⟨checked pass w,same,Control.execution (projected pass w) (.step (.step path)) use⟩

end SHITalgebra.L1.Calls
