import SHITalgebra.Core.E.Capability
import SHITalgebra.Core.Concurrency.ChannelScope

/-! 同步后的单槽通道轨迹。任务操作由 ChannelScope 决定，整槽转移与清理
交给 Flow 复核。生产者编号由路由给出，父任务为 0，接收者为 1。 -/
namespace SHITalgebra.E.Dep.Flow.Channel
open Owner
open Renew (Cmd)
open ChannelScope (Running launch post take finishWorker exitWorker cancelReader exitReader)
open ForkTree.Task (Route)

variable {q i : Nat} {a b : Running q} {x : Name} {plan : Route}
  {u v : Mailbox.State q} {ops : List Cmd}

abbrev box (a : Running q) := a.session.state.box

structure Good (a : Running q) : Prop where
  valid : a.Valid
  owns : OwnOK (box a).env (project (box a).heap)
  wf : NoFuture (box a).heap

def Replay (u v : Mailbox.State q) (ops : List Cmd) : Prop :=
  evalWith Heap.step u.env u.heap (ops.map Cmd.instr) = some (v.env,v.heap)

-- 与 Owner.cleanup 同步撤销已释放的名字。
def release (e : Env) : List Name → List Cmd
  | [] => []
  | x :: xs =>
    match e x with
    | none => release e xs
    | some _ => .free x :: release (put e x none) xs

theorem emitted (e : Env) (ns : List Name) :
    (release e ns).map Cmd.instr = cleanup e ns := by
  induction ns generalizing e with
  | nil => rfl
  | cons x xs ih => cases h : e x <;> simp [release,cleanup,h,ih,Cmd.instr]

theorem Replay.append {w : Mailbox.State q} {tail : List Cmd}
    (first : Replay u v ops) (second : Replay v w tail) :
    Replay u w (ops ++ tail) := by
  unfold Replay at *
  rw [List.map_append,eval_append,first]
  exact second

private theorem moved {x y : Name} (initial : Good a) (valid : b.Valid)
    (pass : TransferExit.send {} (box a).env x y = some (box b).env)
    (same : (box b).heap = (box a).heap) :
    Good b ∧ Replay (box a) (box b) [.event (.move x y)] := by
  obtain ⟨_,_,⟨_,src⟩,_⟩ := TransferExit.send_iff.mp pass
  obtain ⟨run,owns,_⟩ := TransferExit.moved initial.owns src pass
  refine ⟨⟨valid,?_,?_⟩,?_⟩
  · rw [same]; exact owns
  · rw [same]; exact initial.wf
  · unfold Replay; rw [same]; exact run

theorem posted (initial : Good a) (pass : post a i {} x = some b) :
    Good b ∧ Replay (box a) (box b) [.event (.move x q)] := by
  obtain ⟨⟨valid,_⟩,sent⟩ := ChannelScope.post_spec initial.valid pass
  obtain ⟨_,_,e,move,eq⟩ := Mailbox.offered sent
  apply moved initial valid
  · unfold box; rw [eq]; exact move
  · unfold box; rw [eq]

theorem taken (initial : Good a) (pass : take a 1 {} x = some b) :
    Good b ∧ Replay (box a) (box b) [.event (.move q x)] := by
  have valid := (ChannelScope.taken initial.valid pass).2.1
  unfold take at pass
  split at pass
  · obtain ⟨⟨s,f⟩,got,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    unfold ForkTree.Task.receive at got
    split at got
    · obtain ⟨next,read,rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
      cases pair
      obtain ⟨_,move,shape⟩ := Mailbox.taken read
      exact moved initial valid move (by change next.heap = _; rw [shape])
    · contradiction
  · contradiction

theorem left (initial : Good a) (pass : exitWorker a i = some b) :
    Good b ∧ Replay (box a) (box b) [] := by
  have mem : i ∈ a.workers := by
    by_cases absent : i ∈ a.workers
    · exact absent
    simp [exitWorker,absent] at pass
  obtain ⟨other,run,valid,_,_,env,heap⟩ := ChannelScope.worker_left initial.valid mem
  cases Option.some.inj (run.symm.trans pass)
  unfold Replay box
  refine ⟨⟨valid,?_,?_⟩,?_⟩
  · unfold box; rw [env,heap]; exact initial.owns
  · unfold box; rw [heap]; exact initial.wf
  · rw [env,heap]; rfl

theorem finished (initial : Good a) (pass : finishWorker a i {} x = some b) :
    Good b ∧ Replay (box a) (box b) (release (box a).env [x]) := by
  unfold finishWorker at pass
  dsimp only at pass
  split at pass
  · obtain ⟨e,h,_,ran,_,owns,wf⟩ := cleanup_spec [x] initial.wf initial.owns
    unfold box at ran
    rw [ran] at pass
    let state : Senders.State q := {a.session.state with box := {box a with env := e,heap := h}}
    let mid : Running q := {a with session := {a.session with state}}
    have valid : mid.Valid := ⟨initial.valid.state,initial.valid.live,initial.valid.producer,
      initial.valid.grants,initial.valid.reader,initial.valid.privateSlot⟩
    obtain ⟨good,last⟩ := left (a := mid) (i := i) ⟨valid,owns,wf⟩ pass
    have first : Replay (box a) (box mid) (release (box a).env [x]) := by
      unfold Replay; rw [emitted]; exact ran
    exact ⟨good,by simpa using first.append last⟩
  · contradiction

theorem cancelled (initial : Good a) (pass : cancelReader a 1 {} = some b) :
    Good b ∧ Replay (box a) (box b) (release (box a).env a.received) := by
  obtain ⟨valid,_,_,_,_,owns,wf,_⟩ :=
    ChannelScope.cancelled initial.valid initial.wf initial.owns pass
  refine ⟨⟨valid,owns,wf⟩,?_⟩
  unfold cancelReader at pass
  dsimp only at pass
  split at pass
  · obtain ⟨⟨e,h⟩,run,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    unfold Replay; rw [emitted]; exact run
  · contradiction

-- refused 记录一次真实失败。须先持有 Sender 和载荷，不能把越权伪装成满槽。
inductive Action where
  | send (actor : Nat) (x : Name)
  | refused (actor : Nat) (x : Name)
  | receive (dst : Name)
  | finish (actor : Nat) (x : Name)
  | leave (actor : Nat)
  | cancel
  | drain

def step (a : Running q) : Action → Option (Running q)
  | .send i x => post a i {} x
  | .refused i x =>
    if i ∈ a.workers ∧ ForkTree.Task.canSend a.session.state a.session.frame i i ∧
        ForkTree.Task.canGive a.session.state a.session.frame i x ∧
        (ChannelScope.tryPost a i {} x).1 = false then some a else none
  | .receive x => take a 1 {} x
  | .finish i x => finishWorker a i {} x
  | .leave i => exitWorker a i
  | .cancel => cancelReader a 1 {}
  | .drain => exitReader a 1 {}

def emit (a : Running q) : Action → List Cmd
  | .send _ x => [.event (.move x q)]
  | .receive x => [.event (.move q x)]
  | .finish _ x => release (box a).env [x]
  | .cancel | .drain => release (box a).env a.received
  | .refused .. | .leave _ => []

theorem retained (pass : step a (.refused i x) = some b) :
    b = a ∧ ChannelScope.tryPost a i {} x = (false,a) ∧
      ForkTree.Task.canGive b.session.state b.session.frame i x = true ∧
      ∃ slot, (box b).env x = some slot := by
  rw [step] at pass
  split at pass
  · rename_i ok
    cases pass
    have src := ok.2.2.1
    refine ⟨rfl,ChannelScope.failed_post ok.2.2.2,src,?_⟩
    cases eq : (box a).env x with
    | some s => exact ⟨s,rfl⟩
    | none =>
      unfold box at eq
      simp [ForkTree.Task.canGive,ForkTree.Task.payloadRight,ForkTree.Task.identityAt,eq] at src
  · contradiction

theorem stepped {op : Action} (initial : Good a) (pass : step a op = some b) :
    Good b ∧ Replay (box a) (box b) (emit a op) := by
  cases op with
  | send i x => exact posted (i := i) (x := x) initial pass
  | refused i x =>
    cases (retained (i := i) (x := x) pass).1
    exact ⟨initial,rfl⟩
  | receive x => exact taken (x := x) initial pass
  | finish i x => exact finished (i := i) (x := x) initial pass
  | leave i => exact left (i := i) initial pass
  | cancel => exact cancelled initial pass
  | drain =>
    rw [step,exitReader] at pass
    split at pass
    · exact cancelled initial pass
    · contradiction

def run (a : Running q) : List Action → Option (Running q × List Cmd)
  | [] => some (a,[])
  | op :: tail => do
    let m ← step a op
    let (last,rest) ← run m tail
    return (last,emit a op ++ rest)

variable {trace : List Action}

theorem replay (initial : Good a) (pass : run a trace = some (b,ops)) :
    Good b ∧ Replay (box a) (box b) ops := by
  induction trace generalizing a ops with
  | nil => cases pass; exact ⟨initial,rfl⟩
  | cons op tail ih =>
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨last,more⟩,next,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨good,first⟩ := stepped initial one
    obtain ⟨final,second⟩ := ih good next
    exact ⟨final,first.append second⟩

theorem joined (initial : Good a) (pass : ChannelScope.join a 0 {} = some v) :
    a.workers = [] ∧ a.receiver = none ∧ v.destroyed = true ∧ v.env q = none ∧
    Replay (box a) v (release (box a).env [q]) ∧
    ∀ s, (box a).env q = some s → v.heap.data s = none ∧
      v.heap.epoch s = (box a).heap.epoch s + 1 := by
  obtain ⟨_,idle,out,dead⟩ := ChannelScope.join_guard pass
  obtain ⟨e,h,_,ran,spec,_⟩ := cleanup_spec [q] initial.wf initial.owns
  rw [ChannelScope.join,ite_eq_left ⟨rfl,idle,out⟩] at pass
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨r,leave,eq⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨env,heap⟩,exec,shape⟩ := Option.bind_eq_some_iff.mp leave
  cases shape
  cases eq
  cases Option.some.inj (exec.symm.trans ran)
  refine ⟨idle,out,dead,?_,?_,?_⟩
  · simpa using spec.names q
  · unfold Replay; rw [emitted]; exact ran
  · exact fun s bound => spec.freed s ⟨q,by simp,bound⟩

theorem launched (pass : launch u plan = some a) :
    (box a).env = u.env ∧ (box a).heap = u.heap := by
  obtain ⟨s,start,ok⟩ := Option.bind_eq_some_iff.mp pass
  unfold Senders.start at start
  split at start
  · contradiction
  · dsimp only at ok
    split at ok
    · cases ok; cases start
      split <;> exact ⟨rfl,rfl⟩
    · contradiction

private theorem run_cons {op : Action} :
    run a (op :: trace) = some (b,ops) ↔
    ∃ m rest, step a op = some m ∧ run m trace = some (b,rest) ∧ ops = emit a op ++ rest := by
  constructor
  · intro pass
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨last,more⟩,next,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨m,more,one,next,rfl⟩
  · rintro ⟨m,more,one,next,rfl⟩
    simp [run,one,next]

theorem run_append {tail : List Action} :
    run a (trace ++ tail) = some (b,ops) ↔
      ∃ m first last, run a trace = some (m,first) ∧ run m tail = some (b,last) ∧
        ops = first ++ last := by
  induction trace generalizing a ops with
  | nil =>
    constructor
    · exact fun pass => ⟨a,[],ops,rfl,pass,rfl⟩
    · rintro ⟨m,f,l,first,last,rfl⟩
      cases first
      exact last
  | cons op rest ih =>
    rw [List.cons_append,run_cons]
    constructor
    · rintro ⟨m,z,one,more,rfl⟩
      obtain ⟨u,f,l,head,endRun,rfl⟩ := ih.mp more
      exact ⟨u,_,l,run_cons.mpr ⟨m,f,one,head,rfl⟩,endRun,(List.append_assoc ..).symm⟩
    · rintro ⟨u,t,l,first,endRun,rfl⟩
      obtain ⟨m,f,one,head,rfl⟩ := run_cons.mp first
      exact ⟨m,_,one,ih.mpr ⟨_,_,_,head,endRun,rfl⟩,List.append_assoc ..⟩

-- setup 给出入口资源。通道私有名 q 在进入时必须空闲。
structure Input (q : Name) where
  setup : List Cmd
  route : Route
  actions : List Action

def start (p : Input q) : Option (Running q) := do
  let _ ← Renew.run emptyState p.setup
  let (env,heap) ← Owner.run (p.setup.map Cmd.instr)
  guard (env q = none)
  launch {env,heap} p.route

variable {p : Input q}

theorem started (pass : start p = some a) :
    Good a ∧ (box a).env q = none ∧
      Owner.run (p.setup.map Cmd.instr) = some ((box a).env,(box a).heap) := by
  obtain ⟨s,checked,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨env,h⟩,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,gate,go⟩ := Option.bind_eq_some_iff.mp rest
  have free : env q = none := by simpa [guard] using gate
  have live := (ChannelScope.launched go).1
  obtain ⟨names,heap⟩ := launched go
  change (box a).env = env at names
  change (box a).heap = h at heap
  have wf : NoFuture {} := by intro r z g hit; cases hit
  obtain ⟨k,exec,proj,safe,_⟩ := Renew.sound empty_ok checked wf rfl
  have eq : (s.frame.env,k) = (env,h) := Option.some.inj (exec.symm.trans ran)
  cases eq
  refine ⟨⟨live,?_,?_⟩,?_,?_⟩
  · rw [names,heap,proj]; exact s.frame.owns
  · rw [heap]; exact safe
  · rw [names]; exact free
  · rw [names,heap]; exact ran

-- 只有父任务可以在汇合时销毁通道，未领取的消息此时才释放。
def projectRun (p : Input q) : Option (Mailbox.State q × List Cmd) := do
  let a ← start p
  let (b,ops) ← run a p.actions
  let last ← ChannelScope.join b 0 {}
  return (last,p.setup ++ ops ++ release (box b).env [q])

theorem projected (pass : projectRun p = some (v,ops)) :
    v.destroyed = true ∧ v.env q = none ∧
    Owner.run (ops.map Cmd.instr) = some (v.env,v.heap) ∧
    ∃ a b middle, start p = some a ∧ run a p.actions = some (b,middle) ∧
      Good b ∧ b.workers = [] ∧ b.receiver = none ∧
      ChannelScope.join b 0 {} = some v ∧
      ops = p.setup ++ middle ++ release (box b).env [q] ∧
      ∀ s, (box b).env q = some s → v.heap.data s = none ∧
        v.heap.epoch s = (box b).heap.epoch s + 1 := by
  obtain ⟨a,init,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨b,middle⟩,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨good,_,entry⟩ := started init
  obtain ⟨final,mid⟩ := replay good ran
  obtain ⟨idle,gone,dead,free,exit,epoch⟩ := joined final last
  refine ⟨dead,free,?_,a,b,middle,init,ran,final,idle,gone,last,rfl,epoch⟩
  unfold Owner.run at *
  rw [List.append_assoc,List.map_append,eval_append,entry]
  exact mid.append exit

-- 此入口没有从子任务向父任务返回载荷的端口。路由移出的名字必须在汇合时结清。
def delegated : Route → List Name
  | .leaf => []
  | .fork _ payload l r => payload.moved ++ delegated l ++ delegated r

-- 逐步检查分配依赖，再把其余责任交给父作用域的偏序清理。
def check (p : Input q) : Option Code := do
  let (v,ops) ← projectRun p
  guard ((delegated p.route).all fun x => (v.env x).isNone)
  Partial.finish (.block ops)

variable {whole : Code}

theorem checked (pass : check p = some whole) :
    Flow.check whole = some whole.plan ∧ E.Program.check whole.program = some whole.plan ∧
    ∃ v ops clean final, projectRun p = some (v,ops) ∧
      whole = .seq (.block ops) (.block clean) ∧
      Renew.run emptyState ops = some final ∧
      final.frame.env = v.env ∧ final.frame.table = project v.heap ∧
      Bundle.Valid final.links (project v.heap) ∧ NoFuture v.heap := by
  obtain ⟨⟨v,ops⟩,first,last⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨good,point,clean,prep,_,rfl⟩ := Partial.finished done
  obtain ⟨entry,_⟩ := Partial.prepared prep
  have wf : NoFuture {} := by intro r z g hit; cases hit
  have front : Renew.run emptyState ops = some point.state := entry
  obtain ⟨h,ran,proj,safe,valid⟩ := Renew.sound empty_ok front wf rfl
  have eq : (point.state.frame.env,h) = (v.env,v.heap) :=
    Option.some.inj (ran.symm.trans (projected first).2.2.1)
  obtain ⟨env,rfl⟩ := Prod.mk.inj eq
  exact ⟨good,(Flow.checked good).1,v,ops,clean,_,first,rfl,front,env,proj.symm,valid,safe⟩

-- 任意任务操作前缀都对应同一个 E 执行前缀，包括没有发出内存操作的失败与退出。
theorem safe_prefix (pass : check p = some whole) (pre : trace <+: p.actions) :
    ∃ a b middle m, start p = some a ∧ run a trace = some (b,middle) ∧ Good b ∧
      Renew.run emptyState (p.setup ++ middle) = some m ∧
      m.frame.env = (box b).env ∧ m.frame.table = project (box b).heap ∧
      Bundle.Valid m.links (project (box b).heap) := by
  obtain ⟨_,_,_,all,_,_,input,_,typed,_⟩ := checked pass
  obtain ⟨_,_,_,a,z,body,init,ran,_,_,_,_,eq,_⟩ := projected input
  obtain ⟨tail,split⟩ := pre
  rw [← split] at ran
  obtain ⟨b,mid,more,first,_,shape⟩ := run_append.mp ran
  obtain ⟨good,_,entry⟩ := started init
  obtain ⟨valid,exec⟩ := replay good first
  have cut : p.setup ++ mid <+: all := by
    rw [eq,shape]
    exact ⟨more ++ release (box z).env [q],by simp only [List.append_assoc]⟩
  have wf : NoFuture {} := by intro r g s hit; cases hit
  obtain ⟨m,h,run,done,proj,_,deps,_⟩ := Renew.prefix_sound empty_ok typed wf rfl cut
  have same : Owner.run ((p.setup ++ mid).map Cmd.instr) = some ((box b).env,(box b).heap) := by
    unfold Owner.run at *
    rw [List.map_append,eval_append,entry]
    exact exec
  have endEq : (m.frame.env,h) = ((box b).env,(box b).heap) :=
    Option.some.inj (done.symm.trans same)
  obtain ⟨env,rfl⟩ := Prod.mk.inj endEq
  exact ⟨a,b,mid,m,init,first,valid,run,env,proj.symm,deps⟩

-- 父任务从真实汇合点继续，逐世代结清，不能从空堆重新开始。
theorem closed (pass : check p = some whole) :
    ∃ v ops clean h, projectRun p = some (v,ops) ∧
      whole = .seq (.block ops) (.block clean) ∧
      evalWith Heap.step v.env v.heap (clean.map Cmd.instr) = some (empty,h) ∧
      NoFuture h ∧ (∀ s, h.data s = none) ∧
      ∀ s gen, ReturnBalance.created {} h s gen = ReturnBalance.freed {} h s gen := by
  obtain ⟨_,ok,v,ops,clean,_,input,rfl,_⟩ := checked pass
  obtain ⟨h,ran,result⟩ := E.Program.closed ok
    (show Observe _ (ops.map Cmd.instr ++ clean.map Cmd.instr) true from .next .done .done)
  have entry := (projected input).2.2.1
  unfold Owner.run at entry ran
  rw [eval_append,entry] at ran
  exact ⟨v,ops,clean,h,input,rfl,ran,result⟩

-- 只嵌入通道的资源投影。宿主调用本身若需要能力，仍需在外层显式标记请求。
theorem continuation {host : List Capability.Key} {tail : Capability.Code}
    (pass : check p = some whole) :
    (Capability.check host (.seq (.resource whole.program) tail)).isSome = true ↔
      (Capability.check host tail).isSome = true :=
  Capability.closed_front (checked pass).2.1

theorem settled (pass : check p = some whole) (projection : projectRun p = some (v,ops)) :
    ∀ x ∈ delegated p.route, v.env x = none := by
  unfold check at pass
  rw [projection] at pass
  simp [guard,List.all_eq_true] at pass
  split at pass
  · assumption
  · contradiction

-- 两条任务轨迹分别交清后可在循环内逐轮选择。结论作用于生成的资源操作。
theorem rounds {r : Nat} {other : Input r} {right : Code}
    (l : check p = some whole) (h : check other = some right) :
    Flow.check (.loop (.branch whole right)) = some (Code.loop (.branch whole right)).plan :=
  Partial.local_loop (Partial.compose (checked l).1 (checked h).1).2

end SHITalgebra.E.Dep.Flow.Channel
