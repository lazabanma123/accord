import SHITalgebra.Derived.L1.L1ParPipeline

/-! 接收方在最后一条本臂指令处断开。发送失败的值仍由生产者清理。
    已发送但尚未接收的值由父任务在汇合时清理，不再移动或读取。 -/
namespace SHITalgebra.L1.ParCancel
open Owner
open ParInterleave (Atom Store play weave)
open ParChannel (Tick releases)
open ParPipeline (Config actual physical localAccess)
open ParScope (Program Runs front spec)
open Unwind (Piece Handler)
open E.Capability (Key Trace)

inductive ProducerStep where
  | work
  | refused
  deriving DecidableEq, Repr

structure Schedule where
  before : List Tick
  after : List ProducerStep

-- 单独保留接收方的最后一步。之后只从左臂取指令，weave 检查两臂恰好走完。
def Schedule.bits (s : Schedule) :=
  ParPipeline.bits s.before ++ false :: List.replicate s.after.length true

def classify (c : Config) (i : Atom) : ProducerStep :=
  if i.kind = .free ∧ i.name = c.payload then .refused else .work

def cleanupQueue (c : Config) (pending : Bool) : List Instr :=
  if pending then [.free c.queue] else []

def localOps (c : Config) (flip : Bool) (t : List Atom) :=
  t.map fun i => (physical c flip i).instr

-- 最后一个右臂指令可以是退出条件读取，也可以是提前返回时的局部清理。
def finish (c : Config) (s : Schedule) : ParPipeline.Finish
  | _, _, [] => none
  | flip, pending, i :: t =>
    if i.name ≠ c.payload ∧ (∀ j ∈ i :: t, localAccess c j) ∧
        (∀ j ∈ t, j.name ≠ c.marker) ∧ s.after = t.map (classify c) then
      some (localOps c flip (i :: t) ++ cleanupQueue c pending)
    else none

variable {c : Config} {flip pending : Bool} {u v : Store} {t : List Atom}
  {s : Schedule} {ops : List Instr}

private theorem localSteps (permit : ∀ i ∈ t, localAccess c i) (run : play u t = some v) :
    let w := actual c flip pending u
    evalWith Table.step w.1 w.2 (localOps c flip t) = some (actual c flip pending v) := by
  induction t generalizing u with
  | nil => cases run; rfl
  | cons i rest ih =>
    rw [play] at run
    split at run
    case isFalse => contradiction
    rename_i hit
    simp only [localOps,List.map_cons]
    rw [← List.singleton_append,eval_append,ParPipeline.work (permit i List.mem_cons_self) hit]
    exact ih (fun j m => permit j (List.mem_cons_of_mem _ m)) run

private theorem joined (ok : c.Valid) :
    let w := actual c flip pending u
    evalWith Table.step w.1 w.2 (cleanupQueue c pending) = some (actual c flip false u) := by
  cases pending with
  | false => rfl
  | true =>
    have ne : c.slot (!flip) ≠ c.slot flip := by
      cases flip <;> simp [Config.slot,ok.2.1,Ne.symm ok.2.1]
    have xq := ok.1.1
    have src : (actual c flip true u).1 c.queue = some (c.slot (!flip)) := by
      simp [actual,Ne.symm xq]
    have live : (actual c flip true u).2.live (c.slot (!flip)) = true := by simp [actual,ne]
    simp [cleanupQueue,evalWith,Owner.lower,Owner.resolve,src,execute,Table.step,Table.lookup,live,
      Table.applyAt]
    simp [actual,put,funext_iff]
    grind

theorem finish_ok (ok : c.Valid) (s : Schedule) : ParPipeline.FinishOK c (finish c s) := by
  intro flip pending u v t ops run pass
  cases t with
  | nil => contradiction
  | cons i t =>
    rw [finish] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    cases pass
    refine ⟨flip,?_⟩
    rw [eval_append,localSteps gate.2.1 run]
    exact joined ok


-- 消息即使跨过生产者的后续轮次，也一直保留到汇合处。直接销毁队列，
-- 不伪造接收动作。acc 记录上一次读取，父任务的清理不会改变它。
theorem discard {e : Env} {h k : Heap} {val : Nat}
    (ok : c.Valid) (permit : ∀ i ∈ t, localAccess c i)
    (run : play u t = some v) (data : h.data (c.slot (!flip)) = some val)
    (exec : evalWith Heap.step (actual c flip true u).1 h (localOps c flip t) = some (e,k)) :
    let queued := c.slot (!flip)
    e c.queue = some queued ∧ k.data queued = some val ∧ k.epoch queued = h.epoch queued ∧
    ∃ last : Mailbox.State c.queue,
      Mailbox.destroy {} ⟨e,k,false,true⟩ = some last ∧ last.destroyed = true ∧
      evalWith Heap.step e k (cleanupQueue c true) = some (last.env,last.heap) ∧
      last.env c.queue = none ∧ last.heap.data queued = none ∧
      last.heap.epoch queued = h.epoch queued + 1 ∧ last.heap.acc = k.acc ∧
      Mailbox.destroy {} last = none := by
  obtain ⟨names,kept,epoch⟩ := ParPipeline.waiting ok permit run exec
  let queued := c.slot (!flip)
  have q : e c.queue = some queued := by simp [names,actual,Ne.symm ok.1.1,queued]
  have value := kept.trans data
  let final := {k with
    data := put k.data queued none
    epoch := put k.epoch queued (k.epoch queued + 1)}
  have step : evalWith Heap.step e k [.free c.queue] = some (put e c.queue none,final) := by
    simp [evalWith,Owner.lower,Owner.resolve,q,queued,execute,Heap.step,Heap.lookup,value,
      Heap.applyAt,final]
  refine ⟨q,value,epoch,⟨put e c.queue none,final,true,true⟩,?_,rfl,step,?_,?_,?_,rfl,?_⟩
  · change (do
      let next ← (do
        let ops ← TransferExit.finish {} e c.queue
        let (env,heap) ← evalWith Heap.step e k ops
        pure (⟨env,heap,false,true⟩ : Mailbox.State c.queue))
      pure {next with destroyed := true}) = _
    have clean : TransferExit.finish {} e c.queue = some [.free c.queue] := by
      change some (cleanup e [c.queue]) = _
      simp [cleanup,q]
    rw [clean]
    simp [step]
  · simp [put]
  · simp [final,put,queued]
  · simp [final,put,queued,epoch]
  · simp [Mailbox.destroy,guard]

def render (c : Config) (s : Schedule) :=
  ParPipeline.renderWith (finish c s) c false false s.before

private theorem refusals (c : Config) (t : List Atom) :
    (t.map (classify c)).count .refused = releases c.payload t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    by_cases h : i.kind = .free ∧ i.name = c.payload
    · simp [classify,h.1,h.2,releases] at ih ⊢
      exact ih
    · simp [classify,h,releases] at ih ⊢
      grind

def freeAt (x : Name) : Instr → Bool
  | .free y => y == x
  | _ => false

def frees (x : Name) (ops : List Instr) := ops.countP (freeAt x)

private theorem atPhysical (x : Name) (c : Config) (flip : Bool) (i : Atom) :
    freeAt x (physical c flip i).instr = (i.kind == .free && i.name == x) := by
  cases k : i.kind <;> by_cases h : i.name = c.payload <;>
    simp [physical,h,Atom.instr,k,freeAt]

private theorem localFrees (x : Name) (c : Config) (flip : Bool) (t : List Atom) :
    frees x (localOps c flip t) = releases x t := by
  unfold frees localOps releases
  rw [List.countP_map]
  congr 1
  funext i
  exact atPhysical x c flip i

private theorem absent {x : Name} (ne : ∀ i ∈ t, i.name ≠ x) : releases x t = 0 := by
  induction t with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j m => ne j (List.mem_cons_of_mem _ m))
    simpa [releases,ne i List.mem_cons_self] using tail

-- 直接核对生成的循环指令。队列释放至多一次，每个接收和拒发各有一次对应的释放。
theorem cleanup_counts {ts : List Tick} (ok : c.Valid)
    (pass : ParPipeline.renderWith (finish c s) c flip pending ts t = some ops) :
    frees c.queue ops ≤ 1 ∧
    ts.count .send + pending.toNat = ts.count .receive + frees c.queue ops ∧
    frees c.dest ops = ts.count .receive ∧ frees c.payload ops = s.after.count .refused := by
  obtain ⟨xq,xy,qy⟩ := ok.1
  induction ts generalizing flip pending t ops with
  | nil =>
    rw [ParPipeline.renderWith] at pass
    cases t with
    | nil => contradiction
    | cons i rest =>
      rw [finish] at pass
      split at pass
      case isFalse => contradiction
      rename_i gate
      cases pass
      have q := absent (t := i::rest) (fun j m => (gate.2.1 j m).1)
      have y := absent (t := i::rest) (fun j m => (gate.2.1 j m).2.1)
      have add (x : Name) (a b : List Instr) : frees x (a ++ b) = frees x a + frees x b :=
        List.countP_append
      rw [gate.2.2.2,refusals]
      simp only [add,localFrees,q,y]
      cases pending <;> simp [frees,freeAt,cleanupQueue,releases,gate.1,qy,Ne.symm xq]
  | cons tick ts ih =>
    cases t with
    | nil => cases tick <;> cases pending <;> contradiction
    | cons i t =>
      cases tick with
      | work arm =>
        rw [ParPipeline.renderWith] at pass
        split at pass
        case isFalse => contradiction
        rename_i gate
        obtain ⟨_,next,rfl⟩ := Option.map_eq_some_iff.mp pass
        by_cases h : i.kind = .free
        · simpa [frees,atPhysical,h,gate.1.2 h,gate.1.1.1,gate.1.1.2.1] using ih next
        · simpa [frees,atPhysical,h] using ih next
      | send =>
        cases pending with
        | true => contradiction
        | false =>
          rw [ParPipeline.renderWith] at pass
          split at pass
          case isFalse => contradiction
          obtain ⟨_,next,rfl⟩ := Option.map_eq_some_iff.mp pass
          simpa [frees,freeAt] using ih next
      | receive =>
        cases pending with
        | false => contradiction
        | true =>
          rw [ParPipeline.renderWith] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨k,_,x,q,y,_⟩ := gate
          obtain ⟨_,next,rfl⟩ := Option.map_eq_some_iff.mp pass
          simpa [frees,freeAt,ParChannel.Port.delivery,Atom.instr,k,x,q,y,Ne.symm xy,
            Ne.symm qy,Nat.add_right_comm _ 1] using ih next

-- 两条守恒关系分别追踪已发送、未发送的载荷。
def Accounted (c : Config) (s : Schedule) (t : List Atom) (ops : List Instr) : Prop :=
  ∃ f pending pre i rest body,
    t = pre ++ i :: rest ∧
    ops = body ++ (localOps c f (i :: rest) ++ cleanupQueue c pending) ∧
    (∀ j ∈ i :: rest, localAccess c j) ∧ s.after = rest.map (classify c) ∧
    s.before.count .send = s.before.count .receive + pending.toNat ∧
    releases c.payload t = s.before.count .send + s.after.count .refused ∧
    frees c.queue ops = pending.toNat ∧ frees c.dest ops = s.before.count .receive ∧
    frees c.payload ops = s.after.count .refused ∧
    releases c.payload t = frees c.queue ops + frees c.dest ops + frees c.payload ops

theorem accounted (ok : c.Valid) (pass : render c s t = some ops) :
    Accounted c s t ops := by
  obtain ⟨_,q,d,x⟩ := cleanup_counts ok pass
  obtain ⟨f,b,pre,rest,body,tail,rfl,rfl,last,counts,sent,_⟩ := ParPipeline.split_exit ok pass
  cases rest with
  | nil => contradiction
  | cons i rest =>
    rw [finish] at last
    split at last
    case isFalse => contradiction
    rename_i gate
    cases last
    have total : releases c.payload (pre ++ i::rest) =
        s.before.count .send + s.after.count .refused := by
      rw [gate.2.2.2,refusals,sent]
      simp [releases,List.countP_append,gate.1]
    refine ⟨f,b,pre,i,rest,body,rfl,rfl,gate.2.1,gate.2.2.2,counts,total,?_,d,x,?_⟩
    · exact Nat.add_left_cancel (q.symm.trans counts)
    · rw [total,d,x,Nat.add_comm (frees c.queue _),← q]
      rfl


def emit (prog : Program) (c : Config) (s : Schedule) : ParInterleave.Emit := fun st t =>
  if ParPipeline.allowed prog c st ∧ c.Valid ∧ ParPipeline.vacant c (ParInterleave.store st) then
    render c s t
  else none

theorem balanced (prog : Program) (c : Config) (s : Schedule) :
    ParInterleave.Balanced (emit prog c s) := by
  intro st t ops refs run pass
  unfold emit at pass
  split at pass
  case isFalse => contradiction
  rename_i grant
  obtain ⟨last,done⟩ := ParPipeline.simulateWith (finish_ok grant.2.1 s) grant.2.1 run pass
  rw [ParPipeline.idle grant.2.2 refs,ParPipeline.idle grant.2.2 refs] at done
  exact done

variable {host : List Key} {hs : Dispatch.Cases Handler} {prog : Program}
  {piece : Piece} {x y : Aggregate.Value} {a b : List ParScope.Block}
  {l : Runs prog.left.body a x} {r : Runs prog.right.body b y}

def lower (host : List Key) (hs : Dispatch.Cases Handler) (prog : Program) (c : Config)
    (l : Runs prog.left.body a x) (r : Runs prog.right.body b y) (s : Schedule) :=
  ParInterleave.lowerWith (emit prog c s) host hs prog l r s.bits

theorem checked (pass : lower host hs prog c l r s = some piece) :
    E.Capability.check host piece.code = some piece.plan :=
  ParInterleave.checked_with (balanced prog c s) pass

theorem safe_prefix {full : Bool} {ks : List Key} {xs ys : List Instr}
    (pass : lower host hs prog c l r s = some piece)
    (seen : Trace piece.code piece.plan xs ks full) (pre : ys <+: xs) :
    Owner.SafeRun ys :=
  (E.Capability.safe_prefix (checked pass) seen pre).2

theorem coverage {v : Aggregate.Value} {tag : Dispatch.Tag} {ks js : List Key} {xs ys : List Instr}
    (pass : lower host hs prog c l r s = some piece)
    (path : Unified.Route prog.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    let spec' := spec prog x y
    ∃ st left right t work ops ns,
      ParInterleave.expand st (ParInterleave.names prog) a = some left ∧
      ParInterleave.expand st (ParInterleave.names prog) b = some right ∧
      weave s.bits left right = some t ∧ render c s t = some work ∧ Accounted c s t work ∧
      Resume.source ops = (front prog ++ spec'.pair.head) ++
        (Resume.source work ++ (Bundle.moves (spec'.left.fields ++ spec'.right.fields) ++ xs)) ∧
      Unwind.Complete host piece (hs.get tag) v ns ops ys (ks ++ js) := by
  obtain ⟨st,left,right,t,work,ops,ns,h,k,order,hit,src,done⟩ :=
    ParInterleave.coverage_with (balanced prog c s) pass path use
  unfold emit at hit
  split at hit
  case isFalse => contradiction
  rename_i grant
  exact ⟨st,left,right,t,work,ops,ns,h,k,order,hit,accounted grant.2.1 hit,src,done⟩

end SHITalgebra.L1.ParCancel
