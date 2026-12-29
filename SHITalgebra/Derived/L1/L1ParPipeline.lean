import SHITalgebra.Derived.L1.L1ParChannel

/-! 单槽队列与两个轮换的载荷槽。发送消耗左臂原来的清理点，
    接收消耗右臂的清理点。队列占用期间生产者可以准备下一条消息。 -/
namespace SHITalgebra.L1.ParPipeline
open Owner
open ParInterleave (Atom Store play weave)
open ParChannel (Port Tick releases)
open ParScope (Program Runs front spec)
open Unwind (Piece Handler)
open E.Capability (Key Trace)

structure Config extends Port where
  base : Slot
  spare : Slot

def Config.slot (c : Config) (flip : Bool) := if flip then c.spare else c.base

def Config.Valid (c : Config) := c.fresh ∧ c.base ≠ c.spare ∧ c.payload ≠ c.marker
instance (c : Config) : Decidable c.Valid := by unfold Config.Valid; infer_instance

-- u 是未加入通道的执行表，载荷总用 base。实际生产者用 flip 选出的槽，
-- 另一槽只可能由队列占用。整槽片段入口的 refs 为空，普通指令不会建立引用。
def actual (c : Config) (flip busy : Bool) (u : Store) : Store :=
  let cur := c.slot flip
  let other := c.slot (!flip)
  let live := u.2.live c.base
  let env := fun x =>
    if x = c.payload then (if live then some cur else none)
    else if x = c.queue then (if busy then some other else none)
    else if x = c.dest then none
    else u.1 x
  (env,{live := fun s => if s = cur then live else if s = other then busy else u.2.live s})

variable {c : Config} {flip busy : Bool} {u v : Store} {i : Atom}

private theorem apart (ok : c.Valid) (b : Bool) : c.slot b ≠ c.slot (!b) := by
  cases b <;> simp [Config.slot,ok.2.1,Ne.symm ok.2.1]

def vacant (c : Config) (u : Store) : Prop :=
  u.1 c.payload = none ∧ u.1 c.queue = none ∧ u.1 c.dest = none ∧
  u.2.live c.base = false ∧ u.2.live c.spare = false

instance (c : Config) (u : Store) : Decidable (vacant c u) := by unfold vacant; infer_instance

theorem idle (free : vacant c u) (refs : ∀ x, u.2.refs x = none) :
    actual c flip false u = u := by
  obtain ⟨x,q,d,a,b⟩ := free
  apply Prod.ext
  · funext k
    simp [actual,a]
    grind
  · apply (Table.mk.injEq ..).mpr
    constructor
    · funext s
      cases flip <;> simp [Config.slot,a] <;> grind
    · exact funext fun z => (refs z).symm

-- 本臂可以访问当前载荷，但不能操作队列中的另一槽。
def localAccess (c : Config) (i : Atom) : Prop :=
  i.name ≠ c.queue ∧ i.name ≠ c.dest ∧ i.slot ≠ c.spare ∧
  (i.name = c.payload ↔ i.slot = c.base)
instance (c : Config) (i : Atom) : Decidable (localAccess c i) := by unfold localAccess; infer_instance

-- 通道开放时必须发送。断连后允许在原清理点释放待发载荷。
def ordinary (c : Config) (i : Atom) : Prop :=
  localAccess c i ∧ (i.kind = .free → i.name ≠ c.payload)
instance (c : Config) (i : Atom) : Decidable (ordinary c i) := by unfold ordinary; infer_instance

def physical (c : Config) (flip : Bool) (i : Atom) :=
  if i.name = c.payload then {i with slot := c.slot flip} else i

private theorem unaffected (gate : localAccess c i) (ne : i.name ≠ c.payload) (b : Bool) :
    i.slot ≠ c.slot b := by
  cases b
  · exact mt gate.2.2.2.mpr ne
  · exact gate.2.2.1

private theorem ready (gate : localAccess c i) (run : i.ready u = true) :
    (physical c flip i).ready (actual c flip busy u) = true := by
  by_cases x : i.name = c.payload
  · have s := gate.2.2.2.mp x
    cases k : i.kind <;>
      simp [Atom.ready,k,s,physical,x,actual] at run ⊢ <;> simp [run]
  · have a := unaffected gate x flip
    have b := unaffected gate x (!flip)
    cases k : i.kind <;>
      simp [Atom.ready,physical,x,actual,k,gate.1,gate.2.1,a,b] at run ⊢ <;> exact run

private theorem covers (c : Config) (b : Bool) :
    c.base = c.slot b ∨ c.base = c.slot (!b) := by cases b <;> simp [Config.slot]

private theorem commute (gate : localAccess c i) :
    (physical c flip i).apply (actual c flip busy u) = actual c flip busy (i.apply u) := by
  by_cases x : i.name = c.payload
  · have s := gate.2.2.2.mp x
    have cover := covers c flip
    cases k : i.kind <;> simp [physical,x,Atom.apply,k,actual,s,Table.applyAt,put,funext_iff] <;> grind
  · have a := unaffected gate x flip
    have b := unaffected gate x (!flip)
    have d := mt gate.2.2.2.mpr x
    have q := gate.1
    have y := gate.2.1
    cases k : i.kind <;>
      simp [physical,x,Atom.apply,k,actual,Table.applyAt,put,Ne.symm d,funext_iff] <;> grind

theorem work (gate : localAccess c i) (run : i.ready u = true) :
    let w := actual c flip busy u
    evalWith Table.step w.1 w.2 [(physical c flip i).instr] =
      some (actual c flip busy (i.apply u)) := by
  rw [← commute gate]
  exact ParInterleave.one (ready gate run)

-- 逻辑 free 在发送点让出生产者名。实际只移动名字，并交换两个槽的角色。
private theorem sent (ok : c.Valid) (run : i.ready u = true)
    (k : i.kind = .free) (x : i.name = c.payload) (s : i.slot = c.base) :
    let w := actual c flip false u
    evalWith Table.step w.1 w.2 [.move c.payload c.queue] =
      some (actual c (!flip) true (i.apply u)) := by
  simp [Atom.ready,k,s] at run
  have live := run.2
  have cover := covers c flip
  have xq := ok.1.1
  have ne := apart ok flip
  have src : (actual c flip false u).1 c.payload = some (c.slot flip) := by simp [actual,live]
  have dst : (actual c flip false u).1 c.queue = none := by simp [actual,Ne.symm xq]
  dsimp only
  rw [move_unchanged _ _ src dst]
  simp [actual,Atom.apply,k,s,x,Table.applyAt,transfer,swap,put,live,funext_iff]
  grind

-- 此时生产者名可能已经绑定下一条消息。接收只清理另一槽。
private theorem received (ok : c.Valid) :
    let w := actual c flip true u
    evalWith Table.step w.1 w.2 c.delivery = some (actual c flip false u) := by
  obtain ⟨xq,xy,qy⟩ := ok.1
  have ne := apart ok flip
  let w := actual c flip true u
  have src : w.1 c.queue = some (c.slot (!flip)) := by simp [w,actual,Ne.symm xq]
  have dst : w.1 c.dest = none := by simp [w,actual,Ne.symm xy,Ne.symm qy]
  have got : transfer w.1 c.queue c.dest c.dest = some (c.slot (!flip)) := by
    simp [transfer,swap,Ne.symm qy,src]
  have live : w.2.live (c.slot (!flip)) = true := by simp [w,actual,Ne.symm ne]
  change evalWith Table.step w.1 w.2 _ = _
  simp [Port.delivery,evalWith,Owner.lower,Owner.resolve,src,dst,got,execute,Table.step,
    Table.lookup,Table.applyAt,live]
  simp [w,actual,put,transfer,swap,funext_iff]
  grind

-- 队列已满时，即使下一条消息准备好了，tryOffer 也只返回原状态。
theorem full (ok : c.Valid) (h : Heap) (live : u.2.live c.base = true) :
    let w := actual c flip true u
    let box : Mailbox.State c.queue := {env := w.1,heap := h}
    w.1 c.payload = some (c.slot flip) ∧ w.1 c.queue = some (c.slot (!flip)) ∧
    c.slot flip ≠ c.slot (!flip) ∧ Mailbox.tryOffer {} box c.payload = (false,box) := by
  have q : (actual c flip true u).1 c.queue = some (c.slot (!flip)) := by
    simp [actual,Ne.symm ok.1.1]
  refine ⟨by simp [actual,live],q,apart ok flip,Mailbox.rejected (Or.inr (Or.inl ?_))⟩
  simp only [q,ne_eq,reduceCtorEq,not_false_eq_true]

private theorem stays {h k : Heap} {e : Env} {s : Slot}
    (ne : i.slot ≠ s) (hit : i.ready u = true)
    (exec : evalWith Heap.step u.1 h [i.instr] = some (e,k)) :
    e = (i.apply u).1 ∧ k.data s = h.data s ∧ k.epoch s = h.epoch s := by
  cases i with
  | mk x slot kind =>
    change slot ≠ s at ne
    cases kind <;> simp [Atom.ready] at hit <;>
      simp [evalWith,Owner.lower,Owner.resolve,Atom.instr,hit.1,execute,Heap.step,Heap.lookup,
        Option.bind_eq_some_iff] at exec
    · obtain ⟨⟨_,rfl⟩,rfl⟩ := exec
      simp [Atom.apply,put,Ne.symm ne]
    all_goals
      obtain ⟨⟨_,_,rfl⟩,rfl⟩ := exec
      simp [Atom.apply,Heap.applyAt,put,Ne.symm ne]

-- 只要消息尚在队列，任意多条普通工作指令都保留其内容和世代。
theorem waiting {h k : Heap} {t : List Atom} {e : Env}
    (ok : c.Valid) (gate : ∀ i ∈ t, localAccess c i) (run : play u t = some v)
    (exec : evalWith Heap.step (actual c flip true u).1 h
      (t.map fun i => (physical c flip i).instr) = some (e,k)) :
    e = (actual c flip true v).1 ∧
    k.data (c.slot (!flip)) = h.data (c.slot (!flip)) ∧
    k.epoch (c.slot (!flip)) = h.epoch (c.slot (!flip)) := by
  induction t generalizing u h with
  | nil =>
    cases run
    change some (_,h) = some (e,k) at exec
    cases exec
    exact ⟨rfl,rfl,rfl⟩
  | cons i rest ih =>
    have perm := gate i List.mem_cons_self
    rw [play] at run
    split at run
    case isFalse => contradiction
    rename_i hit
    rw [List.map_cons,← List.singleton_append,eval_append] at exec
    obtain ⟨⟨env,mid⟩,step,tail⟩ := Option.bind_eq_some_iff.mp exec
    have ne : (physical c flip i).slot ≠ c.slot (!flip) := by
      by_cases x : i.name = c.payload
      · simpa [physical,x] using apart ok flip
      · simpa [physical,x] using unaffected perm x (!flip)
    obtain ⟨eq,data,epoch⟩ := stays ne (ready perm hit) step
    rw [commute perm] at eq
    subst env
    obtain ⟨env',d,g⟩ := ih (fun j m => gate j (List.mem_cons_of_mem _ m)) run tail
    exact ⟨env',d.trans data,g.trans epoch⟩

-- 接收端读取的就是队列中那一代的内容，随后只推进该槽的世代。
theorem delivered {h : Heap} {val : Nat} (ok : c.Valid)
    (data : h.data (c.slot (!flip)) = some val) :
    ∃ k, evalWith Heap.step (actual c flip true u).1 h c.delivery =
        some ((actual c flip false u).1,k) ∧
      k.acc = val ∧ k.data (c.slot (!flip)) = none ∧
      k.epoch (c.slot (!flip)) = h.epoch (c.slot (!flip)) + 1 ∧
      k.data (c.slot flip) = h.data (c.slot flip) ∧ k.epoch (c.slot flip) = h.epoch (c.slot flip) := by
  obtain ⟨xq,xy,qy⟩ := ok.1
  let e := (actual c flip true u).1
  have src : e c.queue = some (c.slot (!flip)) := by simp [e,actual,Ne.symm xq]
  have dst : e c.dest = none := by simp [e,actual,Ne.symm xy,Ne.symm qy]
  have got : transfer e c.queue c.dest c.dest = some (c.slot (!flip)) := by
    simp [transfer,swap,Ne.symm qy,src]
  have cleared : put (transfer e c.queue c.dest) c.dest none = (actual c flip false u).1 := by
    funext z
    simp [put,transfer,swap,e,actual]
    grind
  refine ⟨{h with
    acc := val
    data := put h.data (c.slot (!flip)) none
    epoch := put h.epoch (c.slot (!flip)) (h.epoch (c.slot (!flip)) + 1)},?_,?_⟩
  · change evalWith Heap.step e h _ = _
    simp [Port.delivery,evalWith,Owner.lower,Owner.resolve,src,dst,got,execute,Heap.step,
      Heap.lookup,Heap.applyAt,data,cleared]
  · simp [put,apart ok flip]

-- 每次同步只消耗对应一臂的原始指令，保留两臂内部顺序。
def bits (ts : List Tick) := ts.map fun
  | .work left => left
  | .send => true
  | .receive => false

def marker (c : Config) (i : Atom) : Prop :=
  i.kind = .free ∧ i.name = c.marker ∧ i.name ≠ c.payload ∧
  i.name ≠ c.queue ∧ i.name ≠ c.dest ∧ i.slot ≠ c.base ∧ i.slot ≠ c.spare

instance (c : Config) (i : Atom) : Decidable (marker c i) := by unfold marker; infer_instance

private theorem releaseMarker (gate : marker c i) (run : i.ready u = true) :
    let w := actual c flip false u
    evalWith Table.step w.1 w.2 [i.instr] = some (actual c flip false (i.apply u)) := by
  obtain ⟨_,_,x,q,d,s,b⟩ := gate
  have permit : localAccess c i := ⟨q,d,b,iff_of_false x s⟩
  simpa only [physical,ite_eq_right x] using work (flip := flip) (busy := false) permit run

-- 开放阶段只负责交接。调度结束时把槽位选择、队列占用和剩余指令交给出口。
abbrev Finish := Bool → Bool → List Atom → Option (List Instr)

def renderWith (endAt : Finish) (c : Config) : Bool → Bool → List Tick → List Atom → Option (List Instr)
  | flip, busy, [], rest => endAt flip busy rest
  | flip, busy, .work _ :: ts, i :: t =>
    if ordinary c i ∧ (i.kind = .free → i.name ≠ c.marker) then
      (renderWith endAt c flip busy ts t).map ((physical c flip i).instr :: ·)
    else none
  | flip, false, .send :: ts, i :: t =>
    if i.kind = .free ∧ i.name = c.payload ∧ i.slot = c.base then
      (renderWith endAt c (!flip) true ts t).map (.move c.payload c.queue :: ·)
    else none
  | flip, true, .receive :: ts, i :: t =>
    if marker c i then
      (renderWith endAt c flip false ts t).map fun rest => c.delivery ++ (i.instr :: rest)
    else none
  | _, _, _, _ => none

def drained : Finish
  | _, false, [] => some []
  | _, _, _ => none

abbrev render := renderWith drained

variable {ts : List Tick} {t : List Atom} {ops : List Instr}

-- 按调度归纳。普通工作不改变队列状态，发送交换两槽，接收归还旧槽。
def FinishOK (c : Config) (endAt : Finish) : Prop :=
  ∀ {flip busy u v t ops}, play u t = some v → endAt flip busy t = some ops →
    ∃ last, evalWith Table.step (actual c flip busy u).1 (actual c flip busy u).2 ops =
      some (actual c last false v)

theorem simulateWith {endAt : Finish} (closed : FinishOK c endAt) (ok : c.Valid) (run : play u t = some v)
    (pass : renderWith endAt c flip busy ts t = some ops) :
    ∃ last, evalWith Table.step (actual c flip busy u).1 (actual c flip busy u).2 ops =
      some (actual c last false v) := by
  induction ts generalizing flip busy u t ops with
  | nil => exact closed run pass
  | cons tick ts ih =>
    cases t with
    | nil => cases tick <;> cases busy <;> contradiction
    | cons i t =>
      rw [play] at run
      split at run
      case isFalse => contradiction
      rename_i hit
      cases tick with
      | work side =>
        rw [renderWith] at pass
        split at pass
        case isFalse => contradiction
        rename_i gate
        obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp pass
        obtain ⟨last,finish⟩ := ih run more
        refine ⟨last,?_⟩
        rw [← List.singleton_append,eval_append,work gate.1.1 hit]
        exact finish
      | send =>
        cases busy with
        | true => contradiction
        | false =>
          rw [renderWith] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp pass
          obtain ⟨last,finish⟩ := ih run more
          refine ⟨last,?_⟩
          rw [← List.singleton_append,eval_append,sent ok hit gate.1 gate.2.1 gate.2.2]
          exact finish
      | receive =>
        cases busy with
        | false => contradiction
        | true =>
          rw [renderWith] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp pass
          obtain ⟨last,finish⟩ := ih run more
          refine ⟨last,?_⟩
          rw [eval_append,received ok]
          simp only [Option.bind_some]
          rw [← List.singleton_append,eval_append,releaseMarker gate hit]
          exact finish

theorem simulate (ok : c.Valid) (run : play u t = some v)
    (pass : render c flip busy ts t = some ops) :
    ∃ last, evalWith Table.step (actual c flip busy u).1 (actual c flip busy u).2 ops =
      some (actual c last false v) := by
  apply simulateWith (endAt := drained) _ ok run pass
  intro f b a v t ops run done
  cases b <;> cases t <;> simp [drained] at done
  subst ops
  cases run
  exact ⟨f,rfl⟩

theorem split_exit {endAt : Finish} (ok : c.Valid)
    (pass : renderWith endAt c flip busy ts t = some ops) :
    ∃ f pending pre rest body tail,
      t = pre ++ rest ∧ ops = body ++ tail ∧ endAt f pending rest = some tail ∧
      ts.count .send + busy.toNat = ts.count .receive + pending.toNat ∧
      ts.count .send = releases c.payload pre ∧ ts.count .receive = releases c.marker pre := by
  induction ts generalizing flip busy t ops with
  | nil => exact ⟨flip,busy,[],t,[],ops,rfl,rfl,pass,by simp [releases]⟩
  | cons tick ts ih =>
    cases t with
    | nil => cases tick <;> cases busy <;> contradiction
    | cons i t =>
      cases tick with
      | work side =>
        rw [renderWith] at pass
        split at pass
        case isFalse => contradiction
        rename_i gate
        obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
        obtain ⟨f,b,pre,rest,body,tail,rfl,rfl,last,hyp⟩ := ih more
        refine ⟨f,b,i::pre,rest,(physical c flip i).instr :: body,tail,rfl,rfl,last,?_⟩
        by_cases h : i.kind = .free
        · simpa [List.count_cons,releases,List.countP_cons,h,gate.1.2 h,gate.2 h] using hyp
        · simpa [List.count_cons,releases,List.countP_cons,h] using hyp
      | send =>
        cases busy with
        | true => contradiction
        | false =>
          rw [renderWith] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
          obtain ⟨f,b,pre,rest,body,tail,rfl,rfl,last,hyp⟩ := ih more
          refine ⟨f,b,i::pre,rest,.move c.payload c.queue :: body,tail,rfl,rfl,last,?_⟩
          simpa [List.count_cons,releases,List.countP_cons,gate.1,gate.2.1,ok.2.2] using hyp
      | receive =>
        cases busy with
        | false => contradiction
        | true =>
          rw [renderWith] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
          obtain ⟨k,n,_⟩ := gate
          obtain ⟨f,b,pre,rest,body,tail,rfl,rfl,last,hyp⟩ := ih more
          refine ⟨f,b,i::pre,rest,c.delivery ++ (i.instr :: body),tail,rfl,by simp,last,?_⟩
          simpa [releases,List.countP_cons,k,n,Ne.symm ok.2.2,Nat.add_right_comm _ 1] using hyp

theorem paired (ok : c.Valid) (pass : render c flip busy ts t = some ops) :
    ts.count .send + busy.toNat = ts.count .receive ∧
    ts.count .send = releases c.payload t ∧ ts.count .receive = releases c.marker t := by
  obtain ⟨_,pending,_,rest,_,_,rfl,_,last,hyp⟩ := split_exit ok pass
  cases pending <;> cases rest <;> simp [drained] at last
  simpa using hyp

-- 在投影成 create 前区分本轮分配器与常驻分配器。消息可能活过创建它的那一轮。
def allowed (prog : Program) (c : Config) (st : Creation.State) : Bool :=
  ParChannel.allowed prog c.toPort &&
  !(ParScope.slots prog.left.body).contains c.spare &&
  !(ParScope.slots prog.right.body).contains c.spare &&
  prog.left.body.init.any fun
    | .root x s _ .value => x == c.payload && s == c.base
    | .alloc x s _ .value via => x == c.payload && s == c.base && (st.env via).isSome
    | _ => false

def emit (prog : Program) (c : Config) (ts : List Tick) : ParInterleave.Emit := fun st t =>
  if allowed prog c st ∧ c.Valid ∧ vacant c (ParInterleave.store st) then
    render c false false ts t
  else none

theorem balanced (prog : Program) (c : Config) (ts : List Tick) :
    ParInterleave.Balanced (emit prog c ts) := by
  intro st t ops refs run pass
  unfold emit at pass
  split at pass
  case isFalse => contradiction
  rename_i grant
  obtain ⟨last,done⟩ := simulate grant.2.1 run pass
  rw [idle grant.2.2 refs,idle grant.2.2 refs] at done
  exact done

variable {host : List Key} {hs : Dispatch.Cases Handler} {prog : Program}
  {piece : Piece} {x y : Aggregate.Value} {a b : List ParScope.Block}
  {l : Runs prog.left.body a x} {r : Runs prog.right.body b y}

def lower (host : List Key) (hs : Dispatch.Cases Handler) (prog : Program) (c : Config)
    (l : Runs prog.left.body a x) (r : Runs prog.right.body b y) (ts : List Tick) :=
  ParInterleave.lowerWith (emit prog c ts) host hs prog l r (bits ts)

theorem checked (pass : lower host hs prog c l r ts = some piece) :
    E.Capability.check host piece.code = some piece.plan :=
  ParInterleave.checked_with (balanced prog c ts) pass

theorem safe_prefix {full : Bool} {ks : List Key} {xs ys : List Instr}
    (pass : lower host hs prog c l r ts = some piece)
    (seen : Trace piece.code piece.plan xs ks full) (pre : ys <+: xs) :
    Owner.SafeRun ys :=
  (E.Capability.safe_prefix (checked pass) seen pre).2

theorem coverage {v : Aggregate.Value} {tag : Dispatch.Tag} {ks js : List Key} {xs ys : List Instr}
    (pass : lower host hs prog c l r ts = some piece)
    (path : Unified.Route prog.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    let s := spec prog x y
    ∃ st left right t work ops ns,
      ParInterleave.expand st (ParInterleave.names prog) a = some left ∧
      ParInterleave.expand st (ParInterleave.names prog) b = some right ∧
      weave (bits ts) left right = some t ∧ render c false false ts t = some work ∧
      ts.count .send = ts.count .receive ∧ ts.count .send = releases c.payload t ∧
      ts.count .receive = releases c.marker t ∧
      Resume.source ops = (front prog ++ s.pair.head) ++
        (Resume.source work ++ (Bundle.moves (s.left.fields ++ s.right.fields) ++ xs)) ∧
      Unwind.Complete host piece (hs.get tag) v ns ops ys (ks ++ js) := by
  obtain ⟨st,left,right,t,work,ops,ns,h,k,order,hit,src,done⟩ :=
    ParInterleave.coverage_with (balanced prog c ts) pass path use
  unfold emit at hit
  split at hit
  case isFalse => contradiction
  rename_i grant
  obtain ⟨count,a,b⟩ := paired grant.2.1 hit
  exact ⟨st,left,right,t,work,ops,ns,h,k,order,hit,count,a,b,src,done⟩

end SHITalgebra.L1.ParPipeline
