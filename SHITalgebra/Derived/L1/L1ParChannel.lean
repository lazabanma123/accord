import SHITalgebra.Derived.L1.L1ParInterleave
import SHITalgebra.Core.Concurrency.Mailbox

/-! 两臂循环共享一个单槽通道。左臂在本轮清理载荷前发送，右臂可以
    继续执行本轮指令，在自己的清理点接收。接收端结清后才复用载荷槽。 -/
namespace SHITalgebra.L1.ParChannel
open Owner
open ParInterleave (Atom Store play weave)
open ParScope (Program Runs front spec)
open Unwind (Piece Handler)
open E.Capability (Key Trace)

structure Port where
  payload : Name
  queue : Name
  dest : Name
  marker : Name

inductive Tick where
  | work (left : Bool)
  | send
  | receive
  deriving Repr, DecidableEq

-- 旧交错中两次局部清理的位置对应新调度的一次接收。发送不消耗旧指令。
def bits (ts : List Tick) : List Bool := ts.flatMap fun
  | .work left => [left]
  | .send => []
  | .receive => [true,false]

def Port.fresh (p : Port) : Prop :=
  p.payload ≠ p.queue ∧ p.payload ≠ p.dest ∧ p.queue ≠ p.dest

instance (p : Port) : Decidable p.fresh := by unfold Port.fresh; infer_instance

def Port.openWork (p : Port) (busy left : Bool) (i : Atom) : Prop :=
  i.name ≠ p.queue ∧ i.name ≠ p.dest ∧
  (busy = true → left = false ∧ i.name ≠ p.payload) ∧
  (i.kind = .free → i.name ≠ p.payload ∧ i.name ≠ p.marker)

instance (p : Port) (busy left : Bool) (i : Atom) : Decidable (p.openWork busy left i) := by
  unfold Port.openWork; infer_instance

def Port.delivery (p : Port) : List Instr :=
  [.move p.queue p.dest,.read p.dest,.free p.dest]

def render (p : Port) : Bool → List Tick → List Atom → Option (List Instr)
  | false, [], [] => some []
  | false, .send :: ts, t =>
    (render p true ts t).map (.move p.payload p.queue :: ·)
  | busy, .work left :: ts, i :: t =>
    if p.openWork busy left i then (render p busy ts t).map (i.instr :: ·) else none
  | true, .receive :: ts, i :: j :: t =>
    if i.kind = .free ∧ i.name = p.payload ∧ j.kind = .free ∧ j.name = p.marker ∧
        j.name ≠ p.queue ∧ j.name ≠ p.dest then
      (render p false ts t).map fun rest => p.delivery ++ (j.instr :: rest)
    else none
  | _, _, _ => none

-- 每个原始载荷的清理点恰好对应一次接收，不能用普通 work 跳过。
def releases (x : Name) (t : List Atom) :=
  t.countP fun i => i.kind == .free && i.name == x

theorem paired {p : Port} {busy : Bool} {ts : List Tick} {t : List Atom} {ops : List Instr}
    (distinct : p.payload ≠ p.marker) (pass : render p busy ts t = some ops) :
    ts.count .send + busy.toNat = ts.count .receive ∧
    ts.count .receive = releases p.payload t ∧
    ts.count .receive = releases p.marker t := by
  induction ts generalizing busy t ops with
  | nil => cases busy <;> cases t <;> simp [render,releases] at pass ⊢
  | cons tick ts ih =>
    cases tick with
    | send =>
      cases busy with
      | true => contradiction
      | false =>
        rw [render] at pass
        obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
        simpa [List.count_cons] using ih more
    | work arm =>
      cases t with
      | nil => cases busy <;> contradiction
      | cons i t =>
        rw [render] at pass
        split at pass
        case isFalse => contradiction
        rename_i permit
        obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
        have skip := permit.2.2.2
        by_cases h : i.kind = .free
        · simpa [List.count_cons,releases,List.countP_cons,h,(skip h).1,(skip h).2] using ih more
        · simpa [List.count_cons,releases,List.countP_cons,h] using ih more
    | receive =>
      cases busy with
      | false => contradiction
      | true =>
        match t with
        | [] | [_] => contradiction
        | i :: j :: t =>
          rw [render] at pass
          split at pass
          case isFalse => contradiction
          rename_i gate
          obtain ⟨ki,ni,kj,nj,_⟩ := gate
          obtain ⟨_,more,rfl⟩ := Option.map_eq_some_iff.mp pass
          simpa [releases,List.countP_cons,ki,ni,kj,nj,distinct,Ne.symm distinct] using ih more

def held (p : Port) (busy : Bool) (u : Store) : Store :=
  if busy then (transfer u.1 p.payload p.queue,u.2) else u

variable {p : Port} {u v : Store} {i : Atom} {busy left : Bool}

private theorem away (ne : i.name ≠ x) : (i.apply u).1 x = u.1 x := by
  cases h : i.kind <;> simp [Atom.apply,h,put,Ne.symm ne]

private theorem ordinary (ok : i.ready u = true) (permit : p.openWork busy left i) :
    evalWith Table.step (held p busy u).1 (held p busy u).2 [i.instr] =
      some (held p busy (i.apply u)) := by
  cases busy with
  | false => exact ParInterleave.one ok
  | true =>
    have x := (permit.2.2.1 rfl).2
    have q := permit.1
    have ready : i.ready (held p true u) = true := by
      cases h : i.kind <;> simp [Atom.ready,h,held,transfer,swap,x,q] at ok ⊢ <;> exact ok
    rw [ParInterleave.one ready]
    have same (a : Option Slot) :
        put (transfer u.1 p.payload p.queue) i.name a =
        transfer (put u.1 i.name a) p.payload p.queue := by
      funext z
      unfold transfer swap put
      grind
    cases h : i.kind <;> simp [Atom.apply,h,held,same]

private theorem received (fresh : p.fresh) (q : u.1 p.queue = none) (y : u.1 p.dest = none)
    (ready : i.ready u = true) (kind : i.kind = .free) (name : i.name = p.payload) :
    evalWith Table.step (held p true u).1 u.2 p.delivery = some (i.apply u) := by
  obtain ⟨xq,xy,qy⟩ := fresh
  simp [Atom.ready,kind,name] at ready
  let e := transfer u.1 p.payload p.queue
  have src : e p.queue = some i.slot := by simp [e,transfer,swap,Ne.symm xq,ready.1]
  have dst : e p.dest = none := by simp [e,transfer,swap,Ne.symm xy,Ne.symm qy,y]
  have got : transfer e p.queue p.dest p.dest = some i.slot := by
    simp [transfer,swap,Ne.symm qy,src]
  have clear : put (transfer e p.queue p.dest) p.dest none = put u.1 p.payload none := by
    funext z
    unfold e transfer swap put
    grind
  change evalWith Table.step e u.2 _ = _
  simp [evalWith,Owner.lower,Owner.resolve,Port.delivery,src,dst,got,execute,Table.step,
    Table.lookup,Table.applyAt,ready.2,Atom.apply,kind,name,clear]


private theorem next {t : List Atom} (ok : play u (i :: t) = some v) :
    i.ready u = true ∧ play (i.apply u) t = some v := by
  rw [play] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

private theorem cat {xs ys : List Instr} {w : Store}
    (a : evalWith Table.step u.1 u.2 xs = some w)
    (b : evalWith Table.step w.1 w.2 ys = some v) :
    evalWith Table.step u.1 u.2 (xs ++ ys) = some v := by
  rw [eval_append,a]
  exact b

-- 从接收点的原始 free 反推发送时已有载荷。等待期间只允许无关操作。
theorem simulate {ts : List Tick} {t : List Atom} {ops : List Instr}
    (fresh : p.fresh) (q : u.1 p.queue = none) (y : u.1 p.dest = none)
    (run : play u t = some v) (plan : render p busy ts t = some ops) :
    (busy = true → ∃ s, u.1 p.payload = some s) ∧
    evalWith Table.step (held p busy u).1 (held p busy u).2 ops = some v := by
  induction ts generalizing busy u t ops with
  | nil =>
    cases busy <;> cases t <;> simp [render] at plan
    subst ops
    cases run
    exact ⟨by simp,rfl⟩
  | cons tick ts ih =>
    cases tick with
    | send =>
      cases busy with
      | true => contradiction
      | false =>
        rw [render] at plan
        obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp plan
        obtain ⟨live,ok⟩ := ih q y run more
        obtain ⟨_,src⟩ := live rfl
        exact ⟨by simp,cat (u := u) (move_unchanged Table.step u.2 src q) ok⟩
    | work arm =>
      cases t with
      | nil => cases busy <;> contradiction
      | cons i t =>
        rw [render] at plan
        split at plan
        case isFalse => contradiction
        rename_i permit
        obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp plan
        obtain ⟨ready,tail⟩ := next run
        obtain ⟨live,ok⟩ := ih ((away permit.1).trans q) ((away permit.2.1).trans y) tail more
        refine ⟨fun h => ?_,cat (ordinary ready permit) ok⟩
        rw [← away (u := u) (permit.2.2.1 h).2]
        exact live h
    | receive =>
      cases busy with
      | false => contradiction
      | true =>
        match t with
        | [] | [_] => contradiction
        | i :: j :: t =>
          rw [render] at plan
          split at plan
          case isFalse => contradiction
          rename_i gate
          obtain ⟨k,n,_,_,jq,jy⟩ := gate
          obtain ⟨rest,more,rfl⟩ := Option.map_eq_some_iff.mp plan
          obtain ⟨ready,tail⟩ := next run
          obtain ⟨ready',tail'⟩ := next tail
          have first := received fresh q y ready k n
          have q' := (away (u := u) (i := i) (n ▸ fresh.1 : i.name ≠ p.queue)).trans q
          have y' := (away (u := u) (i := i) (n ▸ fresh.2.1 : i.name ≠ p.dest)).trans y
          have done := (ih ((away jq).trans q') ((away jy).trans y') tail' more).2
          refine ⟨fun _ => ⟨i.slot,?_⟩,cat (u := held p true u) first
            (cat (ParInterleave.one ready') done)⟩
          simp [Atom.ready,k,n] at ready
          exact ready.1


-- 两个同步点采用 Mailbox 的开放、无借用状态。中间堆可因右臂的工作而变化。
theorem mailbox {e : Env} (h : Heap) (fresh : p.fresh) (src : e p.payload = some s)
    (q : e p.queue = none) (y : e p.dest = none) :
    let sent := transfer e p.payload p.queue
    let received := transfer sent p.queue p.dest
    Mailbox.offer {} (⟨e,h,false,false⟩ : Mailbox.State p.queue) p.payload =
      some ⟨sent,h,false,false⟩ ∧
    sent p.payload = none ∧ sent p.queue = some s ∧
    Mailbox.take {} (⟨sent,h,false,false⟩ : Mailbox.State p.queue) p.dest =
      some ⟨received,h,false,false⟩ ∧
    received p.queue = none ∧ received p.dest = some s := by
  obtain ⟨xq,xy,qy⟩ := fresh
  have a : transfer e p.payload p.queue p.queue = some s := by
    simp [transfer,swap,Ne.symm xq,src]
  have b : transfer e p.payload p.queue p.dest = none := by
    simp [transfer,swap,Ne.symm xy,Ne.symm qy,y]
  have first : TransferExit.send {} e p.payload p.queue =
      some (transfer e p.payload p.queue) :=
    TransferExit.send_iff.mpr ⟨rfl,rfl,⟨s,src⟩,q,rfl⟩
  have second : TransferExit.send {} (transfer e p.payload p.queue) p.queue p.dest =
      some (transfer (transfer e p.payload p.queue) p.queue p.dest) :=
    TransferExit.send_iff.mpr ⟨rfl,rfl,⟨s,a⟩,b,rfl⟩
  refine ⟨?_,by simp [transfer,swap,q],a,?_,?_,?_⟩
  · change (do let e' ← TransferExit.send {} e p.payload p.queue
               pure (⟨e',h,false,false⟩ : Mailbox.State p.queue)) = _
    rw [first]; rfl
  · change (do let e' ← TransferExit.send {} (transfer e p.payload p.queue) p.queue p.dest
               pure (⟨e',h,false,false⟩ : Mailbox.State p.queue)) = _
    rw [second]; rfl
  · simp [transfer,swap,Ne.symm xy,Ne.symm qy,y]
  · simp [transfer,swap,Ne.symm qy,Ne.symm xq,src]

-- 两个同步位置都绑定在本轮创建的普通局部值上。通道名和接收名独立保留。
def localValue (a : ParScope.Round) (x : Name) : Bool :=
  a.init.any fun
    | .root y _ _ .value | .alloc y _ _ .value _ => x == y
    | _ => false

def allowed (prog : Program) (port : Port) : Bool :=
  let locals := bindings (ParScope.head (prog.left.body.init ++ prog.right.body.init))
  localValue prog.left.body port.payload && localValue prog.right.body port.marker &&
    port.payload != port.marker && !locals.contains port.queue && !locals.contains port.dest

def emit (prog : Program) (port : Port) (ts : List Tick) : ParInterleave.Emit := fun st t =>
  if allowed prog port ∧ port.fresh ∧ st.env port.queue = none ∧ st.env port.dest = none then
    render port false ts t
  else none

theorem balanced (prog : Program) (port : Port) (ts : List Tick) :
    ParInterleave.Balanced (emit prog port ts) := by
  intro st t ops _ run hit
  unfold emit at hit
  split at hit
  · rename_i grant
    exact (simulate grant.2.1 grant.2.2.1 grant.2.2.2 run hit).2
  · contradiction

variable {host : List Key} {hs : Dispatch.Cases Handler} {prog : Program} {port : Port}
  {ts : List Tick} {piece : Piece} {x y : Aggregate.Value} {a b : List ParScope.Block}
  {l : Runs prog.left.body a x} {r : Runs prog.right.body b y}

def lower (host : List Key) (hs : Dispatch.Cases Handler) (prog : Program) (port : Port)
    (l : Runs prog.left.body a x) (r : Runs prog.right.body b y) (ts : List Tick) :=
  ParInterleave.lowerWith (emit prog port ts) host hs prog l r (bits ts)

theorem checked (pass : lower host hs prog port l r ts = some piece) :
    E.Capability.check host piece.code = some piece.plan :=
  ParInterleave.checked_with (balanced prog port ts) pass

theorem safe_prefix {full : Bool} {ks : List Key} {xs ys : List Instr}
    (pass : lower host hs prog port l r ts = some piece)
    (seen : Trace piece.code piece.plan xs ks full) (pre : ys <+: xs) :
    Owner.SafeRun ys :=
  (E.Capability.safe_prefix (checked pass) seen pre).2

theorem coverage {v : Aggregate.Value} {tag : Dispatch.Tag} {ks js : List Key} {xs ys : List Instr}
    (pass : lower host hs prog port l r ts = some piece)
    (path : Unified.Route prog.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    let s := spec prog x y
    ∃ st left right t work ops ns,
      ParInterleave.expand st (ParInterleave.names prog) a = some left ∧
      ParInterleave.expand st (ParInterleave.names prog) b = some right ∧
      weave (bits ts) left right = some t ∧ render port false ts t = some work ∧
      ts.count .send = ts.count .receive ∧ ts.count .receive = releases port.payload t ∧
      ts.count .receive = releases port.marker t ∧
      Resume.source ops = (front prog ++ s.pair.head) ++
        (Resume.source work ++ (Bundle.moves (s.left.fields ++ s.right.fields) ++ xs)) ∧
      Unwind.Complete host piece (hs.get tag) v ns ops ys (ks ++ js) := by
  obtain ⟨st,left,right,t,work,ops,ns,h,k,order,hit,src,done⟩ :=
    ParInterleave.coverage_with (balanced prog port ts) pass path use
  unfold emit at hit
  split at hit
  · rename_i grant
    have ne : port.payload ≠ port.marker := by
      have ok := grant.1
      simp [allowed] at ok
      exact ok.1.1.2
    obtain ⟨count,a,b⟩ := paired ne hit
    exact ⟨st,left,right,t,work,ops,ns,h,k,order,hit,count,a,b,src,done⟩
  · contradiction

end SHITalgebra.L1.ParChannel
