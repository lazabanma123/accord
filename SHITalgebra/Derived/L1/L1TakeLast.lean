import SHITalgebra.Derived.L1.L1RecUse

/-! take_last 的两个静态出口。给最后一个元素预留独立的逻辑槽，前缀长度任意。
    容器根是分配器，成功载荷必须把所有局部祖先一并带走。 -/
namespace SHITalgebra.L1.TakeLast
open Owner Creation
open Owner.Dynamic (Stack)
open RecGrow (Layout Ready)
open Unwind (Context Handler Piece)
open Dispatch (Tag Cases)
open E.Capability (Key Trace)
open Aggregate (Value)

structure Program where
  layout : Layout
  setup : List Event
  slot : Slot
  deps : Value

def Program.ops (u : Program) := u.setup.map Event.instr
def Program.names (u : Program) := bindings u.ops

-- 输入按空或「前缀 + 末元」分解，前缀按原顺序构造。
inductive Input where
  | empty
  | last (init : List Nat) (value : Nat)

def Input.tag : Input → Tag
  | .empty => .err
  | .last .. => .ok

def Input.ofList (xs : List Nat) : Input :=
  match xs.getLast? with
  | none => .empty
  | some v => .last xs.dropLast v

theorem split_last (xs : List Nat) (v : Nat) :
    Input.ofList (xs ++ [v]) = .last xs v := by simp [Input.ofList]

def payload (u : Program) : Tag → Value
  | .err => .plain
  | .ok => .pair u.deps (.owned u.layout.box)

-- 根移交后复用旧名 box 持有末元。活名字在出口只登记一次。
def exitNames (l : Layout) (ns : List Name) := (ns ++ [l.ret,l.box]).eraseDups
def names (u : Program) := exitNames u.layout u.names

def ReadyIn (l : Layout) (s : Slot) (st : State) (ns : List Name) :=
  Ready l st ns ∧ s < l.base ∧ st.table.live s = false

instance (l : Layout) (s : Slot) (st : State) (ns : List Name) : Decidable (ReadyIn l s st ns) := by
  unfold ReadyIn
  infer_instance

abbrev ReadyAt (u : Program) (st : State) := ReadyIn u.layout u.slot st u.names

def moved (l : Layout) (st : State) : State :=
  { st with env := transfer st.env l.box l.ret }

def add (l : Layout) (st : State) (s p : Slot) : State :=
  ⟨put st.env l.box (some s),{st.table with live := put st.table.live s true},
   st.history.add s .value (some p)⟩

def summary (u : Program) (st : State) (p : Slot) : Tag → State
  | .err => moved u.layout st
  | .ok => add u.layout (moved u.layout st) u.slot p

def extra (l : Layout) (s : Slot) (n v : Nat) : List Event :=
  [.alloc l.box s v .value l.ret,.move l.box (l.base+n),.move (l.base+n) l.box]

def code (u : Program) : Input → List Instr
  | .empty => RecGrow.code u.layout []
  | .last vs v => (RecGrow.pre u.layout vs ++ extra u.layout u.slot vs.length v).map Event.instr ++
      RecGrow.release u.layout vs.length

variable {u : Program} {st : State} {p : Slot} {f : E.State} {w : Stack}
  {l : Layout} {s : Slot} {ns : List Name} {n : Nat}

theorem absent (ctx : Context st ns f)
    (ok : Dynamic.OK l.base w) (d : w.depth = n)
    (outer : ∀ x, x < l.base → w.state.env x = transfer st.env l.box l.ret x)
    (low : s < l.base) (free : st.table.live s = false)
    (inside : ∀ i, i < n → w.state.env (l.base+i) = some (l.base+i)) :
    w.state.table.live s = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨z,hit⟩ := (ok.core.owns.cover s).mp live
  by_cases small : z < l.base
  · rw [outer z small] at hit
    have old := (ctx.good.owns.cover s).mpr ⟨swap l.box l.ret z,hit⟩
    simp [free] at old
  have high := Nat.le_of_not_lt small
  have lt := (ok.dense z high).mp (by simp [hit])
  rw [d] at lt
  have cell := inside (z-l.base) (Nat.lt_of_add_lt_add_left
    (show l.base + (z-l.base) < l.base + n by rwa [Nat.add_sub_of_le high]))
  rw [Nat.add_sub_of_le high,hit] at cell
  cases cell
  exact small low

-- 末元与其它元素一样进入容器。pop 恢复原来的名字，保留同一槽和分配边。
theorem take (ok : Dynamic.OK l.base w) (box : l.box < l.base) (ret : l.ret < l.base)
    (gone : w.state.env l.box = none) (root : w.state.env l.ret = some p)
    (parent : p ∈ w.state.history.allocators) (free : w.state.table.live s = false)
    (v : Nat) :
    let last : Stack := ⟨add l w.state s p,w.depth⟩
    (∃ full, Dynamic.grow l.base w l.box ⟨s,v,l.ret⟩ = some full ∧
      Dynamic.pop l.base full l.box = some (last,some s)) ∧
    scan w.state (extra l s w.depth v) = some last.state ∧ Dynamic.OK l.base last := by
  let top := l.base+w.depth
  let a := add l w.state s p
  have ne : top ≠ l.box := Nat.ne_of_gt (Nat.lt_of_lt_of_le box (Nat.le_add_right _ _))
  have vacant : w.state.env top = none := Option.not_isSome_iff_eq_none.mp (by
    rw [ok.dense top (Nat.le_add_right _ _)]
    exact Nat.lt_irrefl _)
  have leaf : s ∉ a.history.allocators := by
    intro hit
    have live := ok.core.recorded.current s hit
    simp [free] at live
  have made : step w.state (.alloc l.box s v .value l.ret) = some a := by
    simp [step,History.record,root,parent,Event.instr,evalWith,Owner.lower,resolve,gone,
      execute,Table.step,free,a,add]
  let full : Stack := ⟨{a with env := transfer a.env l.box top},w.depth+1⟩
  have src : a.env l.box = some s := by simp [a,add,put]
  have dst : a.env top = none := by simp [a,add,put,ne,vacant]
  obtain ⟨_,_,out,hit,_⟩ := move_spec (step_sound ok.core made).1.owns src dst
  have one : step a (.move l.box top) = some full.state := by
    simp [step,History.record,Event.instr,move_unchanged Table.step a.table src dst,full]
  have back : transfer full.state.env top l.box = a.env := by
    funext z
    change a.env (swap l.box top (swap top l.box z)) = a.env z
    by_cases eq : z = top
    · simp [eq,swap]
    by_cases other : z = l.box
    · simp [other,swap,ne,Ne.symm ne]
    simp [swap,eq,other]
  have two : step full.state (.move top l.box) = some a := by
    change full.state.env top = some s at hit
    change full.state.env l.box = none at out
    simp [step,History.record,Event.instr,move_unchanged Table.step full.state.table hit out,back]
    <;> rfl
  have grown : Dynamic.grow l.base w l.box ⟨s,v,l.ret⟩ = some full := by
    simp [Dynamic.grow,guard,box,ret,made,Dynamic.push,src,leaf,
      show l.base+w.depth = top from rfl,one]
    rfl
  have popped : Dynamic.pop l.base full l.box = some (⟨a,w.depth⟩,some s) := by
    simp [Dynamic.pop,show full.depth = w.depth+1 from rfl,guard,box,
      show l.base+w.depth = top from rfl,show full.state.env top = some s from hit,two]
  exact ⟨⟨full,grown,popped⟩,by simp [extra,scan,made,show l.base+w.depth = top from rfl,one,two]; rfl,
    (Dynamic.popped (Dynamic.grown ok grown).1 popped).1⟩

theorem retained {h : History} {t b : Table} (ok : h.OK t) (dead : t.live s = false)
    (keep : h.retain b = st.history) (p : Slot) :
    (h.add s .value (some p)).retain {b with live := put b.live s true} =
      st.history.add s .value (some p) := by
  have same (x : Slot) (live : t.live x = true) : put b.live s true x = b.live x := by
    have ne : x ≠ s := by rintro rfl; simp [dead] at live
    simp [put,ne]
  have cs := List.filter_congr (l := h.created) (p := put b.live s true) (q := b.live)
    (fun x mem => same x ((ok.cover x).mp mem))
  have es := List.filter_congr (l := h.links) (p := fun e => put b.live s true e.1)
    (q := fun e => b.live e.1) (fun x mem => same x.1 (ok.child mem))
  have ps := List.filter_congr (l := h.allocators) (p := put b.live s true) (q := b.live)
    (fun x mem => same x (ok.current x mem))
  rw [← keep]
  simp [History.add,History.retain,cs,es,ps,show put b.live s true s = true by simp [put]]

theorem abstractExit (ctx : Context st ns f) (r : ReadyIn u.layout u.slot st ns)
    (src : st.env u.layout.box = some p) (t : Tag) :
    ∃ g, Context (summary u st p t) (exitNames u.layout ns) g := by
  have gone := r.1.2.2.2.2.1
  have parent : p ∈ st.history.allocators := by
    obtain ⟨q,mem,eq⟩ := r.1.2.2.2.2.2.2.2
    rw [src] at eq
    cases eq
    exact mem
  have first : step st (.move u.layout.box u.layout.ret) = some (moved u.layout st) := by
    simp [step,History.record,Event.instr,move_unchanged Table.step st.table src gone,moved]
  obtain ⟨g,mid,_⟩ := Unwind.enter ctx (by simp [scan,first] :
    scan st [.move u.layout.box u.layout.ret] = some (moved u.layout st))
  cases t with
  | err =>
    refine ⟨g,{mid with live := ?_}⟩
    intro x a hit
    have mem := mid.live x a hit
    simp [bindings,Event.instr] at mem
    simp [exitNames]
    grind
  | ok =>
    obtain ⟨_,_,empty,got,_⟩ := move_spec ctx.good.owns src gone
    have second : step (moved u.layout st) (.alloc u.layout.box u.slot 0 .value u.layout.ret) =
        some (summary u st p .ok) := by
      simp [step,moved,History.record,got,parent,Event.instr,evalWith,Owner.lower,resolve,
        empty,execute,Table.step,r.2.2,summary,add]
    obtain ⟨k,last,_⟩ := Unwind.enter mid (by simp [scan,second] :
      scan (moved u.layout st) [.alloc u.layout.box u.slot 0 .value u.layout.ret] =
        some (summary u st p .ok))
    refine ⟨k,{last with live := ?_}⟩
    intro x a hit
    simpa [exitNames,bindings,Event.instr,List.append_assoc] using last.live x a hit

def events (u : Program) : Input → List Event
  | .empty => RecGrow.pre u.layout []
  | .last vs v => RecGrow.pre u.layout vs ++ extra u.layout u.slot vs.length v

-- 清理只遍历剩下的前缀。具体表和静态摘要在这一点重新相等。
theorem concrete (ctx : Context st ns f) (r : ReadyIn u.layout u.slot st ns)
    (src : st.env u.layout.box = some p) (input : Input) :
    ∃ g, Context (summary u st p input.tag) (exitNames u.layout ns) g ∧
      f.advance (code u input) = some g ∧
      ∃ w : Stack, scan st (events u input) = some w.state ∧
        Dynamic.clear u.layout.base w = some ⟨summary u st p input.tag,0⟩ := by
  obtain ⟨g,abstract⟩ := abstractExit (u := u) ctx r src input.tag
  refine ⟨g,abstract,?_⟩
  cases input with
  | empty =>
    obtain ⟨k,step,env,tab,w,clear,ran,_⟩ := RecGrow.collapsed ctx r.1 []
    have eq : k = g := Frame.same_frame (env.trans abstract.env.symm) (by simp)
    rw [env,tab] at clear
    exact ⟨eq ▸ step,w,ran,clear⟩
  | last vs val =>
    let l := u.layout
    obtain ⟨w,q,ran,d,ok,_,old,gone,root,inside,outer,keep⟩ := RecGrow.delivered ctx r.1 vs
    rw [src] at old
    cases old
    have dead := absent ctx ok d outer r.2.1 r.2.2 inside
    have parent : p ∈ w.state.history.allocators := by
      obtain ⟨q,mem,eq⟩ := r.1.2.2.2.2.2.2.2
      rw [src] at eq
      cases eq
      rw [← keep,History.retain] at mem
      exact (List.mem_filter.mp mem).1
    obtain ⟨_,scanOK,rest⟩ := take ok r.1.1 r.1.2.2.1 gone root parent dead val
    rw [d] at scanOK
    obtain ⟨mid,inner,head⟩ := Unwind.enter ctx (RecGrow.scan_append ran scanOK)
    obtain ⟨h,wf,proj⟩ := inner.heap
    let a : Stack := ⟨add l w.state u.slot p,w.depth⟩
    change Dynamic.OK l.base a at rest
    obtain ⟨last,_,clear,good,zero,_,_,_,same,_⟩ := Dynamic.cleared rest wf proj
    have env : last.state.env = (summary u st p .ok).env := by
      funext x
      change last.state.env x = put (transfer st.env l.box l.ret) l.box (some u.slot) x
      by_cases low : x < l.base
      · rw [same x low]
        change put w.state.env l.box (some u.slot) x = _
        simp [put,outer x low,l]
      have high := Nat.le_of_not_lt low
      have vacant := good.dense x high
      rw [zero,Nat.add_zero] at vacant
      have free : st.env x = none := by
        cases hit : st.env x with
        | none => rfl
        | some t => exact (low (r.1.2.2.2.2.2.1 x (ctx.live x t hit))).elim
      have dx : x ≠ l.box := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.1.1 high)
      have dy : x ≠ l.ret := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.1.2.2.1 high)
      simp [low] at vacant
      simp [put,dx,dy,transfer,swap,free,vacant]
    have done := clear
    obtain ⟨⟨e,t⟩,typed,more⟩ := Option.bind_eq_some_iff.mp clear
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [RecGrow.releases rest,show a.depth = vs.length from d] at typed
    obtain ⟨k,out,tail⟩ := Unwind.advance (more := exitNames u.layout ns) inner good.core typed
      (by intro x s hit; rw [env] at hit; exact abstract.live x s hit)
    have eq : k = g := Frame.same_frame (out.env.trans (env.trans abstract.env.symm)) (by simp)
    have tables : t = (summary u st p .ok).table :=
      out.table.symm.trans (eq ▸ abstract.table : k.table = _)
    have history : a.state.history.retain t = (summary u st p .ok).history := by
      rw [tables]
      exact retained ok.core.recorded dead keep p
    subst k
    refine ⟨Target.cat head tail,a,RecGrow.scan_append ran scanOK,?_⟩
    change Dynamic.clear l.base a = some ⟨⟨e,t,a.state.history.retain t⟩,0⟩ at done
    change e = (summary u st p .ok).env at env
    rw [history,env,tables] at done
    exact done

structure Plan where
  entry : State
  root : Slot
  exits : Cases Piece

-- 检查两臂，不读取输入长度或内容。deps 只列出随末元交付的外层资源。
def compile (host : List Key) (hs : Cases Handler) (u : Program) : Option Plan := do
  let st ← scan {} u.setup
  guard (ReadyAt u st)
  let p ← st.env u.layout.box
  let yes ← Unwind.close host (summary u st p .ok) (names u) (payload u .ok) hs.ok
  let no ← Unwind.close host (summary u st p .err) (names u) (payload u .err) hs.err
  return ⟨st,p,yes,no⟩

variable {host : List Key} {hs : Cases Handler} {plan : Plan}

theorem accepted (pass : compile host hs u = some plan) :
    (∃ f, Context plan.entry u.names f ∧ Frame.start.advance u.ops = some f) ∧
    ReadyAt u plan.entry ∧ plan.entry.env u.layout.box = some plan.root ∧
    ∀ t, Unwind.close host (summary u plan.entry plan.root t) (names u)
      (payload u t) (hs.get t) = some (plan.exits.get t) := by
  obtain ⟨_,init,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,err,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  unfold guard at gate
  split at gate
  case isFalse => contradiction
  exact ⟨Unwind.enter Unwind.start init,by assumption,src,by intro t; cases t; exact ok; exact err⟩

def ops (u : Program) (i : Input) := u.ops ++ code u i

def instantiate (u : Program) (plan : Plan) (i : Input) :=
  (Piece.block (ops u i)).seq (plan.exits.get i.tag)

theorem checked (pass : compile host hs u = some plan) (i : Input) :
    let piece := instantiate u plan i
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨⟨_,ctx,setup⟩,r,src,exit⟩ := accepted pass
  obtain ⟨_,final,head,_⟩ := concrete ctx r src i
  have ok := (Unwind.block_checked (Target.cat setup head)).seq
    (Unwind.closed_exit final (exit i.tag))
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

theorem execution {ys : List Instr} {ks : List Key} (pass : compile host hs u = some plan)
    (i : Input) (use : Run (hs.get i.tag).body ys ks) :
    Unwind.Complete host (instantiate u plan i) (hs.get i.tag) (payload u i.tag)
      (names u) (ops u i) ys ks := by
  obtain ⟨⟨_,ctx,setup⟩,r,src,exit⟩ := accepted pass
  obtain ⟨_,final,head,_⟩ := concrete ctx r src i
  exact Unwind.complete_from (checked pass i) final (Target.cat setup head) (exit i.tag)
    (fun _ _ seen => Trace.next (ks := []) (.resource .done) seen) use

private theorem onlyFrees {env last : Env} {h k : Heap} (xs : List Name)
    (pass : evalWith Heap.step env h (xs.map Instr.free) = some (last,k))
    (live : (k.data s).isSome = true) : k.data s = h.data s := by
  induction xs generalizing env h with
  | nil => simp [evalWith,Owner.lower,execute] at pass; obtain ⟨_,rfl⟩ := pass; rfl
  | cons x xs ih =>
    rw [List.map_cons,← List.singleton_append,eval_append] at pass
    obtain ⟨⟨e,m⟩,step,more⟩ := Option.bind_eq_some_iff.mp pass
    cases src : env x with
    | none => simp [evalWith,Owner.lower,resolve,src] at step
    | some z =>
      cases data : h.data z with
      | none => simp [evalWith,Owner.lower,resolve,src,execute,Heap.step,Heap.lookup,data] at step
      | some val =>
        simp [evalWith,Owner.lower,resolve,src,execute,Heap.step,Heap.lookup,data] at step
        obtain ⟨rfl,rfl⟩ := step
        have eq := ih more
        rw [eq] at live ⊢
        by_cases ne : s = z
        · simp [Heap.applyAt,put,ne] at live
        simp [Heap.applyAt,put,ne]

private theorem extraValue {env last : Env} {h k : Heap} {v : Nat}
    (pass : evalWith Heap.step env h ((extra l s n v).map Event.instr) = some (last,k)) :
    k.data s = some v := by
  obtain ⟨⟨_,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp pass
  have moves {a b : Name} {e z : Env} {xs : List Op} {ys : List Instr}
      (m : Owner.lower e (.move a b :: ys) = some (z,xs)) :
      ∃ next, Owner.lower next ys = some (z,xs) := by
    cases hit : e a <;> by_cases free : e b = none <;>
      simp [Owner.lower,resolve,hit,free] at m
    obtain ⟨⟨_,_⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp m
    cases eq
    exact ⟨_,ran⟩
  rw [extra,List.map_cons,Event.instr,Owner.lower] at lo
  by_cases vacant : env l.box = none
  case neg => simp [resolve,vacant] at lo
  simp only [resolve,vacant,↓reduceIte,List.map_cons,List.map_nil,
    Event.instr] at lo
  obtain ⟨⟨_,_⟩,first,lo⟩ := Option.bind_eq_some_iff.mp lo
  cases first
  obtain ⟨⟨e,xs⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp lo
  obtain ⟨_,tail⟩ := moves tail
  obtain ⟨_,tail⟩ := moves tail
  cases tail
  cases eq
  cases hit : h.data s <;> simp [execute,Heap.step,hit] at more
  rw [← more.2]
  simp [put]

-- 对任意已通过检查的成功出口，交接后可从调用者的名字读出末元的初值。
-- 任意层的局部分配器都必须在返回包中，且其值和世代保持不变。
theorem returned (pass : compile host hs u = some plan) (vs : List Nat) (v : Nat) :
    let mid := summary u plan.entry plan.root .ok
    let xs := ops u (.last vs v)
    ∃ fields first received h k y,
      Unwind.connect (payload u .ok) hs.ok.pattern = some fields ∧
      Owner.run xs = some (mid.env,h) ∧
      Owner.run (xs ++ first) = some (received.env,k) ∧
      ResultExit.Delivered mid h (names u) fields received k ∧
      (u.layout.box,y) ∈ fields ∧ received.env y = some u.slot ∧
      evalWith Heap.step received.env k [.read y] = some (received.env,{k with acc := v}) ∧
      ∀ z a, mid.env z = some a → Bundle.Needs mid.history.links u.slot a →
        z ∈ fields.map Prod.fst ∧ k.data a = h.data a ∧ k.epoch a = h.epoch a := by
  obtain ⟨⟨_,ctx,setup⟩,r,src,exit⟩ := accepted pass
  obtain ⟨_,final,head,_⟩ := concrete ctx r src (.last vs v)
  simp only [Input.tag] at final
  have wf : NoFuture {} := by intro _ _ _ bad; cases bad
  obtain ⟨_,h,ran,proj,safe⟩ := Owner.sound wf empty_ok
    (Frame.advance_iff.mp (Target.cat setup head))
  rw [final.env] at ran
  rw [final.table] at proj
  have bound : (summary u plan.entry plan.root .ok).env u.layout.box = some u.slot := by
    simp [summary,add,put]
  have live := (final.good.owns.cover u.slot).mpr ⟨_,bound⟩
  rw [← proj] at live
  have value : h.data u.slot = some v := by
    have body := ran
    unfold Owner.run at body
    rw [code,List.map_append,← List.append_assoc,← List.append_assoc,eval_append] at body
    obtain ⟨⟨_,before⟩,init,rest⟩ := Option.bind_eq_some_iff.mp body
    rw [eval_append] at init
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp init
    exact (onlyFrees _ rest live).trans (extraValue done)
  have success := exit .ok
  obtain ⟨fields,shape,rest⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨⟨out,first⟩,step,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,k,hand,_,_,delivered⟩ := Unwind.delivered final.good safe proj step
  have mem : u.layout.box ∈ fields.map Prod.fst := by
    rw [(Unwind.connected shape).1]
    simp [payload,Aggregate.leaves]
  obtain ⟨⟨x,y⟩,field,eq⟩ := List.mem_map.mp mem
  change x = u.layout.box at eq
  subst x
  obtain ⟨s,old,_,_,got,keep⟩ := delivered.2.1 _ _ field
  rw [bound] at old
  cases old
  refine ⟨fields,first,out,h,k,y,shape,ran,?_,delivered,field,got,?_,?_⟩
  · unfold Owner.run ops
    rw [eval_append,ran]
    exact hand
  · have data := (keep _ .self).2.1.trans value
    simp [evalWith,Owner.lower,resolve,got,execute,Heap.step,Heap.lookup,data,Heap.applyAt]
  · intro z a owner need
    exact ⟨ResultExit.exports_ancestor delivered field bound need owner (final.live _ _ owner),
      (keep a need).2⟩

end SHITalgebra.L1.TakeLast
