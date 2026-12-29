import SHITalgebra.Derived.L1.L1RecChange
import SHITalgebra.Core.Storage.Dynamic

/-! 一个递归分支向容器加入一个叶节点。外层只交接容器根，内部名字和槽位
    从 base 起依次分配。返回后节点仍然存活，显式的容器清空点才回收它们。 -/
namespace SHITalgebra.L1.RecGrow
open Owner Creation
open Owner.Dynamic (Stack Member Covers)
open Unwind (Context Piece Handler)
open E.Capability (Key)
open Dispatch (Tag Cases)

structure Layout where
  base : Nat
  box : Name
  tmp : Name
  ret : Name

-- 外层保留任意有限组名字和槽。box 本身是内部节点的分配器。
def Ready (l : Layout) (st : State) (ns : List Name) : Prop :=
  l.box < l.base ∧ l.tmp < l.base ∧ l.ret < l.base ∧
  st.env l.tmp = none ∧ st.env l.ret = none ∧
  (∀ x ∈ ns, x < l.base) ∧ (∀ s ∈ st.history.created, s < l.base) ∧
  ∃ p ∈ st.history.allocators, st.env l.box = some p

instance (l : Layout) (st : State) (ns : List Name) : Decidable (Ready l st ns) := by
  unfold Ready
  infer_instance

def request (l : Layout) (d v : Nat) : Dynamic.Request := ⟨l.base + d,v,l.box⟩

def events (l : Layout) (d : Nat) : List Nat → List Event
  | [] => []
  | v :: vs => .alloc l.tmp (l.base+d) v .value l.box ::
      .move l.tmp (l.base+d) :: events l (d+1) vs

def requests (l : Layout) (d : Nat) : List Nat → List Dynamic.Request
  | [] => []
  | v :: vs => request l d v :: requests l (d+1) vs

structure Inv (l : Layout) (st : State) (w : Stack) : Prop where
  ok : Dynamic.OK l.base w
  outer : ∀ x, x < l.base → w.state.env x = st.env x
  inside : ∀ i, i < w.depth → w.state.env (l.base+i) = some (l.base+i)
  allocators : w.state.history.allocators = st.history.allocators
  erase : w.state.history.retain st.table = st.history
  spare : ∀ s, l.base + w.depth ≤ s → w.state.table.live s = false

variable {l : Layout} {st : State} {ns : List Name} {f : E.State}
  {w : Stack} {p : Slot}

theorem initial (ctx : Context st ns f) (r : Ready l st ns) : Inv l st ⟨st,0⟩ := by
  obtain ⟨_,_,_,_,_,names,slots,_⟩ := r
  have empty (x) (hx : l.base ≤ x) : st.env x = none := by
    cases h : st.env x with
    | none => rfl
    | some s => exact (Nat.not_lt_of_ge hx (names _ (ctx.live x s h))).elim
  have hist := ctx.good.recorded
  refine ⟨(Dynamic.new ctx.good empty).1,fun _ _ => rfl,by simp,rfl,?_,?_⟩
  · have created := List.filter_eq_self.mpr (fun s mem => (hist.cover s).mp mem)
    have edges : st.history.links.filter (fun e => st.table.live e.1) = st.history.links :=
      List.filter_eq_self.mpr fun _ mem => hist.child mem
    have providers := List.filter_eq_self.mpr hist.current
    simp [History.retain,created,edges,providers]
  · intro s bound
    exact Bool.eq_false_iff.mpr fun live =>
      (Nat.not_lt_of_ge bound (slots s ((hist.cover s).mpr live)))

-- 以外层根的保留槽和下一个空位构造成功的一步，无需假设 grow 预先通过。
theorem add (ctx : Context st ns f) (r : Ready l st ns) (inv : Inv l st w) (v : Nat) :
    ∃ u, Dynamic.grow l.base w l.tmp (request l w.depth v) = some u ∧
      scan w.state [.alloc l.tmp (l.base+w.depth) v .value l.box,
        .move l.tmp (l.base+w.depth)] = some u.state ∧
      u.depth = w.depth + 1 ∧ Inv l st u := by
  obtain ⟨box,tmp,_,empty,_,_,slots,parent,member,src⟩ := r
  let s := l.base + w.depth
  have free := inv.spare s (Nat.le_refl _)
  have vacant : w.state.env s = none := by
    cases hit : w.state.env s with
    | none => rfl
    | some slot =>
      have used := (inv.ok.dense s (Nat.le_add_right _ _)).mp (by simp [hit])
      exact (Nat.lt_irrefl s used).elim
  have outside : s ∉ st.history.created := fun mem =>
    Nat.not_lt_of_ge (Nat.le_add_right _ _) (slots _ mem)
  have dead := Bool.eq_false_iff.mpr (mt (ctx.good.recorded.cover s).mpr outside)
  have leaf : s ∉ st.history.allocators := fun mem => by
    have live := ctx.good.recorded.current s mem
    simp [dead] at live
  have freeName := (inv.outer _ tmp).trans empty
  have provider := (inv.outer _ box).trans src
  have ne : s ≠ l.tmp := Nat.ne_of_gt (Nat.lt_of_lt_of_le tmp (Nat.le_add_right _ _))
  let mid : State := ⟨put w.state.env l.tmp (some s),
    {w.state.table with live := put w.state.table.live s true},
    w.state.history.add s .value (some parent)⟩
  have made : step w.state (.alloc l.tmp s v .value l.box) = some mid := by
    simp [step,History.record,provider,inv.allocators,member,Event.instr,evalWith,
      Owner.lower,resolve,freeName,execute,Table.step,free,mid]
  let u : Stack := ⟨{mid with env := transfer mid.env l.tmp s},w.depth+1⟩
  have fromTmp : mid.env l.tmp = some s := by simp [mid,put]
  have toCell : mid.env s = none := by simp [mid,put,ne,vacant]
  have moved : step mid (.move l.tmp s) = some u.state := by
    simp [step,History.record,Event.instr,move_unchanged Table.step mid.table fromTmp toCell,u]
  have alloc : mid.history.allocators = st.history.allocators := inv.allocators
  have pass : Dynamic.grow l.base w l.tmp (request l w.depth v) = some u := by
    simp [Dynamic.grow,request,guard,tmp,box,show l.base + w.depth = s from rfl,
      made,Dynamic.push,fromTmp,alloc,leaf,moved,u]
  obtain ⟨ok,_,same,_⟩ := Dynamic.grown inv.ok pass
  refine ⟨u,pass,by simp [scan,show l.base + w.depth = s from rfl,made,moved],rfl,
    ok,fun x hx => (same x hx).trans (inv.outer x hx),?_,alloc,?_,?_⟩
  · intro i hi
    change i < w.depth + 1 at hi
    by_cases eq : i = w.depth
    · subst i
      exact (move_spec (step_sound inv.ok.core made).1.owns fromTmp toCell).2.2.2.1
    have a : l.base+i ≠ l.tmp := Nat.ne_of_gt (Nat.lt_of_lt_of_le tmp (Nat.le_add_right _ _))
    have b : l.base+i ≠ s := by unfold s; omega
    simp [u,transfer,swap,a,b,mid,put,inv.inside i (by omega)]
  · change (w.state.history.add s .value (some parent)).retain st.table = _
    exact Eq.trans (b := w.state.history.retain st.table)
      (by simp [History.retain,History.add,dead]) inv.erase
  · intro t bound
    change l.base + (w.depth+1) ≤ t at bound
    have diff : t ≠ s := by unfold s; omega
    simp [u,mid,put,diff,inv.spare t (by omega)]

theorem grow (ctx : Context st ns f) (r : Ready l st ns) (inv : Inv l st w) (vs : List Nat) :
    ∃ u, Dynamic.growAll l.base w l.tmp (requests l w.depth vs) = some u ∧
      scan w.state (events l w.depth vs) = some u.state ∧
      u.depth = w.depth + vs.length ∧ Inv l st u := by
  induction vs generalizing w with
  | nil => exact ⟨w,rfl,rfl,rfl,inv⟩
  | cons v vs ih =>
    obtain ⟨mid,one,scanOK,d,next⟩ := add ctx r inv v
    obtain ⟨last,more,scanned,depth,good⟩ := ih next
    rw [d] at more scanned depth
    refine ⟨last,by simp [requests,Dynamic.growAll,one,more],?_,by simp [depth]; omega,good⟩
    obtain ⟨_,first,second⟩ := Option.bind_eq_some_iff.mp scanOK
    obtain ⟨_,move,eq⟩ := Option.bind_eq_some_iff.mp second
    cases eq
    simp [events,scan,first,move,scanned]

def handoff (l : Layout) (w : Stack) : Stack :=
  ⟨{w.state with env := transfer w.state.env l.box l.ret},w.depth⟩

theorem moved (r : Ready l st ns) (inv : Inv l st w)
    (src : st.env l.box = some p) (cover : Covers l.base w [p]) :
    let u := handoff l w
    Dynamic.OK l.base u ∧ Covers l.base u [p] ∧
    u.state.env l.box = none ∧ u.state.env l.ret = some p ∧
    (∀ i, i < u.depth → u.state.env (l.base+i) = some (l.base+i)) ∧
    (∀ x, x < l.base → u.state.env x = transfer st.env l.box l.ret x) ∧
    step w.state (.move l.box l.ret) = some u.state := by
  obtain ⟨box,_,ret,_,vacant,_⟩ := r
  have bound := (inv.outer _ box).trans src
  have dst := (inv.outer _ ret).trans vacant
  obtain ⟨_,owns,gone,got,rest⟩ := move_spec inv.ok.core.owns bound dst
  have inside (x) (hx : l.base ≤ x) :
      (handoff l w).state.env x = w.state.env x :=
    rest _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le box hx)) (Nat.ne_of_gt (Nat.lt_of_lt_of_le ret hx))
  have mem (s) (hit : Member l.base (handoff l w) s) : Member l.base w s := by
    obtain ⟨x,hx,h⟩ := hit
    exact ⟨x,hx,(inside x hx).symm.trans h⟩
  refine ⟨⟨⟨owns,inv.ok.core.recorded⟩,?_,fun s hit => inv.ok.leaf s (mem s hit)⟩,
    fun s hit => cover s (mem s hit),gone,got,?_,?_,?_⟩
  · intro x hx
    rw [inside x hx]
    exact inv.ok.dense x hx
  · intro i hi
    exact (inside _ (Nat.le_add_right _ _)).trans (inv.inside i hi)
  · intro x hx
    apply inv.outer (swap l.box l.ret x)
    unfold swap
    split
    · exact ret
    split <;> assumption
  · simp [step,History.record,Event.instr,move_unchanged Table.step w.state.table bound dst,handoff]

def pre (l : Layout) (vs : List Nat) :=
  events l 0 vs ++ [Event.move l.box l.ret,.write l.ret vs.length]

theorem scan_append {s m z : State} {xs ys : List Event}
    (first : scan s xs = some m) (tail : scan m ys = some z) : scan s (xs ++ ys) = some z := by
  induction xs generalizing s with
  | nil => cases first; exact tail
  | cons e es ih =>
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp first
    simp [scan,one,ih rest]

-- 这里的返回点先于 clear。此刻容器根已交出，内部槽仍由实际名字持有。
theorem delivered (ctx : Context st ns f) (r : Ready l st ns) (vs : List Nat) :
    ∃ w p, scan st (pre l vs) = some w.state ∧ w.depth = vs.length ∧
      Dynamic.OK l.base w ∧ Covers l.base w [p] ∧ st.env l.box = some p ∧
      w.state.env l.box = none ∧ w.state.env l.ret = some p ∧
      (∀ i, i < vs.length → w.state.env (l.base+i) = some (l.base+i)) ∧
      (∀ x, x < l.base → w.state.env x = transfer st.env l.box l.ret x) ∧
      w.state.history.retain st.table = st.history := by
  obtain ⟨u,actual,scanned,d,inv⟩ := grow ctx r (initial ctx r) vs
  obtain ⟨p,_,src⟩ := r.2.2.2.2.2.2.2
  have init := initial ctx r
  have empty : Covers l.base ⟨st,0⟩ [p] := by
    rintro _ ⟨x,hx,hit⟩
    have bad := (init.ok.dense x hx).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
    exact (Nat.not_lt_of_ge hx bad).elim
  have allowed : (requests l 0 vs).all (Dynamic.permitted l.base st.env [p]) = true := by
    suffices ∀ n, (requests l n vs).all (Dynamic.permitted l.base st.env [p]) = true from this 0
    clear actual scanned d inv
    induction vs with
    | nil => intro n; rfl
    | cons v vs ih => intro n; simp [requests,ih,Dynamic.permitted,request,r.1,src]
  have cov := Dynamic.summary init.ok empty actual allowed
  obtain ⟨ok,cover,gone,got,inside,outer,move⟩ := moved r inv src cov
  change u.depth = 0 + vs.length at d
  rw [Nat.zero_add] at d
  refine ⟨handoff l u,p,?_,d,ok,cover,src,gone,got,fun i hi => inside i (d.symm ▸ hi),outer,inv.erase⟩
  have live := (ok.core.owns.cover p).mpr ⟨l.ret,got⟩
  have write : step (handoff l u).state (.write l.ret vs.length) = some (handoff l u).state := by
    simp [step,History.record,Event.instr,evalWith,Owner.lower,resolve,got,execute,
      Table.step,Table.lookup,live,Table.applyAt]
  exact scan_append scanned (by simp [scan,move,write])

def release (l : Layout) (n : Nat) :=
  (Dynamic.names l.base n).map Instr.free

theorem cleanup_all {env : Env} {xs : List Name} (once : xs.Nodup)
    (bound : ∀ x ∈ xs, env x ≠ none) : cleanup env xs = xs.map Instr.free := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨slot,src⟩ := Option.ne_none_iff_exists'.mp (bound x (by simp))
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp once
    have still : ∀ y ∈ xs, put env x none y ≠ none := by
      intro y mem
      have ne : y ≠ x := by rintro rfl; contradiction
      simpa [put,ne] using bound y (List.mem_cons_of_mem x mem)
    simp [cleanup,src,ih distinct still]

theorem releases (ok : Dynamic.OK l.base w) :
    cleanup w.state.env (Dynamic.names l.base w.depth) = release l w.depth := by
  apply cleanup_all
  · rw [Dynamic.names,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
      (fun ne eq => ne (Nat.add_left_cancel eq))
  · intro x mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have hit := (ok.dense _ (Nat.le_add_right _ i)).mpr
      (Nat.add_lt_add_left (List.mem_range.mp hi) l.base)
    exact Option.isSome_iff_ne_none.mp hit

def code (l : Layout) (vs : List Nat) :=
  (pre l vs).map Event.instr ++ release l vs.length

-- 以真实的清空步骤为界，消去节点名字，恢复入口的分配历史。
theorem collapsed (ctx : Context st ns f) (r : Ready l st ns) (vs : List Nat) :
    ∃ u, f.advance (code l vs) = some u ∧ u.env = transfer st.env l.box l.ret ∧
      u.table = st.table ∧
      ∃ v, Dynamic.clear l.base v = some ⟨⟨u.env,u.table,st.history⟩,0⟩ ∧
        scan st (pre l vs) = some v.state ∧ v.depth = vs.length := by
  obtain ⟨w,p,scanned,d,ok,_,src,_,_,_,outer,retain⟩ := delivered ctx r vs
  obtain ⟨mid,inner,head⟩ := Unwind.enter ctx scanned
  obtain ⟨h,wf,proj⟩ := inner.heap
  obtain ⟨v,k,clear,good,zero,_,_,_,same,_⟩ := Dynamic.cleared ok wf proj
  have saved := clear
  obtain ⟨⟨env,t⟩,typed,more⟩ := Option.bind_eq_some_iff.mp clear
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have names : env = transfer st.env l.box l.ret := by
    funext x
    by_cases small : x < l.base
    · exact (same x small).trans (outer x small)
    have high := Nat.le_of_not_lt small
    have gone := good.dense x high
    have unbound : st.env x = none := by
      cases hit : st.env x with
      | none => rfl
      | some s => exact (small (r.2.2.2.2.2.1 x (ctx.live x s hit))).elim
    have a : x ≠ l.box := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.1 high)
    have b : x ≠ l.ret := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.2.2.1 high)
    simp [small] at gone
    simp [transfer,swap,a,b,unbound,gone]
  rw [releases ok,d,← inner.env,← inner.table] at typed
  let u : E.State := ⟨env,t,good.core.owns,
    fun x absent => (frame_effect typed).2 x (mid.covers x absent)⟩
  have step : mid.advance (release l vs.length) = some u := Frame.advance_iff.mpr typed
  let dest : E.State := ⟨transfer st.env l.box l.ret,st.table,ctx.good.owns.transfer _ _,
    fun x absent => by rw [← ctx.table]; exact f.covers x absent⟩
  have eq : u = dest := Frame.same_frame names (by simp)
  have tables : u.table = st.table := eq ▸ (show dest.table = st.table from rfl)
  refine ⟨u,Target.cat head step,names,tables,w,?_,scanned,d⟩
  change t = st.table at tables
  change Dynamic.clear l.base w = some ⟨⟨env,t,w.state.history.retain t⟩,0⟩ at saved
  rw [show w.state.history.retain t = st.history by rw [tables,retain]] at saved
  exact saved

structure Program where
  layout : Layout
  setup : List Event
  after : Loop.Body

-- 擦去容器内部操作，只剩一个根的交接。输入长度和载荷都不参与编译。
def Program.outer (u : Program) : RecChange.Program 1 :=
  let base : Direct.Site := {owned := .owned u.layout.box, result := .owned u.layout.box,
                             into := .owned u.layout.ret}
  ⟨fun _ => {setup := u.setup, target := 0, up := {}, base},0,u.after⟩

def shape (l : Layout) (a : RecChange.Summary) (edge : RecChange.Link) : Bool :=
  match a.direct,edge.down,edge.up with
  | [.move x y],[],[] => x == l.box && y == l.ret && a.out.history == a.entry.history
  | _,_,_ => false

def compile (host : List Key) (hs : Cases Handler) (u : Program) : Option RecChange.Plan := do
  let q ← RecChange.compile host hs u.outer
  let (a,e) ← RecChange.build u.outer.defs 0
  guard (Ready u.layout q.summary.entry u.outer.root.names ∧ shape u.layout a e = true)
  return q

variable {host : List Key} {hs : Cases Handler} {u : Program} {plan : RecChange.Plan}

theorem accepted (pass : compile host hs u = some plan) :
    RecChange.compile host hs u.outer = some plan ∧
    Ready u.layout plan.summary.entry u.outer.root.names ∧
    plan.summary.out.history = plan.summary.entry.history ∧
    ∀ d, RecChange.trace u.outer.defs 0 d = some [.move u.layout.box u.layout.ret] := by
  obtain ⟨_,outer,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨a,e⟩,built,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  unfold guard at gate
  split at gate
  case isFalse => contradiction
  rename_i ok
  have eq := (RecChange.built built).1
  change RecChange.summarize u.outer.root = _ at eq
  rw [(RecChange.accepted outer).2.1] at eq
  cases eq
  obtain ⟨ready,form⟩ := ok
  unfold shape at form
  split at form
  case h_2 => contradiction
  rename_i x y direct down up
  simp at form
  obtain ⟨⟨rfl,rfl⟩,hist⟩ := form
  refine ⟨outer,ready,hist,?_⟩
  intro d
  induction d with
  | zero => simp [RecChange.trace,built,direct]
  | succ d ih =>
    have target : (u.outer.defs 0).target = 0 := rfl
    simp [RecChange.trace,built,target,down,up,ih]

def instantiate (u : Program) (plan : RecChange.Plan) (vs : List Nat) :=
  RecChange.instantiate u.outer plan (code u.layout vs)

-- 任何实现同一根交接、清理后恢复外层绑定的片段都可复用递归摘要和续体。
theorem refinement (pass : compile host hs u = some plan) (ops : List Instr)
    (reduce : ∀ {frame : E.State}, Context plan.summary.entry u.outer.root.names frame →
      Ready u.layout plan.summary.entry u.outer.root.names →
      ∃ actual, frame.advance ops = some actual ∧
        actual.env = transfer plan.summary.entry.env u.layout.box u.layout.ret) :
    (let piece := RecChange.instantiate u.outer plan ops
     E.Capability.check host piece.code = some piece.plan) ∧
    ∃ g, Context plan.summary.out u.outer.root.exitNames g ∧
      Frame.start.advance (u.outer.root.ops ++ ops) = some g := by
  obtain ⟨outer,ready,_,traces⟩ := accepted pass
  obtain ⟨_,src,_,body,edge⟩ := RecChange.accepted outer
  obtain ⟨f,_,ctx,_,setup,_⟩ := RecChange.contexts src
  obtain ⟨_,ran,_,g,exit,abstract⟩ := RecChange.checked outer 0
  change RecChange.trace u.outer.defs 0 _ = _ at ran
  rw [traces] at ran
  cases ran
  obtain ⟨p,_,bound⟩ := ready.2.2.2.2.2.2.2
  have moved := move_unchanged Table.step f.table
    (ctx.env ▸ bound : f.env u.layout.box = some p)
    (ctx.env ▸ ready.2.2.2.2.1 : f.env u.layout.ret = none)
  have exactStep := Frame.advance_iff.mp abstract
  rw [eval_append,Frame.advance_iff.mp setup] at exactStep
  change evalWith Table.step f.env f.table _ = _ at exactStep
  rw [moved,ctx.env] at exactStep
  obtain ⟨names,_⟩ := Prod.mk.inj (Option.some.inj exactStep)
  obtain ⟨actual,inside,visible⟩ := reduce ctx ready
  have same : actual = g := Frame.same_frame (visible.trans names) (by simp)
  subst actual
  have head := Target.cat setup inside
  have tail := Loop.emitted exit Control.finish_ok body () _ edge
  have valid := (Unwind.block_checked head).seq tail
  exact ⟨E.Capability.checked.mpr ⟨E.Program.check_iff.mpr valid.resource,valid.grants⟩,g,exit,head⟩

theorem checked (pass : compile host hs u = some plan) (vs : List Nat) :
    (let piece := instantiate u plan vs
     E.Capability.check host piece.code = some piece.plan) ∧
    ∃ g, Context plan.summary.out u.outer.root.exitNames g ∧
      Frame.start.advance (u.outer.root.ops ++ code u.layout vs) = some g := by
  apply refinement pass (code u.layout vs)
  intro frame ctx ready
  obtain ⟨g,step,names,_⟩ := collapsed ctx ready vs
  exact ⟨g,step,names⟩

-- 观察根已经交接、内部节点尚未清空的时刻，并与同一次执行的清理结果对照。
theorem lifetime (pass : compile host hs u = some plan) (vs : List Nat) :
    let l := u.layout
    ∃ w : Stack, ∃ p h last k,
      Owner.run (u.outer.root.ops ++ (pre l vs).map Event.instr) = some (w.state.env,h) ∧
      Owner.run (u.outer.root.ops ++ code l vs) = some (last,k) ∧
      w.state.env l.box = none ∧ w.state.env l.ret = some p ∧ last l.ret = some p ∧
      k.data p = h.data p ∧ k.epoch p = h.epoch p ∧
      (∀ i, i < vs.length →
        let s := l.base + i
        w.state.env s = some s ∧ (h.data s).isSome = true ∧
        (s,p) ∈ w.state.history.links ∧
        Bundle.release w.state.history.links w.state.table (.use (.slot p) .free) = none ∧
        last s = none ∧ k.data s = none ∧ k.epoch s = h.epoch s + 1) := by
  obtain ⟨outer,r,_⟩ := accepted pass
  obtain ⟨_,_,ctx,_,setup,_⟩ := RecChange.contexts (RecChange.accepted outer).2.1
  obtain ⟨w,p,scanned,d,ok,cover,_,gone,got,inside,_⟩ := delivered ctx r vs
  obtain ⟨_,mid,head⟩ := Unwind.enter ctx scanned
  have wf : NoFuture {} := by intro _ _ _ bad; cases bad
  obtain ⟨_,h,ran,proj,safe⟩ := Owner.sound wf empty_ok
    (Frame.advance_iff.mp (Target.cat setup head))
  rw [mid.env] at ran
  rw [mid.table] at proj
  obtain ⟨v,k,_,good,zero,clean,_,_,same,freed,kept⟩ := Dynamic.cleared ok safe proj
  obtain ⟨data,epoch⟩ := kept p (Dynamic.disjoint ok r.2.2.1 got)
  rw [releases ok,d] at clean
  refine ⟨w,p,h,v.state.env,k,ran,?_,gone,got,(same _ r.2.2.1).trans got,data,epoch,?_⟩
  · unfold Owner.run code
    rw [← List.append_assoc,eval_append,ran]
    exact clean
  · intro i hi
    have hit := inside i hi
    have ge := Nat.le_add_right u.layout.base i
    have mem : Member u.layout.base w (u.layout.base+i) := ⟨_,ge,hit⟩
    obtain ⟨q,hq,edge⟩ := cover _ mem
    obtain rfl := List.mem_singleton.mp hq
    have live := (ok.core.owns.cover _).mpr ⟨_,hit⟩
    rw [← proj] at live
    have no := good.dense _ ge
    rw [zero,Nat.add_zero] at no
    exact ⟨hit,live,edge,Dynamic.blocked ok edge,by simpa [Nat.not_lt_of_ge ge] using no,
      freed _ mem⟩

theorem execution {t : Tag} {v : Aggregate.Value} {ks : List Key} {xs ys : List Instr}
    (pass : compile host hs u = some plan) (vs : List Nat)
    (path : Loop.Route u.after xs (.ret t v)) (use : Run (hs.get t).body ys ks) :
    ∃ tail names, Resume.source tail = xs ∧
      Unwind.Complete host (instantiate u plan vs) (hs.get t) v names
        ((u.outer.root.ops ++ code u.layout vs) ++ tail) ys ks := by
  obtain ⟨check,_,exit,head⟩ := checked pass vs
  exact RecChange.execution_from (accepted pass).1 check exit head path use

end SHITalgebra.L1.RecGrow
