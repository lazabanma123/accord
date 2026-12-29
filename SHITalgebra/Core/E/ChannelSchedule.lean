import SHITalgebra.Core.E.DepChannel

/-! 以可接触的名字集合为边界，一次检查所有分配依赖的父槽。
任意有限同步轨迹只要求各步能在 ChannelScope 执行，不预设 E 对整条轨迹检查成功。 -/
namespace SHITalgebra.E.Dep.Flow.Channel.Schedule
open Owner
open Renew (Cursor Cmd)
open ChannelScope (Running)

variable {q : Name} {a b : Running q} {s u : Cursor} {ns : List Name}
  {p : Input q} {op : Channel.Action} {ops : List Cmd} {trace : List Channel.Action}

-- ns 包含通道私有名、可能的载荷名与接收名。没有活动子槽的分配器也可作为载荷。
def apart (s : Cursor) (ns : List Name) : Bool :=
  s.links.all fun edge => ns.all fun x => s.frame.env x != some edge.2

def Covered (ns : List Name) : Channel.Action → Prop
  | .send _ x | .refused _ x | .receive x | .finish _ x => x ∈ ns
  | .leave _ | .cancel | .drain => True

def Protected (s : Cursor) (ns : List Name) : Prop :=
  ∀ ⦃c r⦄, (c,r) ∈ s.links → ∃ x, x ∉ ns ∧ s.frame.env x = some r

theorem apart_iff (good : Renew.OK s) : apart s ns = true ↔ Protected s ns := by
  simp only [apart,List.all_eq_true,bne_iff_ne]
  constructor
  · intro ok c r edge
    obtain ⟨x,bind⟩ := (s.frame.owns.cover r).mp (good.valid edge (good.current edge))
    exact ⟨x,fun mem => ok _ edge x mem bind,bind⟩
  · rintro pins ⟨c,r⟩ edge y mem eq
    obtain ⟨x,out,bind⟩ := pins edge
    exact out ((s.frame.owns.unique eq bind) ▸ mem)

structure Inv (a : Running q) (s : Cursor) (ns : List Name) : Prop where
  good : Good a
  ok : Renew.OK s
  env : s.frame.env = (box a).env
  table : s.frame.table = project (box a).heap
  pins : Protected s ns
  queue : q ∈ ns
  received : ∀ x ∈ a.received, x ∈ ns

def Local (ns : List Name) : Cmd → Prop
  | .event (.move x y) => x ∈ ns ∧ y ∈ ns
  | .free x => x ∈ ns
  | _ => False

theorem outside {i : Cmd} {f g : E.State} (small : Local ns i)
    (pass : f.advance [i.instr] = some g) {z : Name} (out : z ∉ ns) :
    g.env z = f.env z := by
  have ran := Frame.advance_iff.mp pass
  obtain ⟨⟨e,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨⟨env,us⟩,res,rest⟩ := Option.bind_eq_some_iff.mp lo
  simp [lower] at rest
  obtain ⟨rfl,rfl⟩ := rest
  generalize eqEnv : g.env = env' at res ⊢
  cases i with
  | free x =>
    have ne : z ≠ x := fun h => out (h.symm ▸ (show x ∈ ns from small))
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp res
    cases eq
    simp [put,ne]
  | event i =>
    cases i <;> try contradiction
    rename_i x y
    have left : z ≠ x := fun h => out (h.symm ▸ small.1)
    have right : z ≠ y := fun h => out (h.symm ▸ small.2)
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp res
    split at eq
    · cases eq; simp [transfer,swap,left,right]
    · contradiction

private theorem single {i : Cmd} (small : Local ns i) (pins : Protected s ns)
    {e : Env} {t : Table}
    (ran : evalWith Table.step s.frame.env s.frame.table [i.instr] = some (e,t)) :
    ∃ m, Renew.step s i = some m ∧ Protected m ns ∧ m.frame.env = e ∧ m.frame.table = t := by
  obtain ⟨f,pass⟩ : ∃ f, s.frame.advance [i.instr] = some f := by
    unfold Frame.advance
    split
    · rename_i h; rw [ran] at h; contradiction
    · exact ⟨_,rfl⟩
  obtain ⟨env,table⟩ := Prod.mk.inj (Option.some.inj ((Frame.advance_iff.mp pass).symm.trans ran))
  have kept : ∀ ⦃c r⦄, (c,r) ∈ s.links → ∃ x, x ∉ ns ∧ f.env x = some r := by
    intro c r edge
    obtain ⟨x,out,bind⟩ := pins edge
    exact ⟨x,out,(outside small pass out).trans bind⟩
  have valid : Bundle.Valid s.links f.table := by
    intro c r edge _
    obtain ⟨x,_,bind⟩ := kept edge
    exact (f.owns.cover r).mpr ⟨x,bind⟩
  have recOk : Renew.record s i = some s.book := by
    cases i with
    | free => rfl
    | event ev => cases ev <;> try contradiction
                  rfl
  let book := s.book.retain f.table
  refine ⟨⟨f,book.links,book.allocators⟩,?_,?_,env,table⟩
  · simp [Renew.step,pass,recOk,Renew.Cursor.book,(Bundle.valid_iff _ _).mpr valid,guard,book]
  · exact fun _ _ hit => kept (List.mem_filter.mp hit).1

theorem batch (small : ∀ i ∈ ops, Local ns i) (pins : Protected s ns)
    {e : Env} {t : Table}
    (ran : evalWith Table.step s.frame.env s.frame.table (ops.map Cmd.instr) = some (e,t)) :
    ∃ m, Renew.run s ops = some m ∧ Protected m ns ∧ m.frame.env = e ∧ m.frame.table = t := by
  induction ops generalizing s with
  | nil =>
    simp [evalWith,lower,execute] at ran
    exact ⟨s,rfl,pins,ran⟩
  | cons i ops ih =>
    change evalWith Table.step _ _ ([i.instr] ++ ops.map Cmd.instr) = _ at ran
    rw [eval_append] at ran
    obtain ⟨⟨_,_⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨m,pass,safe,rfl,rfl⟩ := single (small i List.mem_cons_self) pins first
    obtain ⟨u,next,ok⟩ := ih (fun j mem => small j (List.mem_cons_of_mem _ mem)) safe rest
    exact ⟨u,by rw [Renew.run,pass]; exact next,ok⟩

theorem reflect {h k : Heap} {e f : Env} {xs : List Instr} (wf : NoFuture h)
    (pass : evalWith Heap.step e h xs = some (f,k)) :
    evalWith Table.step e (project h) xs = some (f,project k) :=
  Owner.eval_project wf pass

theorem releases {xs : List Name} (localNames : ∀ x ∈ xs, x ∈ ns) (e : Env) :
    ∀ i ∈ release e xs, Local ns i := by
  induction xs generalizing e with
  | nil => simp [release]
  | cons x xs ih =>
    have tail := ih (fun y hit => localNames y (List.mem_cons_of_mem _ hit))
    cases h : e x with
    | none => rw [release,h]; exact tail e
    | some z =>
      rw [release,h]
      exact List.forall_mem_cons.mpr ⟨localNames x List.mem_cons_self,tail _⟩

theorem local_ops (inv : Inv a s ns) (covered : Covered ns op) :
    ∀ i ∈ emit a op, Local ns i := by
  cases op with
  | cancel | drain => exact releases inv.received _
  | finish i x => exact releases (xs := [x]) (by simpa using (show x ∈ ns from covered)) _
  | send _ x => simp [emit,Local,inv.queue,show x ∈ ns from covered]
  | receive x => simp [emit,Local,inv.queue,show x ∈ ns from covered]
  | leave | refused => simp [emit]

private theorem names (inv : Inv a s ns) (covered : Covered ns op)
    (pass : step a op = some b) : ∀ x ∈ b.received, x ∈ ns := by
  cases op with
  | send i x =>
    rw [step,ChannelScope.post] at pass
    split at pass
    · dsimp only at pass
      split at pass
      · cases pass; exact inv.received
      · contradiction
    · contradiction
  | refused i x =>
    cases (retained (i := i) (x := x) pass).1
    exact inv.received
  | receive x =>
    rw [step,ChannelScope.take] at pass
    split at pass
    · obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp pass
      cases eq
      exact List.forall_mem_cons.mpr ⟨covered,inv.received⟩
    · contradiction
  | cancel =>
    have gone := (ChannelScope.cancelled inv.good.valid inv.good.wf inv.good.owns pass).2.2.2.1
    simp [gone]
  | drain =>
    have gone := (ChannelScope.reader_left inv.good.valid inv.good.wf inv.good.owns pass).2.2.2.2.1
    simp [gone]
  | leave =>
    rw [step,ChannelScope.exitWorker] at pass
    split at pass
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp pass
      cases eq; exact inv.received
    · contradiction
  | finish =>
    rw [step,ChannelScope.finishWorker] at pass
    dsimp only at pass
    split at pass
    · obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp pass
      dsimp only at next
      rw [ChannelScope.exitWorker] at next
      split at next
      · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
        cases eq; exact inv.received
      · contradiction
    · contradiction

theorem preserve (inv : Inv a s ns) (covered : Covered ns op)
    (pass : step a op = some b) :
    ∃ m, Renew.run s (emit a op) = some m ∧ Inv b m ns := by
  obtain ⟨good,exec⟩ := stepped inv.good pass
  have table := reflect inv.good.wf exec
  rw [← inv.env,← inv.table] at table
  obtain ⟨m,ran,pins,env,proj⟩ := batch (local_ops inv covered) inv.pins table
  exact ⟨m,ran,good,(Renew.advanced inv.ok ran).2,env,proj,pins,inv.queue,names inv covered pass⟩

-- 不要求调度已经完成或未来能到达 join。
theorem any_schedule (inv : Inv a s ns) (scope : ∀ op ∈ trace, Covered ns op)
    (ran : run a trace = some (b,ops)) :
    ∃ m, Renew.run s ops = some m ∧ Inv b m ns := by
  induction trace generalizing s a ops with
  | nil => cases ran; exact ⟨_,rfl,inv⟩
  | cons op tail ih =>
    obtain ⟨next,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,body⟩,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨m,first,mid⟩ := preserve inv (scope op List.mem_cons_self) one
    obtain ⟨last,done,safe⟩ := ih mid (fun i mem => scope i (List.mem_cons_of_mem _ mem)) more
    exact ⟨_,by rw [Renew.run_append,first]; exact done,safe⟩

-- 入口不含轨迹。ns 是整个任务组的名字上界，q 自动加入。
def prepare (q : Name) (setup : List Cmd) (route : ForkTree.Task.Route) (ns : List Name) := do
  let a ← start (q := q) ⟨setup,route,[]⟩
  let s ← Renew.run emptyState setup
  guard (apart s (q :: ns))
  return (a,s)

variable {setup : List Cmd} {route : ForkTree.Task.Route}

theorem prepared (pass : prepare q setup route ns = some (a,s)) :
    start (q := q) ⟨setup,route,[]⟩ = some a ∧ Renew.run emptyState setup = some s ∧
    Inv a s (q :: ns) := by
  obtain ⟨_,init,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,typed,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have ok := (Renew.advanced empty_ok typed).2
  obtain ⟨good,_,ran⟩ := started init
  have wf : NoFuture {} := by intro r z g h; cases h
  obtain ⟨k,exec,proj,_⟩ := Renew.sound empty_ok typed wf rfl
  have same : (s.frame.env,k) = ((box a).env,(box a).heap) := Option.some.inj (exec.symm.trans ran)
  obtain ⟨env,rfl⟩ := Prod.mk.inj same
  refine ⟨init,typed,good,ok,env,proj.symm,(apart_iff ok).mp (by simpa [guard] using gate),
    List.mem_cons_self,?_⟩
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp init
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,launch⟩ := Option.bind_eq_some_iff.mp more
  unfold ChannelScope.launch at launch
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp launch
  dsimp only at last
  split at last
  · cases last; simp
  · contradiction

-- 每个同步前缀独立成立。这里不要求最后一次操作能成功退出通道。
theorem prefix_safe (pass : prepare q setup route ns = some (a,s))
    (scope : ∀ op ∈ trace, Covered (q :: ns) op) (ran : run a trace = some (b,ops)) :
    ∃ m, Renew.run emptyState (setup ++ ops) = some m ∧ Inv b m (q :: ns) ∧
      Owner.run ((setup ++ ops).map Cmd.instr) = some ((box b).env,(box b).heap) ∧
      Bundle.Valid m.links (project (box b).heap) := by
  obtain ⟨init,first,inv⟩ := prepared pass
  obtain ⟨m,last,post⟩ := any_schedule inv scope ran
  have entry := (started init).2.2
  have replayed := (replay inv.good ran).2
  refine ⟨m,by rw [Renew.run_append,first]; exact last,post,?_,post.table ▸ post.ok.valid⟩
  unfold Owner.run at *
  rw [List.map_append,eval_append,entry]
  exact replayed

-- 发起者须同时持有 Sender 和载荷。失败原因由当前状态判定。
inductive Outcome where
  | sent | full | disconnected
  deriving Repr, DecidableEq

def attempt (a : Running q) (i x : Nat) : Option (Outcome × Running q) :=
  match step a (.send i x) with
  | some b => some (.sent,b)
  | none => (step a (.refused i x)).map fun b =>
      (if a.receiver.isNone then .disconnected else .full,b)

variable {i x : Nat}

theorem refusal (valid : a.Valid) (pass : step a (.refused i x) = some b) :
    a.receiver = none ∨ (a.receiver = some 1 ∧ (box a).env q ≠ none) := by
  obtain ⟨same,fail,_,slot,src⟩ := retained pass
  subst b
  rcases valid.reader with active | gone
  · refine .inr ⟨active,?_⟩
    intro vacant
    rw [step] at pass
    split at pass
    · rename_i gate
      obtain ⟨mem,sender,owner,_⟩ := gate
      obtain ⟨r,bound⟩ := (valid.grants i).mp mem
      have off : (box a).sendClosed = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [(ChannelScope.last_sender valid).mp h] at mem
        contradiction
      have send : TransferExit.send {} (box a).env x q = some (transfer (box a).env x q) :=
        TransferExit.send_iff.mpr ⟨rfl,rfl,⟨slot,src⟩,vacant,rfl⟩
      unfold box at *
      have offered : (Mailbox.offer {} a.session.state.box x).isSome = true := by
        unfold Mailbox.offer
        rw [ite_eq_right (by simp [off])]
        exact Option.isSome_iff_exists.mpr ⟨{a.session.state.box with env := transfer a.session.state.box.env x q},
          by change (do guard (!a.session.state.box.destroyed)
                        let e ← TransferExit.send {} a.session.state.box.env x q
                        pure {a.session.state.box with env := e}) = _
             simp [valid.live,guard,send]⟩
      obtain ⟨m,ok⟩ := Option.isSome_iff_exists.mp offered
      simp [ChannelScope.tryPost,ChannelScope.post,mem,active,ForkTree.Task.Session.send,
        ForkTree.Task.trySend,sender,owner,Senders.trySend,bound,Mailbox.tryOffer,ok] at fail
    · contradiction
  · exact .inl gone

theorem attempted {result : Outcome} (inv : Inv a s ns) (mem : x ∈ ns)
    (pass : attempt a i x = some (result,b)) :
    ∃ m, Inv b m ns ∧
      match result with
      | .sent => Renew.run s [.event (.move x q)] = some m ∧
          ∃ r, (box a).env x = some r ∧ (box b).env q = some r ∧ (box b).env x = none
      | .full => b = a ∧ m = s ∧ a.receiver = some 1 ∧ (box a).env q ≠ none
      | .disconnected => b = a ∧ m = s ∧ a.receiver = none := by
  unfold attempt at pass
  cases send : step a (.send i x) with
  | some next =>
    rw [send] at pass
    cases pass
    obtain ⟨m,run,ok⟩ := preserve (op := .send i x) inv mem send
    have post := (ChannelScope.post_spec inv.good.valid (i := i) (x := x) (l := {}) send).2
    obtain ⟨_,_,_,give,_⟩ := Mailbox.offered post
    obtain ⟨_,_,⟨r,src⟩,_⟩ := TransferExit.send_iff.mp give
    obtain ⟨_,_,_,gone,here,_⟩ := Mailbox.queued inv.good.owns src post
    exact ⟨m,ok,run,r,src,here,gone⟩
  | none =>
    rw [send] at pass
    cases failed : step a (.refused i x) with
    | none => simp [failed] at pass
    | some next =>
      have eq := (retained failed).1
      subst next
      rcases refusal inv.good.valid failed with gone | ⟨active,full⟩
      · simp [failed,gone] at pass
        obtain ⟨rfl,rfl⟩ := pass
        exact ⟨_,inv,rfl,rfl,gone⟩
      · simp [failed,active] at pass
        obtain ⟨rfl,rfl⟩ := pass
        exact ⟨_,inv,rfl,rfl,active,full⟩

end SHITalgebra.E.Dep.Flow.Channel.Schedule
