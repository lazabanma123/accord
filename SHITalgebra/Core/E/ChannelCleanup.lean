import SHITalgebra.Core.E.ChannelSchedule

/-! 用入口的假想局部清理计算一次父作用域清理名单。
证明实际轨迹在结清局部名后交回同一资源表。假想清理不进入执行计划。 -/
namespace SHITalgebra.E.Dep.Flow.Channel.Schedule
open Owner
open Renew (Cursor Cmd)
open ChannelScope (Running)

variable {q : Name} {a b : Running q} {s u : Cursor} {ns : List Name}
  {ops : List Cmd} {trace : List Channel.Action}

-- 在没有创建操作的区间，依赖表仅随子槽的释放而缩短。
theorem residual (ok : Renew.OK s) (small : ∀ i ∈ ops, Local ns i)
    (pass : Renew.run s ops = some u) :
    (∀ x ∉ ns, u.frame.env x = s.frame.env x) ∧
    (∀ r, u.frame.table.live r = true → s.frame.table.live r = true) ∧
    u.links = Join.retain s.links u.frame.table ∧
    u.allocators = s.allocators.filter u.frame.table.live := by
  induction ops generalizing s with
  | nil =>
    cases pass
    exact ⟨fun _ _ => rfl,fun _ => id,
      (List.filter_eq_self.mpr (fun ⟨_,_⟩ h => ok.current h)).symm,
      (List.filter_eq_self.mpr ok.providers).symm⟩
  | cons i ops ih =>
    obtain ⟨m,first,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨advance,good,book,recStep,links,alloc⟩ := Renew.stepped first
    have head := small i List.mem_cons_self
    have info : book = s.book ∧ Join.existing i.instr = true := by
      cases i with
      | free => exact ⟨(Option.some.inj recStep).symm,rfl⟩
      | event ev =>
        cases ev <;> try contradiction
        exact ⟨(Option.some.inj recStep).symm,rfl⟩
    obtain ⟨rfl,old⟩ := info
    obtain ⟨same,below,rest,providers⟩ := ih good (fun j mem => small j (List.mem_cons_of_mem _ mem)) more
    have both (r : Slot) : (u.frame.table.live r && m.frame.table.live r) = u.frame.table.live r := by
      cases hit : u.frame.table.live r
      · simp
      · simp [below r hit]
    refine ⟨fun x out => (same x out).trans (outside head advance out),
      fun r live => Join.subset old advance r (below r live),?_,?_⟩
    · rw [rest,links]
      simp [Join.retain,List.filter_filter,both,Renew.Cursor.book]
    · rw [providers,alloc]
      simp [List.filter_filter,both,Renew.Cursor.book]

theorem same_exit {v : Cursor} {other : List Cmd} (ok : Renew.OK s)
    (small : ∀ i ∈ ops, Local ns i) (pass : Renew.run s ops = some u)
    (kept : ∀ i ∈ other, Local ns i) (second : Renew.run s other = some v)
    (out : ∀ x ∈ ns, u.frame.env x = none) (gone : ∀ x ∈ ns, v.frame.env x = none) :
    u = v := by
  obtain ⟨left,_,edges,providers⟩ := residual ok small pass
  obtain ⟨right,_,more,otherProviders⟩ := residual ok kept second
  have same : u.frame = v.frame := by
    apply Frame.same_frame _ (by simp)
    funext x
    by_cases h : x ∈ ns
    · exact (out x h).trans (gone x h).symm
    · exact (left x h).trans (right x h).symm
  rw [same] at edges providers
  cases u; cases v
  exact Renew.Cursor.mk.injEq .. |>.mpr ⟨same,edges.trans more.symm,providers.trans otherProviders.symm⟩

private theorem local_trace (inv : Inv a s ns) (scope : ∀ op ∈ trace, Covered ns op)
    (ran : run a trace = some (b,ops)) : ∀ i ∈ ops, Local ns i := by
  induction trace generalizing s a ops with
  | nil => cases ran; simp
  | cons op tail ih =>
    obtain ⟨next,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,body⟩,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have head := scope op List.mem_cons_self
    obtain ⟨m,_,mid⟩ := preserve inv head one
    intro i mem
    rcases List.mem_append.mp mem with l | r
    · exact local_ops inv head i l
    · exact ih mid (fun j h => scope j (List.mem_cons_of_mem _ h)) more i r

def dry (s : Cursor) (ns : List Name) := release s.frame.env ns

theorem dry_exit (inv : Inv a s ns) :
    ∃ m, Renew.run s (dry s ns) = some m ∧ ∀ x ∈ ns, m.frame.env x = none := by
  obtain ⟨e,h,_,exec,exit,_⟩ := cleanup_spec ns inv.good.wf inv.good.owns
  have check := reflect inv.good.wf exec
  rw [← inv.env,← inv.table,← emitted] at check
  obtain ⟨m,ran,_,env,_⟩ := batch (releases (ns := ns) (xs := ns) (fun _ h => h) _) inv.pins check
  exact ⟨m,ran,fun x mem => by rw [env,exit.names x,ite_eq_left mem]⟩

variable {v : Mailbox.State q}

def actual (b : Running q) (ops : List Cmd) := ops ++ release (box b).env [q]

theorem returned (inv : Inv a s ns) (scope : ∀ op ∈ trace, Covered ns op)
    (ran : run a trace = some (b,ops)) (join : ChannelScope.join b 0 {} = some v)
    (settled : ∀ x ∈ ns, v.env x = none) :
    Replay (box a) v (actual b ops) ∧
    Renew.run s (actual b ops) = Renew.run s (dry s ns) := by
  obtain ⟨good,first⟩ := replay inv.good ran
  obtain ⟨_,_,_,_,last,_⟩ := joined good join
  have exec := first.append last
  have small : ∀ i ∈ actual b ops, Local ns i := by
    intro i mem
    rcases List.mem_append.mp mem with l | r
    · exact local_trace inv scope ran i l
    · exact releases (xs := [q]) (by simpa using inv.queue) _ i r
  have check := reflect inv.good.wf exec
  rw [← inv.env,← inv.table] at check
  obtain ⟨m,run,_,env,_⟩ := batch small inv.pins check
  obtain ⟨d,trial,out⟩ := dry_exit inv
  have eq := same_exit inv.ok small run (releases (xs := ns) (fun _ h => h) _) trial
    (fun x mem => by rw [env,settled x mem]) out
  exact ⟨exec,by rw [run,trial,eq]⟩

variable {setup clean : List Cmd} {route : ForkTree.Task.Route}

-- 生成的名单只包括父任务在汇合后仍需清理的资源。
def certify (q : Name) (setup : List Cmd) (route : ForkTree.Task.Route) (ns : List Name) := do
  let (a,s) ← prepare q setup route ns
  let .seq _ (.block clean) ← Partial.finish (.block (setup ++ dry s (q :: ns))) | none
  return (a,s,clean)

theorem certified (pass : certify q setup route ns = some (a,s,clean)) :
    prepare q setup route ns = some (a,s) ∧
    ∃ m, Renew.run s (dry s (q :: ns)) = some m ∧ Renew.run m clean = some emptyState := by
  obtain ⟨⟨_,_⟩,init,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨checked,_,_,_,_,rfl⟩ := Partial.finished done
  cases eq
  obtain ⟨m,first,last⟩ := seq_iff.mp (Partial.empty_exit.mp checked)
  change Renew.run emptyState (setup ++ dry s (q :: ns)) = some m at first
  rw [Renew.run_append,(prepared init).2.1] at first
  exact ⟨init,m,first,last⟩

def program (setup : List Cmd) (b : Running q) (ops clean : List Cmd) :=
  Code.seq (.block (setup ++ actual b ops)) (.block clean)

-- 同一证书、同一清理名单。轨迹、调度结果与汇合堆均在证书之后量化。
theorem common_cleanup (pass : certify q setup route ns = some (a,s,clean))
    (scope : ∀ op ∈ trace, Covered (q :: ns) op) (ran : run a trace = some (b,ops))
    (join : ChannelScope.join b 0 {} = some v) (settled : ∀ x ∈ ns, v.env x = none) :
    Flow.check (program setup b ops clean) = some (program setup b ops clean).plan ∧
    Owner.run ((setup ++ actual b ops).map Cmd.instr) = some (v.env,v.heap) := by
  obtain ⟨init,m,trial,last⟩ := certified pass
  obtain ⟨start,typed,inv⟩ := prepared init
  have emptyQ := (joined (replay inv.good ran).1 join).2.2.2.1
  obtain ⟨exec,eq⟩ := returned inv scope ran join (List.forall_mem_cons.mpr ⟨emptyQ,settled⟩)
  have front : Renew.run emptyState (setup ++ actual b ops) = some m := by
    rw [Renew.run_append,typed]; exact eq.trans trial
  refine ⟨Partial.empty_exit.mpr (seq_iff.mpr ⟨m,front,last⟩),?_⟩
  have entry := (started start).2.2
  unfold Owner.run at *
  rw [List.map_append,eval_append,entry]
  exact exec

theorem closed (pass : certify q setup route ns = some (a,s,clean))
    (scope : ∀ op ∈ trace, Covered (q :: ns) op) (ran : run a trace = some (b,ops))
    (join : ChannelScope.join b 0 {} = some v) (settled : ∀ x ∈ ns, v.env x = none) :
    ∃ h, evalWith Heap.step v.env v.heap (clean.map Cmd.instr) = some (empty,h) ∧
      NoFuture h ∧ (∀ r, h.data r = none) ∧
      ∀ r gen, ReturnBalance.created {} h r gen = ReturnBalance.freed {} h r gen := by
  obtain ⟨good,entry⟩ := common_cleanup pass scope ran join settled
  obtain ⟨h,exec,result⟩ := Flow.closed good
    (show Observe _ ((setup ++ actual b ops).map Cmd.instr ++ clean.map Cmd.instr) true
      from .next .done .done)
  unfold Owner.run at entry exec
  rw [eval_append,entry] at exec
  exact ⟨h,exec,result⟩

-- 实例化一条给定轨迹。这里只检查名字范围、协议步骤与汇合，不重跑偏序排序。
def covers (ns : List Name) : Channel.Action → Bool
  | .send _ x | .refused _ x | .receive x | .finish _ x => ns.contains x
  | .leave _ | .cancel | .drain => true

theorem covers_iff {op : Channel.Action} : covers ns op = true ↔ Covered ns op := by
  cases op <;> simp [covers,Covered]

def instantiate (ns : List Name) (a : Running q) (trace : List Channel.Action) := do
  guard (trace.all (covers (q :: ns)))
  let (b,ops) ← run a trace
  let v ← ChannelScope.join b 0 {}
  guard (ns.all fun x => (v.env x).isNone)
  return (b,ops,v)

theorem instantiated (pass : certify q setup route ns = some (a,s,clean))
    (chosen : instantiate ns a trace = some (b,ops,v)) :
    E.Program.check (program setup b ops clean).program = some (program setup b ops clean).plan ∧
    ∃ h, evalWith Heap.step v.env v.heap (clean.map Cmd.instr) = some (empty,h) ∧
      NoFuture h ∧ (∀ r, h.data r = none) ∧
      ∀ r gen, ReturnBalance.created {} h r gen = ReturnBalance.freed {} h r gen := by
  obtain ⟨_,scope,next⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨⟨_,_⟩,ran,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,join,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  have names : ∀ op ∈ trace, Covered (q :: ns) op :=
    fun op mem => covers_iff.mp (List.all_eq_true.mp (by simpa [guard] using scope :
      trace.all (covers (q :: ns)) = true) op mem)
  have settled : ∀ x ∈ ns, v.env x = none := by
    have holds : (ns.all fun x => (v.env x).isNone) = true := by simpa [guard] using gate
    simpa [List.all_eq_true] using holds
  exact ⟨(Flow.checked (common_cleanup pass names ran join settled).1).1,
    closed pass names ran join settled⟩

end SHITalgebra.E.Dep.Flow.Channel.Schedule
