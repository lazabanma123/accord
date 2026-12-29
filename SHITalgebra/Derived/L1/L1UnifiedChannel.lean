import SHITalgebra.Derived.L1.L1Resume
import SHITalgebra.Core.E.ChannelCleanup

/-! 在现有 L1 资源表中开启单槽通道。父任务保留分配器，任务组只消费
    已交出的载荷。用假想清理计算一次出口，执行时只输出实际同步轨迹。 -/
namespace SHITalgebra.L1.UnifiedChannel
open Owner
open E.Dep E.Dep.Flow
open Renew (Cmd)
open Channel
open Unwind (Context cursor)
open ChannelScope (Running)

structure Spec where
  queue : Name
  route : ForkTree.Task.Route
  destinations : List Name

structure Site where
  spec : Spec
  actions : List Channel.Action

def Spec.names (p : Spec) := Channel.delegated p.route ++ p.destinations
def Spec.domain (p : Spec) := p.queue :: p.names

-- 载荷不通过共享引用交接。未移交的活名字不能被声明成接收临时量。
def transfers : ForkTree.Task.Route → Bool
  | .leaf => true
  | .fork _ k l r => k.shared.isEmpty && transfers l && transfers r

def allowed (st : Creation.State) (owned : Name → Bool) (p : Spec) : Bool :=
  let sent := Channel.delegated p.route
  (st.env p.queue).isNone && transfers p.route && p.domain.all owned &&
    sent.all (fun x => (st.env x).isSome) &&
    p.destinations.all (fun x => (st.env x).isNone || sent.contains x) &&
    st.history.links.all (fun edge => p.domain.all fun x => st.env x != some edge.2)

-- 仅用来执行通道协议。数据和世代由随后整槽回放的实际入口堆提供。
def witness (st : Creation.State) : Heap where
  data s := if st.table.live s then some 0 else none

def prepare (st : Creation.State) (owned : Name → Bool) (p : Spec) :
    Option (Running p.queue × Creation.State) := do
  guard (allowed st owned p)
  let a ← ChannelScope.launch {env := st.env, heap := witness st} p.route
  let (env,table) ← evalWith Table.step st.env st.table (cleanup st.env p.domain)
  return (a,⟨env,table,st.history.retain table⟩)

def choose (p : Spec) (a : Running p.queue) (trace : List Channel.Action) : Option (List Instr) := do
  let (b,ops,_) ← Channel.Schedule.instantiate p.names a trace
  return (Channel.Schedule.actual b ops).map Cmd.instr

variable {st out : Creation.State} {ns : List Name} {f : E.State} {owned : Name → Bool}
  {p : Spec} {a : Running p.queue} {trace : List Channel.Action} {xs : List Instr}

theorem projection (ctx : Context st ns f) : project (witness st) = st.table := by
  suffices (project (witness st)).live = st.table.live ∧
      (project (witness st)).refs = st.table.refs by
    exact (Table.mk.injEq ..).mpr this
  constructor
  · funext s
    cases h : st.table.live s <;> simp [project,witness,h]
  · funext x
    rw [← ctx.table]
    exact (f.covers x (by simp)).symm

theorem prepared (ctx : Context st ns f) (pass : prepare st owned p = some (a,out)) :
    Schedule.Inv a (cursor st f) p.domain ∧
    evalWith Table.step st.env st.table (cleanup st.env p.domain) = some (out.env,out.table) ∧
    out.history = st.history.retain out.table := by
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,go,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_,_⟩,dry,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨?_,dry,rfl⟩
  have grant : allowed st owned p = true := by simpa [guard] using gate
  have apart : Schedule.apart (cursor st f) p.domain = true := by
    unfold Schedule.apart
    simp only [cursor]
    rw [ctx.env]
    exact (Bool.and_eq_true_iff.mp grant).2
  obtain ⟨names,heap⟩ := Channel.launched go
  refine ⟨⟨(ChannelScope.launched go).1,?_,?_⟩,ctx.cursor_ok,ctx.env.trans names.symm,
    ?_,(Schedule.apart_iff ctx.cursor_ok).mp apart,List.mem_cons_self,?_⟩
  · rw [names,heap,projection ctx]
    exact ctx.good.owns
  · rw [heap]
    intro x s g h
    cases h
  · rw [heap,projection ctx]
    exact ctx.table
  · unfold ChannelScope.launch at go
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp go
    dsimp only at last
    split at last
    · cases last; simp
    · contradiction

-- 先得到与调度无关的出口。保留任务组以外的名字和活槽间的依赖。
theorem summary (ctx : Context st ns f) (pass : prepare st owned p = some (a,out)) :
    ∃ g, Context out ns g ∧
      Renew.run (cursor st f) (Schedule.dry (cursor st f) p.domain) = some (cursor out g) ∧
      (∀ x ∈ p.domain, out.env x = none) ∧
      ∀ x ∉ p.domain, out.env x = st.env x := by
  obtain ⟨inv,typed,book⟩ := prepared ctx pass
  obtain ⟨m,dry,empty⟩ := Schedule.dry_exit inv
  obtain ⟨step,good⟩ := Renew.advanced inv.ok dry
  have agree := Frame.advance_iff.mp step
  unfold Schedule.dry at agree
  rw [Channel.emitted] at agree
  change evalWith Table.step f.env f.table (cleanup f.env p.domain) = some (m.frame.env,m.frame.table) at agree
  rw [ctx.env,ctx.table,typed] at agree
  obtain ⟨env,table⟩ := Prod.mk.inj (Option.some.inj agree)
  obtain ⟨kept,subset,links,providers⟩ := Schedule.residual inv.ok
    (Schedule.releases (xs := p.domain) (ns := p.domain) (fun _ h => h) _) dry
  have ok : Creation.OK out := by
    constructor
    · rw [env,table]; exact m.frame.owns
    · rw [book,table]
      apply ctx.good.recorded.retain
      · intro r live
        rw [← ctx.table]
        exact subset r live
      · intro c parent edge live
        apply good.valid _ live
        rw [links]
        exact List.mem_filter.mpr ⟨edge,live⟩
  have outside (x : Name) (h : x ∉ p.domain) : out.env x = st.env x := by
    rw [env,kept x h]
    exact congrFun ctx.env x
  obtain ⟨g,after,_⟩ := Unwind.advance (more := ns) ctx ok typed (by
    intro x s hit
    by_cases mem : x ∈ p.domain
    · rw [env,empty x mem] at hit
      contradiction
    · rw [outside x mem] at hit
      exact ctx.live x s hit)
  have frame : m.frame = g :=
    Frame.same_frame (env.symm.trans after.env.symm) (by simp)
  have same : m = cursor out g := by
    rw [← table] at links providers
    cases m
    exact (Renew.Cursor.mk.injEq ..).mpr ⟨frame,by rw [book]; exact links,by rw [book]; exact providers⟩
  exact ⟨g,after,by rw [dry,same],fun x h => by rw [env,empty x h],outside⟩

-- 源路径只保留两次可能的所有权交接。拒发不产生 move，释放由协议补齐。
def source (q : Name) : List Channel.Action → List Instr
  | [] => []
  | .send _ x :: tail => .move x q :: source q tail
  | .receive x :: tail => .move q x :: source q tail
  | _ :: tail => source q tail

private theorem hidden (env : Env) (names : List Name) :
    Resume.source ((Channel.release env names).map Cmd.instr) = [] := by
  rw [Channel.emitted]
  induction names generalizing env with
  | nil => rfl
  | cons x rest ih =>
    cases hit : env x <;> simp [cleanup,hit,Resume.source] at ih ⊢ <;> apply ih

private theorem moves {q : Name} {start last : Running q} {ops : List Cmd}
    (ran : Channel.run start trace = some (last,ops)) :
    Resume.source (ops.map Cmd.instr) = source q trace := by
  induction trace generalizing start ops with
  | nil => cases ran; rfl
  | cons op tail ih =>
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,next,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [List.map_append,Resume.source_append,ih next]
    cases op <;> simp only [Channel.emit,source,hidden,List.nil_append] <;> rfl

theorem chosen (ctx : Context st ns f) (pass : prepare st owned p = some (a,out))
    (selected : choose p a trace = some xs) :
    Resume.source xs = source p.queue trace ∧
    ∃ cmds, xs = cmds.map Cmd.instr ∧
      Renew.run (cursor st f) cmds = Renew.run (cursor st f) (Schedule.dry (cursor st f) p.domain) := by
  obtain ⟨⟨b,ops,v⟩,picked,eq⟩ := Option.bind_eq_some_iff.mp selected
  cases eq
  obtain ⟨_,scope,next⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨⟨_,_⟩,ran,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,join,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  have inv := (prepared ctx pass).1
  have covered : ∀ op ∈ trace, Schedule.Covered p.domain op :=
    fun op mem => Schedule.covers_iff.mp (List.all_eq_true.mp (by simpa [guard,Spec.domain] using scope :
      trace.all (Schedule.covers p.domain) = true) op mem)
  have settled : ∀ x ∈ p.names, v.env x = none := by
    have holds : (p.names.all fun x => (v.env x).isNone) = true := by simpa [guard] using gate
    simpa [List.all_eq_true] using holds
  have vacant := (Channel.joined (Channel.replay inv.good ran).1 join).2.2.2.1
  have result := Schedule.returned inv covered ran join (List.forall_mem_cons.mpr ⟨vacant,settled⟩)
  exact ⟨by simp only [Schedule.actual,List.map_append,Resume.source_append,moves ran,hidden,List.append_nil],
    _,rfl,result.2⟩

-- 先固定上下文，再量化轨迹。所有结清的调度共用同一出口和外层清理。
theorem common (ctx : Context st ns f) (pass : prepare st owned p = some (a,out)) :
    ∃ g, Context out ns g ∧ ∀ t code, choose p a t = some code →
      f.advance code = some g ∧ Resume.source code = source p.queue t ∧
      ∀ h, NoFuture h → project h = st.table →
        ∃ k, Flow.Result (cursor st f) (cursor out g) h k code := by
  obtain ⟨g,after,dry,_⟩ := summary ctx pass
  refine ⟨g,after,?_⟩
  intro t code selected
  obtain ⟨visible,cmds,rfl,eq⟩ := chosen ctx pass selected
  have ran := eq.trans dry
  exact ⟨(Renew.advanced ctx.cursor_ok ran).1,visible,fun _ wf entry =>
    Flow.linear ctx.cursor_ok ran wf (entry.trans ctx.table.symm)⟩

-- 尚未汇合也可检查当前同步前缀。只对已发生的动作要求协议成立。
theorem safe_prefix (ctx : Context st ns f) (pass : prepare st owned p = some (a,out))
    {b : Running p.queue} {ops : List Cmd}
    (scope : ∀ op ∈ trace, Schedule.Covered p.domain op)
    (ran : Channel.run a trace = some (b,ops))
    {h : Heap} (wf : NoFuture h) (entry : project h = st.table) :
    ∃ m k, Flow.Result (cursor st f) m h k (ops.map Cmd.instr) ∧ Schedule.Inv b m p.domain := by
  obtain ⟨m,run,inv⟩ := Schedule.any_schedule (prepared ctx pass).1 scope ran
  obtain ⟨k,result⟩ := Flow.linear ctx.cursor_ok run wf (entry.trans ctx.table.symm)
  exact ⟨m,k,result,inv⟩

end SHITalgebra.L1.UnifiedChannel
