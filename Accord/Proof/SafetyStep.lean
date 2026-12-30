import Accord.Proof.SafetyPacking
import Accord.Proof.StorageSafety

/-! 实际到达的指令。整槽操作不再要求外部提供活跃性、栈顶形状、
    空闲性或固定槽可用的假设。分配与子对象清理仍受执行额度约束。 -/
namespace Accord.Run.Safety
open Acceptance Entry

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op}

/-- 当前指令已经扣过步数。这里仅统计分配和递归清理所需的额度。 -/
def Budget (f : Frame) : Op → Prop
  | .mem (.create x ..) _ | .fresh x .. | .acquire x .. => Memory.Room f x
  | .mem (.free x) _ => Memory.CleanupFits f x
  | .duplicate x y .. => x ∉ f.vacant → Memory.Room f y
  | _ => True

private theorem blocked {t : TaskSafety.Table}
    (whole : Memory.Whole op) (inputs : Operand.Inputs f op) (tasks : TaskSafety.Allowed t f op) :
    Memory.Blocked [] f op ↔ ¬Budget f op := by
  cases op <;> try contradiction
  case' mem i _ => cases i
  all_goals
    simp only [Memory.Blocked,Budget,Operand.Inputs,TaskSafety.Allowed,List.not_mem_nil] at *
    grind

structure Preconditions (ps : Array Procedure) (f : Frame) (op : Op) : Prop where
  active : Active.Listed [] f op
  inputs : Operand.Inputs f op
  tasks : TaskSafety.Allowed (TaskSafety.infer ps) f op

theorem Entered.preconditions (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) :
    Preconditions program.code.items f op := by
  have h := entered.checked
  have pass := program.safety
  obtain ⟨_,next,walk,_⟩ := Before.verified_site h.verified here
  have ready := (Active.before (Active.from_check pass.active) h.depth h.verified h.inputs here).2
  rw [pass.clear p h.verified.member] at ready
  exact ⟨ready,Operand.inputs pass.operands h.depth h.verified h.start h.params next walk here,
    TaskSafety.before pass.tasks h.depth h.verified h.pending here⟩

theorem Entered.whole_failure (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) (whole : Memory.Whole op) :
    (∃ err, step program.code.items d f op = .error err) ↔ ¬Budget f op := by
  have h := entered.checked
  have ready := entered.preconditions here
  obtain ⟨_,next,walk,_⟩ := Before.verified_site h.verified here
  exact (Memory.fails_iff h.verified next walk whole).trans
    ((Memory.blocked_iff ready.active).symm.trans (blocked whole ready.inputs ready.tasks))

theorem Entered.whole_progress (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) (whole : Memory.Whole op) :
    (∃ g, step program.code.items d f op = .ok g) ↔ Budget f op := by
  have fails := entered.whole_failure here whole
  cases eq : step program.code.items d f op <;> simp [eq] at fails ⊢ <;> exact fails

open SHITalgebra Projection NameBalance

/-- 装入、开箱及元素移交所需的名字，在接收前无绑定；
    交出端是唯一占位或可读取的物理槽。值是否符合布局另行判定。 -/
def Columns (f : Frame) (op : Op) :=
  let xs := AggregateSafety.owners op
  (∀ i s, f.env i = some s → liveSlot f i = .ok s) ∧
  ∀ i ∈ xs, xs.count i = 1 ∧
    if AggregateSafety.receives op then f.env i = none ∧ i ∉ f.vacant
    else (f.env i = none ∧ f.vacant.count i = 1) ∨
      (∃ s, liveSlot f i = .ok s ∧ i ∉ f.vacant)

structure Replayed (root : Frame) (d : Nat) (p : Procedure) (code : CheckedProcedures)
    (pre : List Op) (op : Op) (f : Frame) (a b : Replay.Cursor) (us vs : List Owner.Instr) : Prop where
  path : ExecutionPrefix p.code (pre ++ [op])
  walk : Walk code.items d (Access.Verified code (128-d) (d+1)) root root pre f
  start : Replay.run {} (pre.flatMap Op.effects) = some (a,us)
  actual : Replay.run a op.effects = some (b,vs)
  shape : vs.map Replay.eraseHint = op.effects.map Replay.eraseHint
  safe : ∀ zs, zs <+: us ++ vs → Owner.SafeRun zs
  before : AggregateSafety.State p root pre f a
  images : ∀ i ∈ PortScan.mentioned op, AggregateSafety.Corresponds f a i
  succeeded : ∀ g, step code.items d f op = .ok g →
    Site code.items d (Access.Verified code (128-d) (d+1)) root g pre op [] (us ++ vs) f g a b ∧
    AggregateSafety.State p root (pre ++ [op]) g b ∧
    (∀ i ∈ PortScan.mentioned op, AggregateSafety.Corresponds g b i) ∧
    Steps f g (resident op) ∧ StorageSafety.Facts p.modes f g op ∧
    (AggregateSafety.Relevant op → AggregateSafety.Certificate p root pre op f g a b)

theorem Entered.replay (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) :
    ∃ pre a b us vs, Replayed root d p program.code pre op f a b us vs := by
  have h := entered.checked
  obtain ⟨pre,next,walk,route,allowed,keeps⟩ := Before.verified_site h.verified here
  have check := h.verified.entry.1.prepared
  have mem := h.verified.member
  have hand := CheckedProcedures.handoff_prefix mem next
  obtain ⟨b,ys,ran,_,_,safe⟩ := next.safe (program.code.projected _ mem)
  rw [List.flatMap_append,List.flatMap_singleton] at ran
  obtain ⟨a,us,vs,left,right,rfl⟩ := Replay.cut ran
  have preCount := occupancy walk
    (fun x m => hand x (List.mem_append_left _ m)) left ((check.ready next).front rfl)
  have valid := (Before.site h.verified h.depth here).1
  have state : AggregateSafety.State p root pre f a := ⟨walk.last,valid,preCount⟩
  refine ⟨pre,a,b,us,vs,next,walk,left,right,Replay.same_ops right,safe,state,?_,?_⟩
  · exact fun _ used => state.image (PortScan.aligned check (fun _ => rfl) next used)
  intro g ok
  have children : Route.Children program.code.items d (Sound program.code (128-d) (d+1)) := by
    intro q member room child bound
    have source := procedure_sound (code := program.code) (depth := d+1) member bound (by omega)
    rw [show 129-(d+1) = 128-d by omega] at source
    exact source
  have tracked := (inspect_step op walk.last children).2 g ok
  have atOp : Site program.code.items d (Access.Verified program.code (128-d) (d+1))
      root g pre op [] (us ++ vs) f g a b :=
    ⟨walk,route,ok,.nil tracked,hand op (by simp),us,vs,left,right,Replay.same_ops right,
      List.prefix_refl _,safe us (List.prefix_append _ _),safe _ (List.prefix_refl _)⟩
  have full := walk.append (.one walk.last route ok (.nil tracked))
  rw [← List.flatMap_singleton (f := Op.effects),← List.flatMap_append] at ran
  have post : AggregateSafety.State p root (pre ++ [op]) g b :=
    ⟨tracked,(keeps ok).valid,occupancy full hand ran (check.ready next)⟩
  refine ⟨atOp,post,?_,Before.balance h.verified h.depth here ok,
    StorageSafety.at_site h.verified next atOp,AggregateSafety.at_site h.verified next atOp⟩
  intro i used
  have nop : ports op = [] := by cases op <;> first | rfl | simp [PortScan.mentioned] at used
  exact post.image (by simpa [offset,nop] using PortScan.aligned check (fun _ => rfl) next used)

/-- 端口可以先于真实交接，物理名字仍有且仅有一项责任。
    输入或条件清理可以是占位，访问实物时名字一定能定位到活槽。 -/
structure Present (f : Frame) (op : Op) : Prop where
  separate : Presence.valid op
  distinct : ∀ ⦃x parent s⦄, op = .storage (.child x parent) →
    f.env x = some s → f.env parent ≠ some s
  counted : ∀ i ∈ Presence.needed op, count f i = 1
  slot : ∀ i ∈ Presence.needed op, i ∉ f.vacant → ∃ s, liveSlot f i = .ok s

theorem Entered.present (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) :
    Present f op := by
  have h := entered.checked
  obtain ⟨pre,a,b,us,vs,z⟩ := entered.replay here
  have mem := h.verified.member
  have hand := CheckedProcedures.handoff_prefix mem z.path
  have steps := NameBalance.balance z.walk
    (fun x m => hand x (List.mem_append_left _ m)) z.start
    ((h.verified.entry.1.prepared.ready z.path).front rfl)
  have uses := program.safety.present p mem
  simp only [Presence.checkOne,Bool.and_eq_true] at uses
  have one : ∀ i ∈ Presence.needed op, count f i = 1 := by
    intro i read
    have eq : 1 - count root i = net i (pre.flatMap resident) :=
      NameScan.at_use (rule := Presence.rule) (entry := fun j => 1 - count root j)
        h.names z.path read
    rw [steps,← eq]
    omega
  obtain ⟨separate,owner⟩ := Bool.and_eq_true_iff.mp (z.path.allOps uses.1.1 op (by simp))
  refine ⟨separate,?_,one,?_⟩
  · rintro x parent s rfl child same
    simp [Presence.childOwner] at owner
    exact owner.1.2 (z.before.valid.unique owner.2 child same)
  intro i read active
  rcases count_one (one i read) with ⟨has,_⟩|⟨_,gap⟩
  · obtain ⟨s,env⟩ := Option.isSome_iff_exists.mp has
    exact ⟨s,by simp [liveSlot,env,z.before.valid.live env]; rfl⟩
  rw [List.count_eq_zero_of_not_mem active] at gap
  contradiction

/-- 到达指令即可取得的资源结论，既不要求当前指令成功，也不要求整个过程完成。 -/
structure AtStep (code : CheckedProcedures) (d : Nat) (p : Procedure)
    (root : Frame) (op : Op) (f : Frame) : Prop where
  arguments : Origin.Sourced code.items f ∧ CallStack.need op ≤ f.stack.length
  permission : Lower.respects p.modes [] op
  exactPorts : op.exactHandoff
  present : Present f op
  packing : Packing f op
  pre : Preconditions code.items f op
  replay : ∃ prefixOps a b us vs, Replayed root d p code prefixOps op f a b us vs
  whole : Memory.Whole op →
    ((∃ g, step code.items d f op = .ok g) ↔ Budget f op) ∧
    ((∃ err, step code.items d f op = .error err) ↔ ¬Budget f op)
  aggregate : AggregateSafety.Relevant op → Columns f op ∧
    ((∃ g, step code.items d f op = .ok g) ↔ AggregateSafety.Ready f op) ∧
    ((∃ err, step code.items d f op = .error err) ↔ ¬AggregateSafety.Ready f op)

theorem Entered.at_step (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) :
    AtStep program.code d p root op f := by
  have h := entered.checked
  obtain ⟨_,next,walk,_,permit,_⟩ := Before.verified_site h.verified here
  have names := entered.present here
  have pre := entered.preconditions here
  exact ⟨Before.arguments h.verified here,permit,Before.handoff h.verified h.depth here,
    names,entered.packing here names.separate pre.tasks,pre,
    entered.replay here,fun kind => ⟨entered.whole_progress here kind,entered.whole_failure here kind⟩,
    fun kind => ⟨AggregateSafety.physical_inputs h.verified next walk kind,
      AggregateSafety.ready_iff h.verified next walk kind,
      AggregateSafety.failure_iff h.verified next walk kind⟩⟩

variable {code : CheckedProcedures}

/-- 所有真正触及的外层容器、任务句柄与等待目标都有活槽，
    即使执行器随后因下标、布局或宿主条件而中止。 -/
theorem AtStep.root_live (h : AtStep code d p root op f) {i}
    (used : i ∈ Presence.roots op) :
    i ∉ f.vacant ∧ ∃ s, liveSlot f i = .ok s := by
  have active : i ∉ f.vacant :=
    fun gap => List.not_mem_nil (h.pre.active (List.mem_append_right _ used) gap)
  refine ⟨active,h.present.slot i ?_ active⟩
  cases op <;> try exact used
  case inactive => contradiction
  case launch => exact List.mem_cons.mpr (.inl (List.mem_singleton.mp used))
  case host input key => cases key <;> first | exact used | contradiction

/-- 一个已登记的名字只能处于占位或拥有活槽两种状态之一。 -/
theorem Present.live_iff (h : Present f op) {i} (m : i ∈ Presence.needed op) :
    (∃ s, liveSlot f i = .ok s) ↔ i ∉ f.vacant := by
  refine ⟨?_,h.slot i m⟩
  rintro ⟨s,found⟩
  rcases count_one (h.counted i m) with ⟨_,live⟩|⟨missing,_⟩
  · exact live
  rw [(Physical.live_ok found).1] at missing
  contradiction

/-- 标注非活动分支时，失败一定能指出一项真实存活的对象。
    空列表必通过。不会用缺少绑定冒充空列。 -/
theorem AtStep.inactive_iff {ids}
    (h : AtStep code d p root (.inactive ids) f) :
    (step code.items d f (.inactive ids) = .ok f ↔ ∀ i ∈ ids, i ∈ f.vacant) ∧
    ((∃ msg, step code.items d f (.inactive ids) = .error msg) ↔
      ∃ i ∈ ids, ∃ s, liveSlot f i = .ok s) := by
  have live : (∃ i ∈ ids, ∃ s, liveSlot f i = .ok s) ↔ ∃ i ∈ ids, i ∉ f.vacant :=
    exists_congr fun i => and_congr_right fun mem => h.present.live_iff mem
  rw [live]
  by_cases all : ids.all f.vacant.contains
  · have ok : step code.items d f (.inactive ids) = .ok f := by
      simp only [step,executeOp,all,↓reduceIte]
      rfl
    simp at all
    simp [ok]
    exact all
  · have stop : step code.items d f (.inactive ids) = .error "MATCH: 非活动分支含有效资源" := by
      simp only [step,executeOp,all]
      rfl
    simp at all
    simp [stop,all]

/-- 登记分配依赖时两个名字都能解析为不同活槽。该步只写可选轨迹。 -/
theorem AtStep.dependency {x parent}
    (h : AtStep code d p root (.storage (.child x parent)) f) :
    ∃ s t g, s ≠ t ∧ f.env x = some s ∧ f.env parent = some t ∧
      step code.items d f (.storage (.child x parent)) = .ok g ∧
      StorageSafety.Dependency f g x parent ∧ g.heap = f.heap ∧ g.trees = f.trees ∧ g.env = f.env := by
  obtain ⟨_,s,a⟩ := h.root_live (i := x) (.head _)
  obtain ⟨_,t,b⟩ := h.root_live (i := parent) (by simp [Presence.roots])
  obtain ⟨child,alive⟩ := Physical.live_ok a
  obtain ⟨source,live⟩ := Physical.live_ok b
  let g : Frame := {f with exec.events := f.exec.events.map (Array.push · s!"Depend slot={s} parent={t}")}
  refine ⟨s,t,g,fun eq => h.present.distinct rfl child (eq.symm ▸ source),child,source,?_,
    ⟨s,t,child,source,alive,live,rfl,rfl⟩,rfl,rfl,rfl⟩
  simp only [step,executeOp,bind_pure,storageOp,child,source]
  rfl

/-- 装入普通字段、移交唯一对象和跳过占位都已就绪。此时装箱
    成功的充要条件仅是目标尚未被初始化。 -/
theorem AtStep.seal_iff {box fields}
    (h : AtStep code d p root (.seal box fields) f) :
    ∃ s, liveSlot f box = .ok s ∧
      ((∃ g, step code.items d f (.seal box fields) = .ok g) ↔ s ∉ f.trees) := by
  obtain ⟨_,s,slot⟩ := h.root_live (i := box) (.head _)
  have env := (Physical.live_ok slot).1
  refine ⟨s,slot,(h.aggregate trivial).2.1.trans ?_⟩
  constructor
  · rintro ⟨j,atBox,unused,_⟩
    exact Option.some.inj (atBox.symm.trans env) ▸ unused
  exact fun gap => ⟨s,env,gap,h.packing s env⟩

/-- 追加只剩布局标量和容量条件。没有对被追加值或其所有权的额外假设。 -/
theorem AtStep.append_iff {box x ty l}
    (h : AtStep code d p root (.elements (.append box x ty) l) f) :
    ∃ s, liveSlot f box = .ok s ∧
      ((∃ g, step code.items d f (.elements (.append box x ty) l) = .ok g) ↔
        ∃ raw : Int, f.stack[0]? = some (.scalar raw) ∧
          let n := (f.trees[s]?.getD #[]).size
          let size := raw.toNat / 64
          raw.toNat < 2^70 ∧ l.alignment ≤ 2^(raw.toNat % 64) ∧
          Buffer.fits size l.size n ∧ Buffer.fits size l.size (n+1)) := by
  obtain ⟨_,s,slot⟩ := h.root_live (i := box) (.head _)
  have env := (Physical.live_ok slot).1
  refine ⟨s,slot,(h.aggregate trivial).2.1.trans ?_⟩
  constructor
  · rintro ⟨raw,top,j,atBox,a,b,c,room,_⟩
    have eq : j = s := Option.some.inj (atBox.symm.trans env)
    subst j
    exact ⟨raw,top,a,b,c,room⟩
  rintro ⟨raw,top,a,b,c,room⟩
  exact ⟨raw,top,s,env,a,b,c,room,h.packing s env⟩

/-- 启动必定成功，恰好增加该句柄与实际输入槽之间的一条等待义务。
    未激活的可选输入不借读任何物理槽。 -/
theorem AtStep.launched {id src} (h : AtStep code d p root (.launch id src) f) :
    ∃ key dep g, liveSlot f id = .ok key ∧ f.pending.lookup key = none ∧
      (src.filter (fun x => !f.vacant.contains x)).mapM (liveSlot f) = .ok dep ∧
      step code.items d f (.launch id src) = .ok g ∧ g.pending = (key,dep) :: f.pending ∧
      g.env = f.env ∧ g.heap = f.heap ∧ g.trees = f.trees := by
  obtain ⟨_,key,slot⟩ := h.root_live (i := id) (.head _)
  have idle : Memory.Idle f id false := h.pre.tasks
  have free := (idle key (Physical.live_ok slot).1).2 rfl
  have ready : ∃ dep, (src.filter (fun x => !f.vacant.contains x)).mapM (liveSlot f) = .ok dep := by
    cases src with
    | none => exact ⟨none,rfl⟩
    | some i =>
      by_cases gap : i ∈ f.vacant
      · refine ⟨none,?_⟩
        simp [gap,Option.filter]; rfl
      obtain ⟨v,bound⟩ := h.present.slot i (by simp [Presence.needed]) gap
      refine ⟨some v,?_⟩
      simp [Option.filter,gap,Option.mapM,bound]; rfl
  obtain ⟨dep,read⟩ := ready
  refine ⟨key,dep,?_⟩
  have next {α β} (a : α) (fn : α → Check β) : ((Except.ok a : Check α) >>= fn) = fn a := rfl
  simp only [step,executeOp,bind_pure,launch,slot,read,free,true_and]
  rw [next,next,free]
  simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

end Accord.Run.Safety
