import Accord.Proof.CallBalance

/-! 沿任意实际路径组合逐步结论。port 只改投影，参数在 enter 时已经装进帧，
    出口结果在 leave 前仍留在帧内。用入口和前缀的端口计算这项差额。
    整个定义不需要知道中间帧、物理槽号或重放选择的提示槽。 -/
namespace Accord
open SHITalgebra Projection Run Run.Physical

namespace NameBalance
variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {root f g : Frame}
    {ops : List Op} {op : Op} {a b : Replay.Cursor} {ys : List Owner.Instr}

def offset (f : Frame) (a : Replay.Cursor) (ops : List Op) (i : Nat) :=
  count f i - mark a.frame.env i - net i (ops.flatMap ports)

/-- 在直接调用前，涉及本次交接的名字不能还欠一个端口动作。
    只检查入口和指令列，不把中间帧上的对应结论当成前提。 -/
def Ready (f : Frame) (a : Replay.Cursor) (ops : List Op) : Prop :=
  ∀ pre t args target fields slots post, ops = pre ++ .invoke t args target fields slots :: post →
    ∀ i, touches (Op.invoke t args target fields slots).effects i → offset f a pre i = 0

private theorem partition (op : Op) (i : Nat) :
    net i op.effects = net i (resident op) + net i (ports op) := by
  cases op <;> simp only [ports,resident,net_nil,Int.add_zero,Int.zero_add] <;> rfl

private theorem advance (ran : Replay.run a op.effects = some (b,ys))
    (step : Steps f g (resident op)) (pre : List Op) (i : Nat) :
    offset g b pre i = offset f a (op :: pre) i := by
  simp only [offset,step i,replay ran,List.flatMap_cons,net_append,partition op i]
  omega

theorem Ready.unobserved (same : ∀ i, count g i = count f i)
    (ready : Ready f a ops) : Ready g a ops := by
  intro pre t args target fields slots post eq i hit
  simpa only [offset,same] using ready pre t args target fields slots post eq i hit

theorem Ready.head (ready : Ready f a (op::ops)) :
    ∀ t args target fields slots, op = .invoke t args target fields slots →
      Aligned f a op.effects := by
  rintro t args target fields slots rfl i hit
  have eq := ready [] t args target fields slots ops rfl i hit
  simp only [offset,List.flatMap_nil,net_nil,Int.sub_zero] at eq
  omega

theorem Ready.next (ready : Ready f a (op::ops))
    (ran : Replay.run a op.effects = some (b,ys))
    (step : Steps f g (resident op)) : Ready g b ops := by
  intro pre t args target fields slots post eq i hit
  rw [advance ran step]
  exact ready (op :: pre) t args target fields slots post (by rw [eq]; rfl) i hit

theorem balance (w : Walk ps d sub root f ops g) (fit : ∀ x ∈ ops, x.exactHandoff)
    (ran : Replay.run a (ops.flatMap Op.effects) = some (b,ys)) (ready : Ready f a ops) :
    Steps f g (ops.flatMap resident) := by
  induction w generalizing a ys with
  | nil => exact .same rfl rfl
  | clock h clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock
    exact ih fit ran (ready.unobserved (fun _ => rfl))
  | test h test _ ih =>
    unfold popCond at test
    obtain ⟨⟨n,u⟩,pop,eq⟩ := bind_ok test
    cases eq
    rw [popInt_shape pop] at ih
    exact ih fit ran (ready.unobserved (fun _ => rfl))
  | @one f op g xs last h route ok tail ih =>
    rw [List.flatMap_cons] at ran
    obtain ⟨m,_,_,left,right,_⟩ := Replay.cut ran
    have step := instruction h ok (fit op (by simp)) left ready.head
    have next := ready.next left step
    exact step.append (ih (fun x mem => fit x (List.mem_cons_of_mem _ mem)) right next)

theorem Ready.front {pre post} (ready : Ready f a ops) (eq : ops = pre ++ post) :
    Ready f a pre := by
  intro left t args target fields slots right cut
  exact ready left t args target fields slots (right ++ post) (by simp [eq,cut])

theorem Ready.noPorts (agree : ∀ i, count f i = mark a.frame.env i)
    (none : ∀ op ∈ ops, ports op = []) : Ready f a ops := by
  intro pre t args target fields slots post eq i _
  have empty : pre.flatMap ports = [] := List.flatMap_eq_nil_iff.mpr
    (fun op mem => none op (by simp [eq,mem]))
  simp [offset,empty,agree,net_nil]

theorem partition_path (ops : List Op) (i : Nat) :
    net i (ops.flatMap Op.effects) = net i (ops.flatMap resident) + net i (ops.flatMap ports) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.flatMap_cons,net_append,ih,partition op i]
    omega

theorem occupancy (w : Walk ps d sub root f ops g) (fit : ∀ x ∈ ops, x.exactHandoff)
    (ran : Replay.run a (ops.flatMap Op.effects) = some (b,ys)) (ready : Ready f a ops) (i : Nat) :
    count g i = mark b.frame.env i + offset f a ops i := by
  rw [balance w fit ran ready i,replay ran,partition_path]
  unfold offset
  omega

/-- 投影缺名时无实槽也无占位，有名时实槽与恰好一个非活动占位二选一。
    不同 shared 名字可以指向同一个实槽。 -/
def Reflects (f : Frame) (a : Replay.Cursor) (i : Nat) : Prop :=
  if (a.frame.env i).isSome then
    ((f.env i).isSome ∧ i ∉ f.vacant) ∨ (f.env i = none ∧ f.vacant.count i = 1)
  else f.env i = none ∧ i ∉ f.vacant

theorem reflects {i} (ok : count f i = mark a.frame.env i) : Reflects f a i := by
  unfold Reflects
  unfold mark at ok
  split
  · exact count_one (ok.trans (ite_eq_left (by assumption)))
  · exact count_zero (ok.trans (ite_eq_right (by assumption)))

theorem reflects_iff {i} : Reflects f a i ↔ count f i = mark a.frame.env i := by
  refine ⟨?_,reflects⟩
  unfold Reflects
  intro ok
  split at ok
  · rename_i active
    rcases ok with ⟨live,missing⟩ | ⟨empty,one⟩
    · simp [count,mark,active,live,List.count_eq_zero_of_not_mem missing]
    · simp [count,mark,active,empty,one]
  · rename_i inactive
    simp [count,mark,inactive,ok.1,List.count_eq_zero_of_not_mem ok.2]

end NameBalance

namespace Acceptance
open NameBalance
variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {s last : Frame}
    {ops pre post : List Op} {ys : List Owner.Instr}

/-- 任意成功前缀，包括报错前最后一条成功指令。保留 E 的安全证据，
    并指出哪些名字的责任已经同步，哪些仍跨越端口。 -/
theorem Paired.names (h : Paired ps d sub s last ops ys)
    (cut : ops = pre ++ post) (ready : NameBalance.Ready s {} pre) :
    ∃ mid a zs, Walk ps d sub s s pre mid ∧ Walk ps d sub s mid post last ∧
      Tracked s mid ∧ Replay.run {} (pre.flatMap Op.effects) = some (a,zs) ∧
      zs <+: ys ∧ Owner.SafeRun zs ∧
      (∀ i, count mid i = mark a.frame.env i + offset s {} pre i) ∧
      (∀ i, offset s {} pre i = 0 → Reflects mid a i) := by
  obtain ⟨mid,a,zs,left,right,valid,ran,part,_,safe⟩ := h.split pre post cut
  have counts := occupancy left (fun op mem => h.ports op (by simp [cut,mem])) ran ready
  refine ⟨mid,a,zs,left,right,valid,ran,part,safe,counts,?_⟩
  intro i eq
  exact reflects (by rw [counts,eq,Int.add_zero])

/-- 同一调用点的输入和输出。即使别的名字还在端口之间，本次交接涉及的名字
    在调用前后都与回放一致。 -/
theorem Paired.call_names {t args target fields slots}
    (h : Paired ps d sub s last ops ys)
    (cut : ops = pre ++ .invoke t args target fields slots :: post)
    (ready : NameBalance.Ready s {} ops) :
    let op := Op.invoke t args target fields slots
    ∃ f g a b, Site ps d sub s last pre op post ys f g a b ∧
      ∀ i, touches op.effects i → Reflects f a i ∧ Reflects g b i := by
  dsimp only
  obtain ⟨f,g,a,b,site⟩ := h.locate cut
  obtain ⟨_,_,first,ran,_⟩ := site.replay
  have counts := occupancy site.left (fun op mem => h.ports op (by simp [cut,mem])) first
    (ready.front cut)
  have before : Aligned f a (Op.invoke t args target fields slots).effects :=
    fun i hit => by rw [counts,ready pre t args target fields slots post cut i hit,Int.add_zero]
  have after := invoked site.left.last.toWithin site.ran site.ports ran before
  exact ⟨f,g,a,b,site,fun i hit =>
    ⟨reflects (before i hit),reflects (by rw [after i,before i hit,replay ran])⟩⟩

/-- 端口条件也是必要的。沿实际路径，从最早的一次直接调用开始反推，
    不假定回放槽号等于执行槽号。 -/
theorem Paired.ready_iff (h : Paired ps d sub s last ops ys) :
    NameBalance.Ready s {} ops ↔
      ∀ pre t args target fields slots post, ops = pre ++ .invoke t args target fields slots :: post →
        ∃ f g a b, Site ps d sub s last pre (.invoke t args target fields slots) post ys f g a b ∧
          ∀ i, touches (Op.invoke t args target fields slots).effects i → Reflects f a i := by
  constructor
  · intro ready pre t args target fields slots post cut
    obtain ⟨f,g,a,b,atCall,both⟩ := h.call_names cut ready
    exact ⟨f,g,a,b,atCall,fun i hit => (both i hit).1⟩
  intro seen
  suffices aux : ∀ n : Nat, ∀ left right, ops = left ++ right → left.length ≤ n →
      NameBalance.Ready s {} left from aux ops.length ops [] (by simp) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro left right eq len
    simp at len
    simp [NameBalance.Ready,len]
  | succ n ih =>
    intro left right eq len pre t args target fields slots after cut i hit
    have full : ops = pre ++ .invoke t args target fields slots :: (after ++ right) := by
      simp [eq,cut]
    have prior := ih pre _ full (by simp [cut] at len; omega)
    obtain ⟨f,g,a,b,site,agree⟩ := seen pre t args target fields slots _ full
    obtain ⟨_,_,first,_⟩ := site.replay
    have delta := occupancy site.left (fun op mem => h.ports op (by simp [full,mem])) first prior i
    have presence := reflects_iff.mp (agree i hit)
    omega

/-- 主帧从空环境开始，到所查边界为止没有 port 即可直接消去差额。
    前缀里仍可包含闭包、分支跳转和任意多个直接调用。 -/
theorem Paired.main_names {trace fuel limit grants}
    (h : Paired ps d sub (initial trace fuel limit grants) last ops ys)
    (cut : ops = pre ++ post) (noPort : ∀ op ∈ pre, NameBalance.ports op = []) :
    ∃ mid a zs, Walk ps d sub (initial trace fuel limit grants) (initial trace fuel limit grants) pre mid ∧
      Replay.run {} (pre.flatMap Op.effects) = some (a,zs) ∧ zs <+: ys ∧ Owner.SafeRun zs ∧
      ∀ i, Reflects mid a i := by
  have ready : NameBalance.Ready (initial trace fuel limit grants) {} pre :=
    .noPorts (fun _ => rfl) noPort
  obtain ⟨mid,a,zs,left,_,_,ran,part,safe,_,same⟩ := h.names cut ready
  have empty := List.flatMap_eq_nil_iff.mpr noPort
  exact ⟨mid,a,zs,left,ran,part,safe,fun i => same i (by rw [offset,empty]; rfl)⟩

end Acceptance

end Accord
