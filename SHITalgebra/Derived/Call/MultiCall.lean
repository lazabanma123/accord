import SHITalgebra.Derived.Call.MixedCall

/-! 任意有限个独占标量输出。整组先核对读写权限，按顺序完成共享计算。
仅当全部计算成功时才执行写入。暂存值不携带资源清理责任。 -/
namespace SHITalgebra.Owner.MultiCall
open Borrow SharedCall

structure Job where
  dst : Name
  fn : Verified
  args : List Name

structure Bound where
  job : Job
  slot : Slot
  view : View

abbrev Plan := List Bound
abbrev Choices := List (List Nested.Schedule)
abbrev Writes := List (Slot × Nat)
abbrev Result := Except Scalar.Fault Writes

variable {aliases : List Alias} {f : Frame aliases} {l : Loans} {jobs : List Job}
  {plan : Plan} {h : Heap} {ws : Writes}

def bindJob (l : Loans) (f : Frame aliases) (job : Job) : Option Bound := do
  let (s,view) ← MixedCall.direct job.fn l f job.dst job.args
  return ⟨job,s,view⟩

def Checked (l : Loans) (f : Frame aliases) (plan : Plan) : Prop :=
  ∀ b ∈ plan, MixedCall.direct b.job.fn l f b.job.dst b.job.args = some (b.slot,b.view)

-- 单项检查无法排除另一个输出与本项的输入重叠。
def Separate (l : Loans) (f : Frame aliases) (plan : Plan) : Prop :=
  (plan.map Bound.slot).Nodup ∧
    ∀ w ∈ plan, ∀ b ∈ plan, ∀ a ∈ b.job.args,
      NamedLoan.lookup l f.env f.table a ≠ some w.slot

instance (l : Loans) (f : Frame aliases) (plan : Plan) : Decidable (Separate l f plan) := by
  unfold Separate
  infer_instance

def prepare (l : Loans) (f : Frame aliases) (jobs : List Job) : Option Plan := do
  let plan ← jobs.mapM (bindJob l f)
  if Separate l f plan then some plan else none

private theorem mapped (ok : jobs.mapM (bindJob l f) = some plan) :
    plan.map Bound.job = jobs ∧ Checked l f plan := by
  induction jobs generalizing plan with
  | nil =>
    simp at ok
    subst plan
    simp [Checked]
  | cons j rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,more,eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨s,view⟩,pass,one⟩ := Option.bind_eq_some_iff.mp head
    cases eq
    cases one
    obtain ⟨same,valid⟩ := ih more
    refine ⟨by simp [same],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact pass
    · exact valid x mem

theorem prepared (ok : prepare l f jobs = some plan) :
    plan.map Bound.job = jobs ∧ Checked l f plan ∧ Separate l f plan := by
  obtain ⟨bs,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · cases rest
    exact ⟨(mapped pass).1,(mapped pass).2,by assumption⟩
  · contradiction

theorem disjoint (ok : prepare l f jobs = some plan) :
    (plan.map Bound.slot).Nodup ∧
    ∀ w ∈ plan, ∀ b ∈ plan, ∀ x ∈ b.job.fn.params, b.view x ≠ some w.slot := by
  obtain ⟨_,valid,unique,separate⟩ := prepared ok
  refine ⟨unique,?_⟩
  intro w hw b hb x mem eq
  have linked := (MixedCall.linked (valid b hb)).2.1
  obtain ⟨a,ha,_,bound,access⟩ := authorized linked x mem
  rw [eq] at bound
  cases bound
  exact separate w hw b hb a ha (NamedLoan.lookup_iff.mpr access)

-- 规格中的每个结果都取自入口堆；失败分支不携带任何待写值。
def values (h : Heap) : Plan → Result
  | [] => .ok []
  | b :: rest =>
    match evaluate b.view h b.job.fn.body.result with
    | .error err => .error err
    | .ok n => (values h rest).map (fun xs => (b.slot,n) :: xs)

-- 实际执行依次传递读结果寄存器，遇到第一个错误即停止。
def stage : Plan → Heap → Choices → Option (Heap × Result)
  | [], h, _ => some (h,.ok [])
  | b :: rest, h, cs => do
    let (mid,value) ← invoke b.job.fn b.view h (cs.headD [])
    match value with
    | .error err => return (mid,.error err)
    | .ok n =>
      let (last,tail) ← stage rest mid cs.tail
      return (last,tail.map (fun xs => (b.slot,n) :: xs))


private theorem same_values (h : Heap) (acc : Nat) (plan : Plan) :
    values {h with acc := acc} plan = values h plan := by
  induction plan with
  | nil => rfl
  | cons b rest ih =>
    rw [values,values,ih]
    rfl

theorem staged (valid : Checked l f plan) (entry : project h = f.table) (cs : Choices) :
    ∃ acc, stage plan h cs = some ({h with acc := acc},values h plan) ∧
      values h plan ≠ .error .invalid := by
  induction plan generalizing h cs with
  | nil => exact ⟨h.acc,rfl,by simp [values]⟩
  | cons b rest ih =>
    have head := (MixedCall.linked (valid b (by simp))).2.1
    obtain ⟨n,ran,safe⟩ := SharedCall.returned head entry (cs.headD [])
    cases result : evaluate b.view h b.job.fn.body.result with
    | error fault =>
      cases fault with
      | invalid => exact (safe result).elim
      | overflow => exact ⟨n,by rw [stage,ran]; simp [values,result]⟩
    | ok value =>
      have tail : Checked l f rest := fun j hj => valid j (List.mem_cons_of_mem _ hj)
      obtain ⟨m,later,good⟩ := ih tail (h := {h with acc := n}) entry cs.tail
      rw [same_values] at later good
      refine ⟨m,?_⟩
      rw [stage,ran]
      cases eq : values h rest with
      | error err =>
        cases err with
        | invalid => exact (good eq).elim
        | overflow => simp [result,later,eq,values,Except.map]
      | ok xs => simp [result,later,eq,values,Except.map]

theorem targets (success : values h plan = .ok ws) :
    ws.map Prod.fst = plan.map Bound.slot := by
  induction plan generalizing ws with
  | nil => cases success; rfl
  | cons b rest ih =>
    cases result : evaluate b.view h b.job.fn.body.result <;>
      cases tail : values h rest <;> simp [values,result,tail,Except.map] at success
    subst ws
    simp [ih tail]

def ops (ws : Writes) : List Op :=
  ws.map (fun p => .use (.slot p.1) (.write p.2))

-- 用当前位置的真实值执行每一次 Heap.step；无需假定写入阶段一定成功。
def store (h : Heap) (ws : Writes) := execute Heap.step h (ops ws)

structure Stored (h last : Heap) (ws : Writes) : Prop where
  unchanged : ∀ r, r ∉ ws.map Prod.fst → last.data r = h.data r
  written : ∀ p ∈ ws, last.data p.1 = some p.2
  epoch : last.epoch = h.epoch
  refs : last.refs = h.refs
  table : project last = project h

theorem store_sound (unique : (ws.map Prod.fst).Nodup)
    (live : ∀ s ∈ ws.map Prod.fst, (h.data s).isSome = true) :
    ∃ last, store h ws = some last ∧ Stored h last ws := by
  induction ws generalizing h with
  | nil => exact ⟨h,rfl,fun _ _ => rfl,by simp,rfl,rfl,rfl⟩
  | cons pair rest ih =>
    obtain ⟨s,n⟩ := pair
    obtain ⟨absent,other⟩ := List.nodup_cons.mp unique
    obtain ⟨old,data⟩ := Option.isSome_iff_exists.mp (live s (by simp))
    let mid := {h with data := put h.data s (some n)}
    have same : project mid = project h := by
      apply (Table.mk.injEq ..).mpr
      refine ⟨?_,rfl⟩
      funext r
      by_cases eq : r = s <;> simp [mid,put,eq,data]
    have ready : ∀ r ∈ rest.map Prod.fst, (mid.data r).isSome = true := by
      intro r hr
      change (project mid).live r = true
      rw [same]
      exact live r (List.mem_cons_of_mem _ hr)
    obtain ⟨last,done,post⟩ := ih other ready
    refine ⟨last,?_,?_,?_,post.epoch,post.refs,post.table.trans same⟩
    · change (h.step (.use (.slot s) (.write n))).bind (fun k => store k rest) = _
      simpa [Heap.step,Heap.lookup,Heap.applyAt,data,mid] using done
    · intro r hr
      simp only [List.map_cons,List.mem_cons,not_or] at hr
      rw [post.unchanged r hr.2]
      simp [mid,put,hr.1]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | mem
      · rw [post.unchanged _ absent]
        simp [mid,put]
      · exact post.written p mem


def run (plan : Plan) (h : Heap) (cs : Choices) : Option (Heap × Result) := do
  let (mid,result) ← stage plan h cs
  match result with
  | .error err => return (mid,.error err)
  | .ok writes =>
    let last ← store mid writes
    return (last,.ok writes)

-- 无论此前已有多少结果，溢出都只改变读结果寄存器。
theorem unchanged_on_overflow (ok : prepare l f jobs = some plan)
    (entry : project h = f.table) (err : values h plan = .error .overflow) (cs : Choices) :
    ∃ acc, run plan h cs = some ({h with acc := acc},.error .overflow) := by
  obtain ⟨n,ran,_⟩ := staged (prepared ok).2.1 entry cs
  exact ⟨n,by simp [run,ran,err]⟩

-- 写入逐条发生。任意前缀也保留表和未触及的槽，不主张并发可见性。
theorem store_prefix {part : Writes} (ok : prepare l f jobs = some plan)
    (entry : project h = f.table) (success : values h plan = .ok ws)
    (pre : part <+: ws) (acc : Nat) :
    ∃ last, store {h with acc := acc} part = some last ∧ Stored h last part := by
  obtain ⟨_,valid,unique,_⟩ := prepared ok
  have slots := targets success
  rw [← slots] at unique
  have sub := pre.sublist.map Prod.fst
  let mid := {h with acc := acc}
  have live : ∀ s ∈ part.map Prod.fst, (mid.data s).isSome = true := by
    intro s hs
    have mem := sub.subset hs
    rw [slots] at mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    change (project h).live b.slot = true
    rw [entry,f.owns.cover]
    exact ⟨_,(MixedCall.linked (valid b hb)).1⟩
  obtain ⟨last,done,post⟩ := store_sound (unique.sublist sub) live
  exact ⟨last,done,post.unchanged,post.written,post.epoch,post.refs,post.table⟩

theorem written (ok : prepare l f jobs = some plan) (entry : project h = f.table)
    (success : values h plan = .ok ws) (cs : Choices) :
    ∃ last, run plan h cs = some (last,.ok ws) ∧ Stored h last ws ∧
      ∀ b ∈ plan, ∀ x ∈ b.job.fn.params, ∀ r, b.view x = some r → last.data r = h.data r := by
  obtain ⟨n,ran,_⟩ := staged (prepared ok).2.1 entry cs
  obtain ⟨last,done,post⟩ := store_prefix ok entry success (List.prefix_refl ws) n
  refine ⟨last,?_,post,?_⟩
  · simp [run,ran,success,done]
  · intro b hb x hx r hr
    apply post.unchanged
    rw [targets success]
    intro mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    exact (disjoint ok).2 w hw b hb x hx hr

theorem sound (ok : prepare l f jobs = some plan) (wf : NoFuture h)
    (entry : project h = f.table) (cs : Choices) :
    ∃ last, run plan h cs = some (last,values h plan) ∧
      values h plan ≠ .error .invalid ∧ project last = f.table ∧
      OwnOK f.env (project last) ∧ NoFuture last ∧
      last.epoch = h.epoch ∧ last.refs = h.refs := by
  obtain ⟨_,_,safe⟩ := staged (prepared ok).2.1 entry cs
  cases result : values h plan with
  | error err =>
    cases err with
    | invalid => exact (safe result).elim
    | overflow =>
      obtain ⟨n,ran⟩ := unchanged_on_overflow ok entry result cs
      exact ⟨_,ran,by simp,entry,entry.symm ▸ f.owns,wf,rfl,rfl⟩
  | ok ws =>
    obtain ⟨k,ran,post,_⟩ := written ok entry result cs
    have proj := post.table.trans entry
    refine ⟨k,ran,by simp,proj,proj.symm ▸ f.owns,?_,post.epoch,post.refs⟩
    intro a r g found
    rw [post.refs] at found
    rw [post.epoch]
    exact wf a r g found


-- 两种结果都能直接接同一份已获授权的调用者后续代码。
theorem caller_sound {body : Borrow.Code} {tail : List Instr} {e : Env} {out : Frame aliases}
    (ok : prepare l f jobs = some plan) (wf : NoFuture h) (entry : project h = f.table)
    (auth : Borrow.compile l f.env body = some (e,tail)) (checked : f.advance tail = some out)
    (cs : Choices) :
    ∃ mid last, run plan h cs = some (mid,values h plan) ∧
      evalWith Heap.step f.env mid tail = some (e,last) ∧ e = out.env ∧
      project last = out.table ∧ OwnOK e (project last) ∧ NoFuture last := by
  obtain ⟨mid,ran,_,proj,owns,safe,_⟩ := sound ok wf entry cs
  have typed := Frame.advance_iff.mp checked
  have eq : e = out.env := by
    obtain ⟨ops,lo⟩ := Borrow.replay auth
    unfold evalWith at typed
    rw [lo] at typed
    cases step : execute Table.step f.table ops <;> simp [step] at typed
    exact typed.1
  rw [← proj] at typed
  obtain ⟨valid,last,done,final,future⟩ := Owner.sound safe owns typed
  subst e
  exact ⟨mid,last,ran,done,rfl,final,final.symm ▸ valid,future⟩

end SHITalgebra.Owner.MultiCall
