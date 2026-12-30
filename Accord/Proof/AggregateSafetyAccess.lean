import Accord.Proof.AggregateSafety

/-! 聚合指令到达之前与完成之后的所有权。责任数包含占位，
    读取实际根仍要有真实活槽。 -/
namespace Accord.Run.AggregateSafety
open SHITalgebra Projection NameBalance Acceptance Physical

variable {root last f g : Frame} {a b : Replay.Cursor} {i : Nat}
    {code : CheckedProcedures} {n d : Nat} {p : Procedure}
    {pre : List Op} {op : Op}

/-- 外部交接列。元素只在追加和弹出资源时改变外部所有权。 -/
def owners : Op → List Nat
  | .seal _ fields | .openCell _ fields _ => ResultPorts.owners fields
  | .elements (.append _ x ty) _ | .elements (.take _ x ty _) _ =>
      if ty.resource then [x] else []
  | _ => []

def receives : Op → Bool
  | .openCell .. | .elements (.take ..) _ => true
  | _ => false

private def action (take : Bool) (i : Nat) : Owner.Instr :=
  if take then .create i 0 0 else .free i

private theorem actions (kind : Relevant op) (exactPorts : op.exactHandoff) :
    op.effects.map Replay.eraseHint = (owners op).map (action (receives op)) := by
  cases op <;> try contradiction
  case elements k _ =>
    cases k <;> simp only [owners,receives,Op.effects] <;> first | rfl | split <;> rfl
  case «seal» => rw [owners,ResultPorts.owners_eq]; exact exactPorts
  case openCell => rw [owners,ResultPorts.owners_eq]; exact exactPorts

theorem handoff_names (kind : Relevant op) (exactPorts : op.exactHandoff) :
    PortScan.mentioned op = owners op := by
  have eq : PortScan.mentioned op = (op.effects.map Replay.eraseHint).flatMap PortScan.operands := by
    have seen : PortScan.mentioned op = op.effects.flatMap PortScan.operands := by
      cases op <;> first | rfl | contradiction
    rw [seen]
    induction op.effects with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,← ih]; cases x <;> rfl
  rw [eq,actions kind exactPorts]
  induction owners op with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,ih]; cases receives op <;> rfl

private theorem impact (kind : Relevant op) (exactPorts : op.exactHandoff) :
    net i op.effects =
      if receives op then ((owners op).count i : Int) else -((owners op).count i : Int) := by
  rw [← erase_net,actions kind exactPorts]
  induction owners op with
  | nil => simp [net]
  | cons x xs ih =>
    rw [List.map_cons,net_cons,ih]
    by_cases eq : i = x
    · subst x; cases receives op <;> simp [action,change,unit] <;> omega
    · cases receives op <;> simp [action,change,unit,eq,Ne.symm eq]

private theorem binary (env : Owner.Env) (i : Nat) : mark env i = 0 ∨ mark env i = 1 := by
  unfold mark; split <;> simp

private theorem crossed (kind : Relevant op) (fit : op.exactHandoff)
    (eq : mark b.frame.env i = mark a.frame.env i + net i op.effects)
    (used : i ∈ owners op) :
    (owners op).count i = 1 ∧
    mark a.frame.env i = (if receives op then 0 else 1) ∧
    mark b.frame.env i = (if receives op then 1 else 0) := by
  rw [impact kind fit] at eq
  have x := binary a.frame.env i
  have y := binary b.frame.env i
  have pos := List.count_pos_iff.mpr used
  cases h : receives op <;> simp [h] at eq ⊢ <;> omega

/-- 即使当前操作稍后失败，E 也已排除了交接名重复、无主移出和覆盖资源。 -/
theorem entrance (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (kind : Relevant op) :
    Access.Valid p.modes f ∧ ∀ i ∈ owners op,
      (owners op).count i = 1 ∧ count f i = (if receives op then 0 else 1) := by
  have fit := CheckedProcedures.handoff_prefix h.member next op (by simp)
  obtain ⟨valid,a,b,_,ran,counts⟩ := Entry.at_action h next before
  refine ⟨valid,?_⟩
  intro i used
  have seen := (handoff_names kind fit).symm ▸ used
  obtain ⟨one,left,_⟩ := crossed kind fit (replay ran i) used
  exact ⟨one,(counts i seen).trans left⟩

theorem Certificate.handoff (h : Certificate p root pre op f g a b) (kind : Relevant op)
    (used : i ∈ owners op) :
    (owners op).count i = 1 ∧ count f i = (if receives op then 0 else 1) ∧
      count g i = (if receives op then 1 else 0) ∧ Corresponds f a i ∧ Corresponds g b i := by
  have seen : i ∈ PortScan.mentioned op := by rw [handoff_names kind h.exactPorts]; exact used
  obtain ⟨l,r⟩ := h.images seen
  have left := reflects_iff.mp l.1
  have right := reflects_iff.mp r.1
  have eq := h.steps i
  rw [left,right] at eq
  obtain ⟨one,s,t⟩ := crossed kind h.exactPorts eq used
  exact ⟨one,left.trans s,right.trans t,l,r⟩

def roots : Op → List Nat
  | .seal x _ | .openCell x _ _ => [x]
  | .elements (.relocate x y) _ => [x,y]
  | .elements (.append x ..) _ | .elements (.take x ..) _ | .elements (.get x ..) _
  | .elements (.set x ..) _ | .elements (.swapLast x ..) _ => [x]
  | _ => []

private theorem liveBoth (tr : Transfer f g a b op) (member : i ∈ roots op) :
    ∃ s, liveSlot f i = .ok s ∧ liveSlot g i = .ok s := by
  cases op <;> try contradiction
  case «seal» =>
    obtain ⟨s,_,_,x,y,_⟩ := tr
    simp only [roots,List.mem_singleton] at member
    subst i; exact ⟨s,x,y⟩
  case openCell =>
    obtain ⟨s,_,x,y,_⟩ := tr
    simp only [roots,List.mem_singleton] at member
    subst i; exact ⟨s,x,y⟩
  case elements k _ =>
    obtain ⟨effect,_⟩ := tr
    cases k <;> simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at member
    case relocate =>
      obtain ⟨s,t,x,y,_,_,_,_,_,env,_,heap,_⟩ := effect
      have keep : liveSlot g i = liveSlot f i := by simp [liveSlot,env,heap]
      rw [keep]
      rcases member with rfl|rfl
      · exact ⟨s,x,x⟩
      · exact ⟨t,y,y⟩
    all_goals subst i
    case append => obtain ⟨s,_,x,y,_⟩ := effect; exact ⟨s,x,y⟩
    case take => obtain ⟨s,_,x,y,_⟩ := effect; exact ⟨s,y,x⟩
    case get =>
      obtain ⟨s,_,_,x,_,_,_,_,env,_,heap,_⟩ := effect
      exact ⟨s,x,by simpa only [liveSlot,env,heap] using x⟩
    case set => obtain ⟨_,_,_,_,_,_,s,x,y,_⟩ := effect; exact ⟨s,x,y⟩
    case swapLast => obtain ⟨s,x,y,_⟩ := effect; exact ⟨s,x,y⟩

def RootImage (f : Frame) (a : Replay.Cursor) (i s : Nat) :=
  ∃ u, a.frame.env i = some u ∧ a.frame.table.live u ∧
    Access.Image a f u (some (s,f.heap.epoch s))

private theorem real {s} (same : Corresponds f a i) (physical : liveSlot f i = .ok s) :
    RootImage f a i s := by
  have x := (live_ok physical).1
  cases actual : a.frame.env i with
  | none => have := same.1; simp [Reflects,actual,x] at this
  | some u =>
    obtain ⟨live,image⟩ := same.2 u actual
    exact ⟨u,actual,live,by simpa [Access.identityAt,x] using image⟩

/-- 聚合操作不能读失效根，扩容的两个根也必须保活。根本身未必有交接动作，
    因而它在 E 中的具名对应仍须扣除未平的端口。 -/
theorem Certificate.roots_live (h : Certificate p root pre op f g a b)
    (member : i ∈ roots op) :
    ∃ s, liveSlot f i = .ok s ∧ liveSlot g i = .ok s ∧
      (offset root {} pre i = 0 → RootImage f a i s ∧ RootImage g b i s) := by
  obtain ⟨s,x,y⟩ := liveBoth h.transfer member
  exact ⟨s,x,y,fun eq => ⟨real (h.before.image eq) x,real (h.after.image eq) y⟩⟩

/-- 同一物理槽若承载不同逻辑槽，则它们是只读别名，整棵根及其世代都不变。 -/
theorem Certificate.alias {u v s k l} (h : Certificate p root pre op f g a b)
    (x : Access.Image a f u (some (s,k))) (y : Access.Image a f v (some (s,l))) (ne : u ≠ v) :
    k = l ∧ Access.SameCell f g s := by
  obtain ⟨eq,same,_⟩ := x.alias y ne h.before.valid h.keeps
  exact ⟨eq,same⟩

/-- 资源字段只能从活槽或唯一占位移出，接收列在开始时空闲。
    根若已有物理名字，未成功的指令也不能遇到墓槽。 -/
theorem physical_inputs (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (kind : Relevant op) :
    (∀ i s, f.env i = some s → liveSlot f i = .ok s) ∧
    ∀ i ∈ owners op, (owners op).count i = 1 ∧
      if receives op then f.env i = none ∧ i ∉ f.vacant
      else (f.env i = none ∧ f.vacant.count i = 1) ∨
        (∃ s, liveSlot f i = .ok s ∧ i ∉ f.vacant) := by
  obtain ⟨valid,requirements⟩ := entrance h next before kind
  have realSlot (i s : Nat) (env : f.env i = some s) : liveSlot f i = .ok s := by
    simp [liveSlot,env,valid.live env]; rfl
  refine ⟨realSlot,?_⟩
  intro i name
  obtain ⟨one,balanced⟩ := requirements i name
  refine ⟨one,?_⟩
  split <;> rename_i decision <;> simp [decision] at balanced
  · exact count_zero balanced
  rcases count_one balanced with ⟨bound,active⟩ | vac
  · obtain ⟨s,env⟩ := Option.isSome_iff_exists.mp bound
    exact .inr ⟨s,realSlot i s env,active⟩
  · exact .inl vac

end Accord.Run.AggregateSafety
