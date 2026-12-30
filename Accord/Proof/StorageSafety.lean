import Accord.Proof.StorageSafetyBounds
import Accord.Proof.AccessSound
import Accord.Proof.TaskSlots

/-! 受检执行位置的非交接原语。普通值计算保留当前帧的物理资源；
    存储指令另核对操作数、结果和界限。任务表与宿主事件按顺序模拟器处理。 -/
namespace Accord.Run.StorageSafety
open Physical Acceptance

variable {ps : Array Procedure} {d : Nat} {run : Evaluator} {f g : Frame}

/-- 与纯值调用共用同一个物理资源相等关系。计算还保留分配预算与授权。
    只有 gather 会登记返回列。 -/
structure Stable (f g : Frame) (bundle : Option (List (Nat × Ty))) : Prop
    extends Return.Local f g where
  remaining : g.exec.remaining = f.exec.remaining
  grants : g.exec.grants = f.exec.grants
  outputs : g.bundle = bundle

theorem storage_unchanged {op} (ok : storageOp f op = .ok g) :
    Stable f g f.bundle ∧ g.vars = f.vars := by
  simp only [storageOp] at ok
  split at ok
  · repeat' first | contradiction | split at ok
    cases ok
    exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  clear ok
  rw [pop_shape one] at rest
  dsimp only at rest
  split at rest
  all_goals
    repeat' first
    | contradiction
    | (cases rest; exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩)
    | split at rest
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok rest
       clear rest
       first
       | rw [popInt_shape step] at k; dsimp only at k; revert k; intro rest
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro rest)
    | (obtain ⟨_,_,k⟩ := bind_ok rest; cases k
       exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩)

/-- 真实下标和 UTF-8 字节数组来自弹出的操作数。界内结论容许用
    依赖证明的索引重读返回值，不需要假定越界索引的默认值。 -/
def TextRead (f g : Frame) : Prop :=
  ∃ i data tail, f.stack = .scalar i :: .bytes data :: tail ∧ 0 ≤ i ∧
    ∃ valid : i.toNat < data.size, g.stack = .scalar data[i.toNat].toNat :: tail

theorem byte_at (ok : executeOp ps d run f (.text .byteAt) = .ok g) : TextRead f g := by
  simp only [executeOp] at ok
  obtain ⟨⟨i,r⟩,one,rest⟩ := bind_ok ok
  obtain ⟨⟨v,_⟩,two,out⟩ := bind_ok rest
  cases v <;> try contradiction
  dsimp only at out
  split at out
  · rename_i valid
    cases out
    simp at valid
    refine ⟨_,_,_,(int_stack one).trans (congrArg _ (pop_stack two)),valid.1,valid.2,?_⟩
    simp [valid.2]
  contradiction

private theorem applied {sub t n}
    (route : Route ps d sub f (.apply t n)) (ok : step ps d f (.apply t n) = .ok g) :
    Return.Local f g := by
  unfold step at ok
  cases route with
  | basic plain => contradiction
  | refused _ reject => rw [reject] at ok; contradiction
  | partialApp _ _ _ load save =>
    rw [save] at ok
    cases ok
    obtain ⟨_,_,_,split,one,_⟩ := load
    rw [popArgs_shape split] at one
    rw [pop_shape one]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | apply _ _ _ _ called _ handoff =>
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    exact (handoff done g ran res).2

/-- 对 launch 和 host，除了事件记录，只有待处理任务表可以变化。 -/
def Scheduling (f g : Frame) : Prop :=
  g = {f with pending := g.pending, exec.events := g.exec.events} ∧ (Tasks f → Tasks g)

def Started (f g : Frame) (id : Nat) (src : Option Nat) : Prop :=
  Scheduling f g ∧ ∃ key dep,
    f.env id = some key ∧ (f.heap.data key).isSome ∧
    (src.filter fun x => !f.vacant.contains x).mapM (liveSlot f) = .ok dep ∧
    (∀ s, dep = some s → (f.heap.data s).isSome) ∧
    f.pending.lookup key = none ∧ g.pending = (key,dep) :: f.pending

private theorem live_input {src : Option Nat} {dep}
    (read : src.mapM (liveSlot f) = .ok dep) :
    ∀ s, dep = some s → (f.heap.data s).isSome := by
  intro s eq
  subst dep
  cases src with
  | none => cases read
  | some x =>
    unfold Option.mapM at read
    obtain ⟨_,hit,saved⟩ := bind_ok read
    cases saved
    exact (live_ok hit).2

theorem started {id src} (ok : executeOp ps d run f (.launch id src) = .ok g) :
    Started f g id src := by
  simp only [executeOp,bind_pure] at ok
  have jobs := Tasks.start ok
  unfold launch at ok
  obtain ⟨key,found,rest⟩ := bind_ok ok
  obtain ⟨dep,read,last⟩ := bind_ok rest
  split at last
  · contradiction
  rename_i unused
  cases last
  exact ⟨⟨rfl,jobs⟩,key,dep,(live_ok found).1,(live_ok found).2,read,live_input read,
    by cases eq : f.pending.lookup key <;> simp [eq] at unused ⊢,rfl⟩

def Joined (f g : Frame) (id : Nat) : Prop :=
  ∃ key dep, f.env id = some key ∧ (f.heap.data key).isSome ∧
    f.pending.lookup key = some dep ∧ (∀ s, dep = some s → (f.heap.data s).isSome) ∧
    g.pending = f.pending.filter (·.1 != key)

/-- 这里只谈解释器的宿主模型。非活跃析构无需执行宿主，也不改变任何状态。
    实际外部代码的行为不由模型保证。 -/
def Host (f g : Frame) (spec : External) (active : Option Nat) : Prop :=
  Scheduling f g ∧ ∃ grants, f.exec.grants = some grants ∧
    ((active.any (f.vacant.contains ·) ∧ g = f) ∨
      (active.any (f.vacant.contains ·) = false ∧
       (∀ x, active = some x → ∃ s, f.env x = some s ∧ (f.heap.data s).isSome) ∧
       (∀ c ∈ spec.caps, c ∈ grants) ∧ spec.model.isEmpty = false ∧
       (if spec.sync then Joined f g (active.getD 1) else g.pending = f.pending)))

private theorem joined {id} (ok : waitTask f id = .ok g) : Scheduling f g ∧ Joined f g id := by
  have jobs := Tasks.join ok
  simp only [waitTask] at ok
  obtain ⟨k,live,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals
    cases rest
    refine ⟨⟨rfl,jobs⟩,k,_,(live_ok live).1,(live_ok live).2,by assumption,?_,rfl⟩
    intro s eq
    cases eq
    first | assumption | exact (‹∀ k, some s = some k → False› s rfl).elim

theorem host {spec active ms} (valid : Access.Valid ms f)
    (ok : executeOp ps d run f (.host spec active) = .ok g) :
    Host f g spec active := by
  simp only [executeOp] at ok
  split at ok
  · rename_i grants has
    split at ok
    · rename_i skip
      cases ok
      exact ⟨⟨rfl,id⟩,grants,has,.inl ⟨skip,rfl⟩⟩
    rename_i used
    have boundHandle : ∀ x, active = some x → ∃ s, f.env x = some s ∧ (f.heap.data s).isSome := by
      intro x atX
      subst active
      cases name : f.env x with
      | some s => exact ⟨s,rfl,valid.live name⟩
      | none => simp [name] at ok; contradiction
    repeat' first | contradiction | split at ok
    all_goals
      rename_i cap bound sync
      have permit : ∀ c ∈ spec.caps, c ∈ grants := by
        simpa using List.all_eq_true.mp cap
      have enabled := Bool.eq_false_iff.mpr bound
      have triggered := Bool.eq_false_iff.mpr used
      first
      | (cases ok; exact ⟨⟨rfl,id⟩,grants,has,.inr ⟨triggered,boundHandle,permit,enabled,by simp [sync]⟩⟩)
      | (obtain ⟨r,done,last⟩ := bind_ok ok
         cases last
         obtain ⟨⟨eq,jobs⟩,pass⟩ := joined done
         refine ⟨⟨?_,jobs⟩,grants,has,.inr ⟨triggered,boundHandle,permit,enabled,?_⟩⟩
         · rw [eq]
         · rw [ite_eq_left sync]; exact pass)
  contradiction

/-- 每个分支明确列出所证的效果。改变堆的操作和跨帧交接
    仍由相应的专门定理以及共同的权限结论约束。 -/
def Effects (f g : Frame) (op : Op) : Prop :=
  match op with
  | .storage s => (Stable f g f.bundle ∧ g.vars = f.vars) ∧ Bounds f g s
  | .text .byteAt => Stable f g f.bundle ∧ TextRead f g
  | .gather fields => Stable f g (some fields)
  | .host spec active => Host f g spec active
  | .launch id src => Started f g id src
  | .apply .. => Return.Local f g
  | .text .length | .text (.literal _) | .push .. | .get .. | .set .. | .binary .. |
    .floating .. | .convert .. | .function .. | .worker .. | .inactive .. | .port .. |
    .pack .. | .field .. | .drop | .available | .ret => Stable f g f.bundle
  | .invoke .. => op.exactHandoff
  | .seal .. | .openCell .. | .elements .. | .mem .. | .vacant .. |
    .acquire .. | .fresh .. | .duplicate .. => NameBalance.Steps f g (NameBalance.resident op)

theorem effects {ms op sub root} (valid : Access.Valid ms f) (bound : Tracked root f)
    (fit : op.exactHandoff) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : Effects f g op := by
  cases op
  case apply => exact applied route ok
  case host => exact host valid ok
  case launch => exact started ok
  case invoke => exact fit
  case «seal» | openCell | mem | elements | vacant | acquire | fresh | duplicate =>
    exact (bound.local_exact rfl ok).2 fit
  case' text text => cases text
  case' byteAt => refine ⟨?_,byte_at ok⟩
  all_goals simp only [step,executeOp,bind_pure] at ok
  case storage => exact ⟨storage_unchanged ok,bounds valid ok⟩
  all_goals
    repeat' first
    | contradiction
    | (cases ok; exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,one,k⟩ := bind_ok ok
       clear ok
       first
       | rw [popInt_shape one] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape one] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape one] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k
       exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩)

structure Facts (ms : List Passing) (f g : Frame) (op : Op) : Prop where
  valid : Access.Valid ms f
  allowed : Lower.respects ms [] op
  keeps : Access.Keeps ms f g
  effects : Effects f g op

/-- 取任意一次真正执行成功的指令。包括中断前缀和循环的不同访问次数。
    不要求事先假定名字表相同，也不要求直接给出入口权限。 -/
theorem at_site {code : CheckedProcedures} {n p root last pre op post ys a b}
    (h : Access.Verified code (n+1) d p root)
    (path : ExecutionPrefix p.code (pre ++ op :: post))
    (site : Site code.items d (Access.Verified code n (d+1)) root last pre op post ys f g a b) :
    Facts p.modes f g op := by
  obtain ⟨before,keeps,_⟩ := Access.at_site h path site
  exact ⟨before.valid,path.allOps (Access.allowed h.member) _ (by simp),
    keeps,effects before.valid site.left.last site.ports site.route site.ran⟩

end Accord.Run.StorageSafety
