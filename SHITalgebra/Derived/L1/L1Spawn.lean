import SHITalgebra.Derived.L1.L1

/-! 一次 spawn 的资源交接。父任务等到子任务结束才继续，期间无其他并发访问。
    两处授权来自宿主给出的执行契约，编号只在检查时使用。 -/
namespace SHITalgebra.L1.Spawn
open Owner E
open E.Capability (Key Code)

inductive Site where
  | parent | child

def mark : Site → Key → Key
  | .parent, k => 2*k
  | .child, k => 2*k+1

def grants (parent child : List Key) :=
  parent.map (mark .parent) ++ child.map (mark .child)

def localKeys (parent child : List Key) : Site → List Key
  | .parent => parent
  | .child => child

variable {parent child : List Key} {site : Site} {k : Key}

theorem granted : mark site k ∈ grants parent child ↔ k ∈ localKeys parent child site := by
  have eq (a b : Nat) : 2*a = 2*b ↔ a = b := by omega
  have odd (a b : Nat) : 2*a+1 ≠ 2*b := by omega
  have even (a b : Nat) : 2*a ≠ 2*b+1 := by omega
  cases site <;> simp [grants,mark,localKeys,eq,odd,even]

-- 只有宿主请求和隐式清理需要标明执行位置。任务切换没有改变槽位编号。
def tag (site : Site) : Stmt → Stmt
  | .invoke k => .invoke (mark site k)
  | .scope x s n key b => .scope x s n (key.map (mark site)) (tag site b)
  | .lend x y b => .lend x y (tag site b)
  | .seq a b => .seq (tag site a) (tag site b)
  | .branch x a b => .branch x (tag site a) (tag site b)
  | .loop x b => .loop x (tag site b)
  | .skip => .skip
  | .read x => .read x
  | .write x n => .write x n

theorem tag_valid (p : Stmt) (env : Env) (busy : Slot → Bool) :
    valid env busy (grants parent child) (tag site p) =
      valid env busy (localKeys parent child site) p := by
  induction p generalizing env busy with
  | scope x s n key b ih => cases key <;> simp [tag,valid,ih,granted]
  | _ => simp_all [tag,valid,granted]

theorem tag_resources (p : Stmt) :
    (lower (tag site p)).resources = (lower p).resources := by
  induction p with
  | scope x s n key b ih => cases key <;> simp [tag,lower,Code.resources,release,ih]
  | _ => simp_all [tag,lower,Code.resources]

theorem tag_run {p : Stmt} {xs : List Instr} {ks : List Key} (run : Run p xs ks) :
    Run (tag site p) xs (ks.map (mark site)) := by
  induction run with
  | skip => exact .skip
  | read => exact .read
  | write => exact .write
  | invoke => exact .invoke
  | @scope body xs ks x s n key _ ih =>
    cases key <;> simp only [tag,List.map_append] <;> exact .scope ih
  | lend _ ih => exact .lend ih
  | seq _ _ ih jh => simpa [tag] using Run.seq ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | stop => exact .stop
  | again _ _ ih jh => simpa [tag] using Run.again ih jh

-- 单个已初始化的整槽，只有一个任务在使用。成功时可由子任务清理，
-- 或交回父任务执行后续语句。启动失败时原资源留在父任务。
structure Job where
  x : Name
  slot : Slot
  initial : Nat
  onDrop : Option Key
  work : Stmt
  afterJoin : Option Stmt
  failed : Stmt

def Job.path (j : Job) (started : Bool) : Stmt :=
  let wrap := fun site body =>
    Stmt.scope j.x j.slot j.initial (j.onDrop.map (mark site)) body
  if started then
    match j.afterJoin with
    | none => wrap .child (tag .child j.work)
    | some after => wrap .parent (.seq (tag .child j.work) (tag .parent after))
  else wrap .parent (tag .parent j.failed)

-- 源层分别检查两个执行环境。参数已在入口交接，未提供其他外层名字。
def Job.bodyOK (j : Job) (keys : List Key) :=
  valid (put empty j.x (some j.slot)) (put (fun _ => false) j.slot true) keys

def Job.allowed (j : Job) (parent child : List Key) (started : Bool) : Bool :=
  let canDrop := fun (keys : List Key) => j.onDrop.toList.all (keys.contains ·)
  if started then
    j.bodyOK child j.work &&
      match j.afterJoin with
      | none => canDrop child
      | some after => j.bodyOK parent after && canDrop parent
  else j.bodyOK parent j.failed && canDrop parent

theorem path_iff (j : Job) (started : Bool) :
    (Capability.check (grants parent child) (lower (j.path started))).isSome = true ↔
      j.allowed parent child started = true := by
  rw [← accepts_iff]
  cases j with
  | mk x s n key body after failed =>
    cases started <;> cases after <;> cases key <;>
      simp [Job.path,Job.allowed,Job.bodyOK,accepts,valid,tag_valid,localKeys,empty,granted] <;>
      grind

def checkBoth (j : Job) (parent child : List Key) : Bool :=
  let pass := fun started =>
    (Capability.check (grants parent child) (lower (j.path started))).isSome
  pass true && pass false

theorem both_iff (j : Job) : checkBoth j parent child = true ↔
    j.allowed parent child true = true ∧ j.allowed parent child false = true := by
  simp only [checkBoth,Bool.and_eq_true,path_iff]

theorem path_closed {j : Job} {started : Bool} {xs : List Instr} {ks : List Key}
    (ok : checkBoth j parent child = true) (run : Run (j.path started) xs ks) :
    (∀ t i, mark t i ∈ ks → i ∈ localKeys parent child t) ∧
    Owner.ClosedRun xs := by
  have pass : accepts (grants parent child) (j.path started) = true := by
    rw [accepts_iff,path_iff]
    cases started
    · exact ((both_iff j).mp ok).2
    · exact ((both_iff j).mp ok).1
  obtain ⟨auth,clean⟩ := closed pass run
  exact ⟨fun _ _ hit => granted.mp (auth _ hit),clean⟩

end SHITalgebra.L1.Spawn
