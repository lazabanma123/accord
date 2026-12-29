import SHITalgebra.Derived.L1.L1Spawn
import SHITalgebra.Derived.L1.L1Unwind

/-! 已解析的任务作用域。句柄在独立的名字空间，编号标识一次成功启动。
    每个任务携带一个整槽，失败分支保留原值，成功后由子任务清理或交还父任务。
    采用子任务先执行的资源投影，join 仍保留在调度树中。 -/
namespace SHITalgebra.L1.TaskScope
open Owner Spawn
open E.Capability (Key Code)
open Dispatch (Tag Cases)
open Unwind (Piece)

structure Task where
  job : Job
  shared : Bool := false

-- 共享任务可以读输入和调用已解析的无槽操作。写和再次移交都不在这个片段里。
def readOnly : Stmt → Bool
  | .skip | .read _ | .invoke _ => true
  | .loop _ b | .scope _ _ _ _ b => readOnly b
  | .seq a b | .branch _ a b => readOnly a && readOnly b
  | .write .. | .lend .. => false

def Task.allowed (t : Task) (parent child : List Key) :=
  checkBoth t.job parent child &&
    (!t.shared || (t.job.afterJoin.isSome && readOnly t.job.work))

inductive Script where
  | spawn (handle : Name) (task : Task) (started failed : Script)
  | move (src dst : Name) (rest : Script)
  | peek (handle : Name) (rest : Script)
  | join (handle : Name) (rest : Script)
  | exit (tag : Tag)

structure Entry where
  id : Nat
  task : Task

abbrev Pending := List (Name × Entry)

inductive Action where
  | start (e : Entry)
  | failed (t : Task)
  | peek (e : Entry)
  | wait (e : Entry) (automatic : Bool)

inductive Schedule where
  | done (tag : Tag)
  | step (action : Action) (rest : Schedule)
  | branch (yes no : Schedule)

def drain (ps : Pending) (tag : Tag) : Schedule :=
  ps.foldr (fun b rest => .step (.wait b.2 true) rest) (.done tag)

def take (h : Name) : Pending → Option (Entry × Pending)
  | [] => none
  | (k,e) :: ps => do
    if h = k then return (e,ps)
    let (found,rest) ← take h ps
    return (found,(k,e) :: rest)

def fresh (h : Name) (ps : Pending) := !ps.any (fun b => b.1 == h)

-- 句柄换名不改变隐式等待的逆启动顺序。已解析的各任务使用独立的槽集合，
-- 即便子任务投影中出现了 free，父任务在等待之前也不能复用那个槽。
def rename (h k : Name) (ps : Pending) : Pending :=
  ps.map fun b => (if b.1 = h then k else b.1,b.2)

def slots : Stmt → List Slot
  | .scope _ z _ _ b => z :: slots b
  | .loop _ b | .lend _ _ b => slots b
  | .seq a b | .branch _ a b => slots a ++ slots b
  | _ => []

def Task.slotsUsed (t : Task) :=
  t.job.slot :: (slots t.job.work ++ slots t.job.failed ++ slots (t.job.afterJoin.getD .skip))

def separate (t : Task) (ps : Pending) :=
  ps.all fun b => t.slotsUsed.all fun z => !(b.2.task.slotsUsed.contains z)

-- 成功和失败都检查。失败分支既没有新句柄，也不能消掉先前的义务。
def emit (parent child : List Key) (n : Nat) (ps : Pending) : Script → Option Schedule
  | .exit tag => some (drain ps tag)
  | .spawn h t yes no => do
    guard (fresh h ps && separate t ps && t.allowed parent child)
    let e := Entry.mk n t
    let a ← emit parent child (n+1) ((h,e) :: ps) yes
    let b ← emit parent child n ps no
    return .branch (.step (.start e) a) (.step (.failed t) b)
  | .move h k rest => do
    guard (!fresh h ps && fresh k ps)
    emit parent child n (rename h k ps) rest
  | .peek h rest => do
    let (e,_) ← take h ps
    guard e.task.shared
    return .step (.peek e) (← emit parent child n ps rest)
  | .join h rest => do
    let (e,tail) ← take h ps
    return .step (.wait e false) (← emit parent child n tail rest)

-- 只选择启动结果。调用者不能提供等待名单或指定哪一侧执行清理。
inductive Path : Schedule → List Action → Tag → Prop where
  | done : Path (.done t) [] t
  | step : Path p xs t → Path (.step a p) (a :: xs) t
  | yes : Path p xs t → Path (.branch p q) xs t
  | no : Path q xs t → Path (.branch p q) xs t

def entries (ps : Pending) := ps.map Prod.snd
def starts (xs : List Action) := xs.filterMap fun
  | .start e => some e
  | _ => none
def waits (xs : List Action) := xs.filterMap fun
  | .wait e _ => some e
  | _ => none

variable {ps tail : Pending} {h n : Nat} {e : Entry} {s : Script}
  {parent child : List Key} {p : Schedule} {xs : List Action} {t : Tag}

theorem taken (hit : take h ps = some (e,tail)) :
    (entries ps).Perm (e :: entries tail) := by
  induction ps generalizing tail with
  | nil => simp [take] at hit
  | cons b ps ih =>
    obtain ⟨k,x⟩ := b
    rw [take] at hit
    split at hit
    · cases hit; exact .refl _
    · obtain ⟨⟨_,_⟩,found,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact ((ih found).cons x).trans (.swap ..)

private theorem drained {tag : Tag} (path : Path (drain ps tag) xs t) :
    starts xs = [] ∧ waits xs = entries ps := by
  induction ps generalizing xs with
  | nil => cases path; exact ⟨rfl,rfl⟩
  | cons b ps ih =>
    cases path with
    | step inner =>
      obtain ⟨a,b⟩ := ih inner
      simp [starts,waits,entries] at *
      exact ⟨a,b⟩

-- 置换比较的是完整任务实例。另证编号单调，防止两次启动共用一份义务。
structure Balance (n : Nat) (ps : Pending) (xs : List Action) : Prop where
  perm : (starts xs ++ entries ps).Perm (waits xs)
  bound : ∀ a ∈ starts xs, n ≤ a.id
  unique : ((starts xs).map Entry.id).Nodup

theorem balanced (pass : emit parent child n ps s = some p) (path : Path p xs t) :
    Balance n ps xs := by
  induction s generalizing n ps p xs with
  | exit tag =>
    cases pass
    obtain ⟨a,b⟩ := drained path
    constructor <;> simp [a,b]
  | move h k rest ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨perm,b,u⟩ := ih more path
    have same : entries (rename h k ps) = entries ps := by simp [entries,rename,Function.comp_def]
    exact ⟨same ▸ perm,b,u⟩
  | peek h rest ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases path with
    | step run => obtain ⟨a,b,u⟩ := ih last run; exact ⟨a,b,u⟩
  | join h rest ih =>
    rw [emit] at pass
    obtain ⟨⟨e,tail⟩,hit,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases path with
    | @step _ ys _ _ run =>
      obtain ⟨a,b,u⟩ := ih last run
      have shift := List.perm_middle (a := e) (l₁ := starts ys) (l₂ := entries tail)
      exact ⟨((taken hit).append_left _).trans (shift.trans (a.cons e)),b,u⟩
  | spawn h task yes no ih jh =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases path with
    | no run =>
      cases run with
      | step r => obtain ⟨a,b,u⟩ := jh last r; exact ⟨a,b,u⟩
    | yes run =>
      cases run with
      | @step _ ys _ _ r =>
        obtain ⟨a,b,u⟩ := ih first r
        let job := Entry.mk n task
        have shift := List.perm_middle (a := job) (l₁ := starts ys) (l₂ := entries ps)
        refine ⟨shift.symm.trans a,?_,?_⟩
        · intro z mem
          change z ∈ job :: starts ys at mem
          rcases List.mem_cons.mp mem with rfl | m
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ _) (b _ m)
        · change (n :: (starts ys).map Entry.id).Nodup
          refine List.nodup_cons.mpr ⟨?_,u⟩
          intro hit
          obtain ⟨z,m,eq⟩ := List.mem_map.mp hit
          have := b z m
          omega

theorem exactly_once (pass : emit parent child 0 [] s = some p) (path : Path p xs t) :
    (starts xs).Perm (waits xs) ∧ ((waits xs).map Entry.id).Nodup := by
  obtain ⟨perm,_,u⟩ := balanced pass path
  simp [entries] at perm
  exact ⟨perm,(perm.map Entry.id).nodup_iff.mp u⟩

-- wait 是调度动作，投影到 E 时只留下等待完成后父任务收到的资源操作。
def drop (j : Job) (site : Site) : Piece :=
  let free := Piece.block [.free j.x]
  match j.onDrop with
  | none => free
  | some k => (Piece.stmt (.invoke (mark site k))).seq free

def Action.piece : Action → Piece
  | .start e =>
    let j := e.task.job
    let work := (Piece.block [.create j.x j.slot j.initial]).seq (.stmt (tag .child j.work))
    if j.afterJoin.isSome then work else work.seq (drop j .child)
  | .failed task => .stmt (task.job.path false)
  | .peek e => .stmt (.read e.task.job.x)
  | .wait e _ =>
    let j := e.task.job
    match j.afterJoin with
    | none => .block []
    | some after => (Piece.stmt (tag .parent after)).seq (drop j .parent)

def Schedule.attach (next : Cases Piece) : Schedule → Piece
  | .done t => next.get t
  | .step a rest => a.piece.seq (rest.attach next)
  | .branch l r => (l.attach next).branch (r.attach next)

def stop : Cases Piece := ⟨.block [],.block []⟩

def prepare (parent child : List Key) (s : Script) : Option Schedule := do
  let tree ← emit parent child 0 [] s
  guard (E.Capability.check (grants parent child) (tree.attach stop).code).isSome
  return tree

abbrev Good (host : List Key) (a b : E.State) (q : Piece) :=
  Result.Checked host a b q.code q.plan

-- E 只检查一次作用域。以空表为出口，随后可以接任一已检查的 Ok / Err 后段。
private inductive Simple : Piece → Prop where
  | block : Simple (.block ops)
  | stmt : Simple (.stmt b)
  | releaseAt : Simple (drop j site)
  | seq : Simple a → Simple b → Simple (a.seq b)

private theorem simple (a : Action) : Simple a.piece := by
  cases a with
  | failed | peek => exact .stmt
  | start e =>
    simp only [Action.piece]
    split
    · exact .seq .block .stmt
    · exact .seq (.seq .block .stmt) .releaseAt
  | wait e auto =>
    simp only [Action.piece]
    split
    · exact .block
    · exact .seq .stmt .releaseAt

open E.Capability (within Trace)
variable {host : List Key} {f g : E.State} {u : Piece}

private theorem simple_checked (form : Simple u) (ok : E.Member f u.code.resources g)
    (caps : within u.code host = true) : Good host f g u := by
  induction form generalizing f g with
  | block =>
    obtain ⟨q,hit⟩ := ok
    simp [Piece.block,Code.resources,E.build] at hit
    obtain ⟨_,advance,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact Unwind.block_checked advance
  | stmt =>
    have valid := L1.valid_of_member ok caps
    have run := L1.balanced valid
    obtain ⟨q,hit⟩ := ok
    simp only [Piece.stmt,run,Option.some.injEq,Prod.mk.injEq] at hit
    exact hit.1 ▸ (show Good _ f f _ from ⟨run,E.Capability.within_iff.mp caps⟩)
  | @releaseAt j site =>
    refine ⟨?_,E.Capability.within_iff.mp caps⟩
    obtain ⟨q,hit⟩ := ok
    unfold drop at *
    dsimp only at *
    have noop : f.advance [] = some f := Frame.advance_iff.mpr rfl
    cases key : j.onDrop <;> cases step : f.advance [.free j.x] <;>
      simp [key,Piece.block,Piece.seq,Piece.stmt,lower,layout,Code.resources,E.build,noop,step] at hit ⊢ <;>
      exact hit.1
  | seq _ _ ih jh =>
    obtain ⟨_,l,r⟩ := E.seq_iff.mp ok
    simp only [Piece.seq,within,Code.needs,List.all_append,Bool.and_eq_true] at caps
    exact (ih l caps.1).seq (jh r caps.2)

theorem attach_checked {next : Cases Piece}
    (tailOK : ∀ tag, Good host Frame.start Frame.start (next.get tag))
    (member : E.Member f (p.attach stop).code.resources Frame.start)
    (auth : within (p.attach stop).code host = true) :
    Good host f Frame.start (p.attach next) := by
  induction p generalizing f with
  | done tag =>
    obtain ⟨q,hit⟩ := member
    have eq : f = Frame.start := by
      have noop : f.advance [] = some f := Frame.advance_iff.mpr rfl
      cases tag <;> simp [Schedule.attach,stop,Cases.get,Piece.block,Code.resources,E.build,noop] at hit
        <;> exact hit.1
    exact eq.symm ▸ tailOK tag
  | step a rest ih =>
    obtain ⟨_,l,r⟩ := E.seq_iff.mp member
    simp only [Schedule.attach,Piece.seq,within,Code.needs,List.all_append,Bool.and_eq_true] at auth
    exact (simple_checked (simple a) l auth.1).seq (ih r auth.2)
  | branch l r ih jh =>
    obtain ⟨a,b⟩ := E.branch_iff.mp member
    simp only [Schedule.attach,Piece.branch,within,Code.needs,List.all_append,Bool.and_eq_true] at auth
    exact (ih a auth.1).branch (jh b auth.2)

theorem prepared {next : Cases Piece} (pass : prepare parent child s = some p)
    (tailOK : ∀ tag, Good (grants parent child) Frame.start Frame.start (next.get tag)) :
    emit parent child 0 [] s = some p ∧
    Good (grants parent child) Frame.start Frame.start (p.attach next) := by
  obtain ⟨_,built,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  simp [guard] at guarded
  obtain ⟨ok,auth⟩ := E.Capability.accepts.mp (Option.isSome_iff_ne_none.mpr guarded)
  exact ⟨built,attach_checked tailOK ok auth⟩

-- 逐项核对源契约，包括启动失败路径和生成的清理。wait 通过实例置换继承契约。
def Action.allowed (parent child : List Key) : Action → Bool
  | .start e => e.task.allowed parent child
  | .failed t => t.allowed parent child
  | .peek e => e.task.shared
  | .wait .. => true

-- 顺序也必须正确。单看最终次数相等，无法排除先等待再启动或等待后继续借读。
inductive Protocol (parent child : List Key) : List Entry → List Action → Prop where
  | done : Protocol parent child [] []
  | start {a : Entry} : a.task.allowed parent child = true →
      Protocol parent child (a :: pending) rest →
      Protocol parent child pending (.start a :: rest)
  | failed {job : Task} : job.allowed parent child = true →
      Protocol parent child pending rest → Protocol parent child pending (.failed job :: rest)
  | peek {a : Entry} : a ∈ pending → a.task.shared = true →
      Protocol parent child pending rest → Protocol parent child pending (.peek a :: rest)
  | wait {pending : List Entry} : pending.Perm (a :: remaining) →
      Protocol parent child remaining rest → Protocol parent child pending (.wait a auto :: rest)

theorem protocol (pass : emit parent child n ps s = some p) (path : Path p xs t) :
    Protocol parent child (entries ps) xs := by
  induction s generalizing n ps p xs with
  | exit tag =>
    cases pass
    induction ps generalizing xs with
    | nil => cases path; exact .done
    | cons b ps ih =>
      cases path with
      | step run => exact .wait (.refl _) (ih run)
  | move h k rest ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    simpa [entries,rename,Function.comp_def] using ih more path
  | join h rest ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,hit,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases path with
    | step run => exact .wait (taken hit) (ih last run)
  | peek h rest ih =>
    rw [emit] at pass
    obtain ⟨⟨e,_⟩,hit,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,guarded,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have read : e.task.shared = true := by simpa [guard] using guarded
    cases path with
    | step run => exact .peek ((taken hit).mem_iff.mpr List.mem_cons_self) read (ih last run)
  | spawn h task yes no ih jh =>
    rw [emit] at pass
    obtain ⟨_,guarded,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have allowed : task.allowed parent child = true := by
      simp [guard] at guarded
      exact guarded.2.2
    cases path with
    | yes run =>
      cases run with
      | step r => exact .start allowed (ih first r)
    | no run =>
      cases run with
      | step r => exact .failed allowed (jh last r)

theorem permitted (pass : emit parent child n ps s = some p) (path : Path p xs t) :
    xs.all (Action.allowed parent child) = true := by
  have check {live : List Entry} {as : List Action} (h : Protocol parent child live as) :
      as.all (Action.allowed parent child) = true := by
    induction h <;> simp_all [Action.allowed]
  exact check (protocol pass path)

theorem wait_authority (pass : emit parent child 0 [] s = some p) (path : Path p xs t)
    (hit : e ∈ waits xs) :
    e.task.job.allowed parent child true = true ∧ e.task.job.allowed parent child false = true := by
  have start := (exactly_once pass path).1.mem_iff.mpr hit
  have mem : Action.start e ∈ xs := by
    obtain ⟨a,m,eq⟩ := List.mem_filterMap.mp start
    cases a <;> simp_all
  have ok : e.task.allowed parent child = true := List.all_eq_true.mp (permitted pass path) _ mem
  exact (both_iff _).mp (Bool.and_eq_true _ _ |>.mp ok).1

-- 选定一条调度路径后，等待所在的位置直接决定何时能读回或销毁交回的载荷。
inductive Replay : List Action → List Instr → List Key → Prop where
  | nil : Replay [] [] []
  | cons {a : Action} : Trace a.piece.code a.piece.plan ops keys true →
      Replay rest more req → Replay (a :: rest) (ops ++ more) (keys ++ req)

-- 避免空真。每个由启动结果选出的动作序列都至少有一条抽象资源回放。
private theorem simple_trace (form : Simple u) :
    ∃ ops keys, Trace u.code u.plan ops keys true := by
  induction form with
  | block => exact ⟨_,_,.resource .done⟩
  | @stmt b =>
    obtain ⟨_,_,run⟩ := L1.has_trace b
    exact ⟨_,_,L1.coverage run⟩
  | @releaseAt j site =>
    unfold drop
    cases j.onDrop with
    | none => exact ⟨_,_,.resource .done⟩
    | some => exact ⟨_,_,.next .issued (.resource .done)⟩
  | seq _ _ ih jh =>
    obtain ⟨_,_,l⟩ := ih
    obtain ⟨_,_,r⟩ := jh
    exact ⟨_,_,.next l r⟩

theorem has_replay (actions : List Action) : ∃ ops keys, Replay actions ops keys := by
  induction actions with
  | nil => exact ⟨_,_,.nil⟩
  | cons a rest ih =>
    obtain ⟨_,_,one⟩ := simple_trace (simple a)
    obtain ⟨_,_,more⟩ := ih
    exact ⟨_,_,.cons one more⟩

theorem Path.coverage {next : Cases Piece} {ops ys : List Instr} {keys js : List Key}
    (path : Path p xs t) (run : Replay xs ops keys)
    (tailRun : Trace (next.get t).code (next.get t).plan ys js true) :
    Trace (p.attach next).code (p.attach next).plan (ops ++ ys) (keys ++ js) true := by
  induction path generalizing ops keys with
  | done => cases run; exact tailRun
  | step _ ih =>
    cases run with
    | cons one more =>
      rw [List.append_assoc,List.append_assoc]
      exact .next one (ih more tailRun)
  | yes _ ih => exact .left (ih run tailRun)
  | no _ ih => exact .right (ih run tailRun)

end SHITalgebra.L1.TaskScope
