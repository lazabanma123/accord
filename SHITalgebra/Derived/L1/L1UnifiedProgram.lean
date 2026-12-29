import SHITalgebra.Derived.L1.L1TaskContracts
import SHITalgebra.Derived.L1.L1ParCancel
import SHITalgebra.Derived.L1.L1ElementFamilies

/-! 闭合程序的共同入口。普通 Body 和各个并发实验仍使用原本的静态检查与
    回放输入。只有闭合边界可串接，未清偿的任务不能带到后段。 -/
namespace SHITalgebra.L1.Unified
open Owner
open Unwind (Piece Handler)
open Dispatch (Cases Tag)
open E.Capability (Key Code Trace)
open TaskScope (Good)
open Spawn (mark grants)

-- 显式调度必须带两臂各自的源路径。不能把一段手写指令冒充合法交错。
structure Rounds where
  prog : ParScope.Program
  a : List ParScope.Block
  b : List ParScope.Block
  x : Aggregate.Value
  y : Aggregate.Value
  left : ParScope.Runs prog.left.body a x
  right : ParScope.Runs prog.right.body b y

inductive Fragment where
  | body (b : Body)
  | annotated (defs : List Metadata.Decl) (source : Fragment)
  | dynamic (defs : List Metadata.Decl) (groups : List Metadata.Family) (body : Body)
  | flow (p : ParFlow.Program) (order : ParFlow.Schedule)
  | loop (p : ParLoop.Program)
  | rounds (p : ParScope.Program)
  | interleave (r : Rounds) (bits : List Bool)
  | transfer (r : Rounds) (port : ParChannel.Port) (ticks : List ParChannel.Tick)
  | pipeline (r : Rounds) (config : ParPipeline.Config) (ticks : List ParChannel.Tick)
  | cancel (r : Rounds) (config : ParPipeline.Config) (order : ParCancel.Schedule)

def Fragment.managed (defs : List Metadata.Decl) (b : Body) : Fragment :=
  .annotated defs (.body b)

-- 只允许对已核准的原始片段附加一次清单，避免重复插入清理请求。
def Fragment.raw (parent : List Key) (hs : Cases Handler) : Fragment → Option Piece
  | .body b => Unified.lower parent hs b
  | .annotated .. | .dynamic .. => none
  | .flow p order => ParFlow.lower parent hs p order
  | .loop p => ParLoop.lower parent hs p
  | .rounds p => ParScope.lower parent hs p
  | .interleave r bits => ParInterleave.lower parent hs r.prog r.left r.right bits
  | .transfer r port ts => ParChannel.lower parent hs r.prog port r.left r.right ts
  | .pipeline r c ts => ParPipeline.lower parent hs r.prog c r.left r.right ts
  | .cancel r c order => ParCancel.lower parent hs r.prog c r.left r.right order

variable {parent child : List Key} {hs : Cases Handler} {u : Fragment} {q : Piece}

def Fragment.base (parent : List Key) (hs : Cases Handler) : Fragment → Option Piece
  | .annotated ds src => (src.raw parent hs).bind (Metadata.attachDecls parent ds)
  | .dynamic ds fs b => do
    guard (Metadata.authorized parent fs b)
    Metadata.attachPolicy parent (.families ds fs) (← Unified.lower parent hs b)
  | src => src.raw parent hs

theorem Fragment.raw_checked (pass : u.raw parent hs = some q) :
    E.Capability.check parent q.code = some q.plan := by
  cases u with
  | body => exact Unified.checked pass
  | annotated | dynamic => contradiction
  | flow => exact ParFlow.checked pass
  | loop => exact ParLoop.checked pass
  | rounds => exact ParScope.checked pass
  | interleave => exact ParInterleave.checked pass
  | transfer => exact ParChannel.checked pass
  | pipeline => exact ParPipeline.checked pass
  | cancel => exact ParCancel.checked pass

theorem Fragment.base_checked (pass : u.base parent hs = some q) :
    E.Capability.check parent q.code = some q.plan := by
  cases u with
  | annotated ds src =>
    obtain ⟨_,_,added⟩ := Option.bind_eq_some_iff.mp pass
    exact (Metadata.attached added).1
  | dynamic ds fs b =>
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,added⟩ := Option.bind_eq_some_iff.mp more
    exact (Metadata.attachedPolicy added).1
  | _ => simp only [Fragment.base] at pass; exact raw_checked pass

def Fragment.lower (parent : List Key) (hs : Cases Handler) (u : Fragment) : Option Piece := do
  let raw ← u.base parent hs
  guard (Metadata.consistent raw)
  return raw

theorem Fragment.admitted (pass : u.lower parent hs = some q) :
    u.base parent hs = some q ∧ Metadata.consistent q := by
  obtain ⟨raw,h,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨h,?_⟩
  unfold guard at gate
  split at gate
  · assumption
  · contradiction

theorem Fragment.checked (pass : u.lower parent hs = some q) :
    E.Capability.check parent q.code = some q.plan :=
  base_checked (admitted pass).1

-- 原入口的宿主请求在父环境中执行。不能直接把父子能力取并集。
def parentCode : Code → Code
  | .resource p => .resource p
  | .request k => .request (mark .parent k)
  | .seq a b => .seq (parentCode a) (parentCode b)
  | .branch a b => .branch (parentCode a) (parentCode b)
  | .loop a => .loop (parentCode a)

theorem parent_resources (c : Code) : (parentCode c).resources = c.resources := by
  induction c <;> simp_all [parentCode,Code.resources]

theorem parent_needs (c : Code) : (parentCode c).needs = c.needs.map (mark .parent) := by
  induction c <;> simp_all [parentCode,Code.needs]

def asParent (p : Piece) : Piece := {p with code := parentCode p.code}

theorem parent_checked (pass : u.lower parent hs = some q) :
    Good (grants parent child) Frame.start Frame.start (asParent q) := by
  obtain ⟨ok,auth⟩ := E.Capability.checked.mp (Fragment.checked pass)
  constructor
  · simpa [asParent,parent_resources] using E.Program.check_iff.mp ok
  · intro k hit
    rw [asParent,parent_needs] at hit
    obtain ⟨key,m,rfl⟩ := List.mem_map.mp hit
    exact Spawn.granted.mpr (auth key m)

variable {c : Code} {plan : E.Plan} {xs ys : List Instr} {ks : List Key} {full : Bool}

theorem parent_trace (run : Trace c plan xs ks full) :
    Trace (parentCode c) plan xs (ks.map (mark .parent)) full := by
  induction run with
  | resource h => exact .resource h
  | pause => exact .pause
  | issued => exact .issued
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | first _ ih => exact .first ih
  | next _ _ ih jh => rw [List.map_append]; exact .next ih jh
  | stop => exact .stop
  | inside _ ih => exact .inside ih
  | again _ _ ih jh => rw [List.map_append]; exact .again ih jh

inductive Program where
  | part (frag : Fragment)
  | seq (first second : Program)
  | jobs (defs : Option (List Metadata.Decl)) (script : TaskScope.Script) (ok err : Program)

def Program.tasks := Program.jobs none
def Program.tasksWith (ds : List Metadata.Decl) := Program.jobs (some ds)

-- 保留等待树。擦掉同步动作后得到的 Piece 只用于资源检查。
inductive Output where
  | part (raw : Piece)
  | seq (first second : Output)
  | tasks (schedule : TaskScope.Schedule) (ok err : Output)

def Output.piece : Output → Piece
  | .part raw => asParent raw
  | .seq a b => a.piece.seq b.piece
  | .tasks tree yes no => tree.attach ⟨yes.piece,no.piece⟩

def Program.lower (parent child : List Key) (hs : Cases Handler) : Program → Option Output
  | .part frag => return .part (← frag.lower parent hs)
  | .seq a b => return .seq (← a.lower parent child hs) (← b.lower parent child hs)
  | .jobs defs script yes no => do
    let tree ← TaskContracts.prepare parent child defs script
    return .tasks tree (← yes.lower parent child hs) (← no.lower parent child hs)

variable {src : Program} {out : Output}

-- 源码与产物逐层对应，附带每个作用域的等待义务和清理授权。
inductive Linked (parent child : List Key) (hs : Cases Handler) : Program → Output → Prop where
  | part {frag : Fragment} {raw : Piece} : frag.lower parent hs = some raw →
      Linked parent child hs (.part frag) (.part raw)
  | seq : Linked parent child hs a x → Linked parent child hs b y →
      Linked parent child hs (.seq a b) (.seq x y)
  | tasks : TaskContracts.prepare parent child defs s = some p →
      Linked parent child hs a x → Linked parent child hs b y →
      Linked parent child hs (.jobs defs s a b) (.tasks p x y)

theorem Program.linked (pass : src.lower parent child hs = some out) :
    Linked parent child hs src out := by
  induction src generalizing out with
  | part u =>
    obtain ⟨_,built,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    exact .part built
  | seq a b ih jh =>
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact .seq (ih first) (jh last)
  | jobs defs s a b ih jh =>
    obtain ⟨_,built,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact .tasks built (ih first) (jh last)

theorem Linked.good (link : Linked parent child hs src out) :
    Good (grants parent child) Frame.start Frame.start out.piece := by
  induction link with
  | part pass => exact parent_checked pass
  | seq _ _ ih jh => exact ih.seq jh
  | @tasks _ s p a x b y pass _ _ ih jh =>
    obtain ⟨_,ready⟩ := TaskContracts.prepared pass
    exact (TaskScope.prepared (next := ⟨x.piece,y.piece⟩) ready
      (by intro tag; cases tag; exact ih; exact jh)).2

theorem Program.checked (pass : src.lower parent child hs = some out) :
    E.Capability.check (grants parent child) out.piece.code = some out.piece.plan := by
  have good := (linked pass).good
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr good.resource,good.grants⟩

theorem Program.accepts_core (pass : src.lower parent child hs = some out) :
    ∃ tree, E.check (grants parent child) (.part (.core out.piece.code.resources)) =
      some (tree,out.piece.plan) :=
  L1.checked_core (checked pass)

theorem Fragment.annotated_ok {ds : List Metadata.Decl}
    (pass : Fragment.lower parent hs (.annotated ds u) = some q) :
    ∃ raw, u.raw parent hs = some raw ∧ Metadata.attachDecls parent ds raw = some q :=
  Option.bind_eq_some_iff.mp (Fragment.admitted pass).1

-- 同一次入口成功，既有 E 的计划，又有每条有限路径的布局检查和清理授权。
theorem Program.annotated {ds : List Metadata.Decl}
    (pass : Program.lower parent child hs (.part (.annotated ds u)) = some out) :
    (∃ tree, E.check (grants parent child) (.part (.core out.piece.code.resources)) =
      some (tree,out.piece.plan)) ∧
    ∃ raw t, u.raw parent hs = some raw ∧
      Metadata.parse raw.bytes raw.code = some t ∧
      ∀ actions, Metadata.Path t actions →
        Metadata.execute (.declared ds) parent [] actions = some [] := by
  refine ⟨accepts_core pass,?_⟩
  obtain ⟨_,frag,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨raw,base,built⟩ := Fragment.annotated_ok frag
  obtain ⟨ok,q,added,code,_⟩ := Metadata.attached built
  obtain ⟨t,_,parsed,_,all⟩ := Metadata.assembled added
  have auth := (E.Capability.checked.mp ok).2
  rw [code] at auth
  exact ⟨raw,t,base,parsed,all parent (fun _ m => auth _ m)⟩

theorem Program.managed {ds : List Metadata.Decl} {body : Body}
    (pass : Program.lower parent child hs (.part (.managed ds body)) = some out) :
    (∃ tree, E.check (grants parent child) (.part (.core out.piece.code.resources)) =
      some (tree,out.piece.plan)) ∧
    ∃ raw t, Unified.lower parent hs body = some raw ∧
      Metadata.parse raw.bytes raw.code = some t ∧
      ∀ actions, Metadata.Path t actions →
        Metadata.execute (.declared ds) parent [] actions = some [] :=
  annotated (u := .body body) pass

theorem Fragment.dynamic_ok {ds : List Metadata.Decl} {fs : List Metadata.Family} {body : Body}
    (pass : Fragment.lower parent hs (.dynamic ds fs body) = some q) :
    Metadata.authorized parent fs body ∧ ∃ raw, Unified.lower parent hs body = some raw ∧
      Metadata.attachPolicy parent (.families ds fs) raw = some q := by
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp (Fragment.admitted pass).1
  refine ⟨?_,Option.bind_eq_some_iff.mp more⟩
  unfold guard at gate
  split at gate <;> first | assumption | contradiction

theorem Program.dynamic {ds : List Metadata.Decl} {fs : List Metadata.Family} {body : Body}
    (pass : Program.lower parent child hs (.part (.dynamic ds fs body)) = some out) :
    (∃ tree, E.check (grants parent child) (.part (.core out.piece.code.resources)) =
      some (tree,out.piece.plan)) ∧
    Metadata.authorized parent fs body.eraseInputs ∧
    ∃ raw t, Unified.lower parent hs body = some raw ∧
      Metadata.parse raw.bytes raw.code = some t ∧
      ∀ actions, Metadata.Path t actions →
        Metadata.execute (.families ds fs) parent [] actions = some [] := by
  refine ⟨accepts_core pass,?_⟩
  obtain ⟨_,frag,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨grant,raw,base,built⟩ := Fragment.dynamic_ok frag
  refine ⟨by rw [Metadata.authorized_static]; exact grant,?_⟩
  obtain ⟨ok,q,added,code,_⟩ := Metadata.attachedPolicy built
  obtain ⟨t,_,parsed,_,all⟩ := Metadata.assembled added
  have auth := (E.Capability.checked.mp ok).2
  rw [code] at auth
  exact ⟨raw,t,base,parsed,all parent (fun _ m => auth _ m)⟩

theorem Program.safe_prefix (pass : src.lower parent child hs = some out)
    (run : Trace out.piece.code out.piece.plan xs ks full) (cut : List.IsPrefix ys xs) :
    (∀ site key, mark site key ∈ ks → key ∈ Spawn.localKeys parent child site) ∧
    Owner.SafeRun ys := by
  obtain ⟨auth,ok⟩ := E.Capability.safe_prefix (checked pass) run cut
  exact ⟨fun _ _ m => Spawn.granted.mp (auth _ m),ok⟩

theorem Program.closed (pass : src.lower parent child hs = some out)
    (run : Trace out.piece.code out.piece.plan xs ks true) :
    (∀ site key, mark site key ∈ ks → key ∈ Spawn.localKeys parent child site) ∧
    Owner.ClosedRun xs := by
  obtain ⟨auth,ok⟩ := E.Capability.closed (checked pass) run
  exact ⟨fun _ _ m => Spawn.granted.mp (auth _ m),ok⟩

-- 每个作用域独立编号。后段复用编号不会抵销前段漏掉的等待。
def Output.Settled (parent child : List Key) : Output → Prop
  | .part _ => True
  | .seq a b => a.Settled parent child ∧ b.Settled parent child
  | .tasks tree yes no =>
      (∀ actions tag, TaskScope.Path tree actions tag →
        TaskScope.Protocol parent child [] actions ∧
        (TaskScope.starts actions).Perm (TaskScope.waits actions) ∧
        ((TaskScope.waits actions).map TaskScope.Entry.id).Nodup ∧
        actions.all (TaskScope.Action.allowed parent child) = true ∧
        ∀ e ∈ TaskScope.waits actions,
          e.task.job.allowed parent child true = true ∧
          e.task.job.allowed parent child false = true) ∧
      yes.Settled parent child ∧ no.Settled parent child

theorem Linked.settled (link : Linked parent child hs src out) :
    out.Settled parent child := by
  induction link with
  | part => trivial
  | seq _ _ ih jh => exact ⟨ih,jh⟩
  | tasks pass _ _ ih jh =>
    refine ⟨?_,ih,jh⟩
    intro actions tag path
    obtain ⟨_,ready⟩ := TaskContracts.prepared pass
    obtain ⟨_,built,more⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨perm,unique⟩ := TaskScope.exactly_once built path
    exact ⟨TaskScope.protocol built path,perm,unique,TaskScope.permitted built path,fun _ m =>
      TaskScope.wait_authority built path m⟩

-- 复用各叶子原有的覆盖定理。任务分支只能接实际选中的出口。
inductive Output.Run : Output → List Instr → List Key → Prop where
  | part {raw : Piece} {ops keys} : Trace raw.code raw.plan ops keys true →
      Run (.part raw) ops (keys.map (mark .parent))
  | seq {a b ops more keys req} : Run a ops keys → Run b more req →
      Run (.seq a b) (ops ++ more) (keys ++ req)
  | tasks {tree actions tag yes no ops keys more req} :
      TaskScope.Path tree actions tag → TaskScope.Replay actions ops keys →
      Run ((⟨yes,no⟩ : Cases Output).get tag) more req →
      Run (.tasks tree yes no) (ops ++ more) (keys ++ req)

theorem Output.run_tasks {tree : TaskScope.Schedule} {actions tag} {yes no : Output}
    (path : TaskScope.Path tree actions tag)
    (tailRun : ((⟨yes,no⟩ : Cases Output).get tag).Run xs ks) :
    ∃ ops keys, TaskScope.Replay actions ops keys ∧
      (Output.tasks tree yes no).Run (ops ++ xs) (keys ++ ks) := by
  obtain ⟨_,_,run⟩ := TaskScope.has_replay actions
  exact ⟨_,_,run,.tasks path run tailRun⟩

theorem Output.Run.trace (run : out.Run xs ks) :
    Trace out.piece.code out.piece.plan xs ks true := by
  induction run with
  | part seen => exact parent_trace seen
  | seq _ _ ih jh => exact .next ih jh
  | @tasks tree actions tag yes no ops keys more req path replay _ ih =>
    apply TaskScope.Path.coverage (next := ⟨yes.piece,no.piece⟩) path replay
    cases tag <;> exact ih

theorem Program.coverage (pass : src.lower parent child hs = some out)
    (run : out.Run xs ks) :
    out.Settled parent child ∧ Trace out.piece.code out.piece.plan xs ks true ∧
    (∀ site key, mark site key ∈ ks → key ∈ Spawn.localKeys parent child site) ∧
    (∀ cut, List.IsPrefix cut xs →
      Owner.SafeRun cut) ∧
    Owner.ClosedRun xs := by
  obtain ⟨auth,done⟩ := closed pass run.trace
  exact ⟨(linked pass).settled,run.trace,auth,fun _ cut => (safe_prefix pass run.trace cut).2,done⟩

-- 任务树上每个调度前缀均保留分离的区域。调度结束后所有保留均已撤销。
theorem Program.tasks_reserved {ds : List Metadata.Decl} {s : TaskScope.Script}
    {yes no : Program}
    (pass : Program.lower parent child hs (.tasksWith ds s yes no) = some out) :
    out.Settled parent child ∧
    ∃ tree l r, out = .tasks tree l r ∧
      ∀ actions tag, TaskScope.Path tree actions tag →
        actions.foldlM (TaskContracts.advance ds) [] = some [] ∧
        (∀ cut, cut <+: actions → ∃ pending,
          cut.foldlM (TaskContracts.advance ds) [] = some pending ∧
          TaskContracts.Separated pending) ∧
        ∀ e ∈ TaskScope.waits actions, ∀ k, e.task.job.onDrop = some k →
          k ∈ parent ∧ (e.task.job.afterJoin = none → k ∈ child) := by
  refine ⟨(linked pass).settled,?_⟩
  obtain ⟨tree,built,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨l,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨r,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,_,prepared,ok⟩ := TaskContracts.valid built
  refine ⟨tree,l,r,rfl,?_⟩
  intro actions tag path
  exact ⟨TaskContracts.released ok path,fun _ cut => TaskContracts.prefix_separated ok path cut,
    fun _ m _ k => TaskContracts.authority prepared path m k⟩

end SHITalgebra.L1.Unified
