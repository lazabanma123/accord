import SHITalgebra.Core.E.DepViews
import SHITalgebra.Core.E.ChannelCleanup

/-! E 的统一入口。外层组合已经闭合的片段。片段内部可以用各自的非空入口和出口。
保留原片段及其检查结果，只有整槽与授权证明使用投影。 -/
namespace SHITalgebra.E
open Owner
open Dep

inductive Segment where
  | core (p : Program)
  | flow (p : Flow.Code)
  | views (p : Flow.Views.Input)
  | parallel (before : Flow.Code) (a b : List Split.Event)
      (schedule : List Storage.SplitCommute.Tagged) (after : Flow.Code)
  | channel {q : Name} (p : Flow.Channel.Input q)
  | scheduled {q : Name} (p : Flow.Channel.Input q) (names : List Name)

inductive Body where
  | plain (p : Program)
  | views (plan : Flow.Views.Plan)

def Body.program : Body → Program
  | .plain p => p
  | .views v => v.owner.program

def prepare : Segment → Option Body
  | .core p => do
      let _ ← E.Program.check p
      return .plain p
  | .flow p => do
      let c ← Flow.Partial.finish p
      return .plain c.program
  | .views p => Body.views <$> Flow.Views.check p
  | .parallel before a b t after => do
      let c ← Flow.Parallel.instantiate before a b t after
      return .plain c.program
  | .channel p => do
      let c ← Flow.Channel.check p
      return .plain c.program
  | @Segment.scheduled q p ns => do
      let (a,_,clean) ← Flow.Channel.Schedule.certify q p.setup p.route ns
      let (b,ops,_) ← Flow.Channel.Schedule.instantiate ns a p.actions
      return .plain (Flow.Channel.Schedule.program p.setup b ops clean).program

theorem prepared {s : Segment} {b : Body} (ok : prepare s = some b) :
    (E.Program.check b.program).isSome = true := by
  cases s <;> rw [prepare] at ok
  · obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨_,pass⟩
  · obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨_,(Flow.checked (Flow.Partial.finished pass).1).1⟩
  · obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Option.isSome_iff_exists.mpr ⟨_,(Flow.Views.checked pass).2.1⟩
  · obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨_,(Flow.Parallel.instantiated pass).2.2⟩
  · obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨_,(Flow.Channel.checked pass).2.1⟩
  · obtain ⟨⟨_,_,_⟩,pass,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_,_⟩,chosen,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨_,(Flow.Channel.Schedule.instantiated pass chosen).1⟩

structure Certificate where
  source : Segment
  body : Body
  valid : prepare source = some body

theorem view_iff {p : Flow.Views.Input} {b : Body} :
    prepare (.views p) = some b ↔ ∃ v, Flow.Views.check p = some v ∧ b = .views v := by
  rw [prepare]
  cases Flow.Views.check p <;> simp [eq_comm]

inductive Tree (α : Type) where
  | part (s : α)
  | request (k : Capability.Key)
  | seq (l r : Tree α)
  | branch (l r : Tree α)
  | loop (body : Tree α)

abbrev Input := Tree Segment
abbrev Output := Tree Certificate

def assemble : Input → Option Output
  | .part s => match h : prepare s with
    | some b => some (.part ⟨s,b,h⟩)
    | none => none
  | .request k => some (.request k)
  | .seq a b => return .seq (← assemble a) (← assemble b)
  | .branch a b => return .branch (← assemble a) (← assemble b)
  | .loop a => Tree.loop <$> assemble a

def projection : Output → Capability.Code
  | .part c => .resource c.body.program
  | .request k => .request k
  | .seq a b => .seq (projection a) (projection b)
  | .branch a b => .branch (projection a) (projection b)
  | .loop a => .loop (projection a)

theorem composed (c : Output) : (E.Program.check (projection c).resources).isSome = true := by
  induction c with
  | part cert => exact prepared cert.valid
  | request => rfl
  | seq _ _ ih jh => exact Program.closed_seq ih jh
  | branch _ _ ih jh => exact Program.closed_branch.mpr ⟨ih,jh⟩
  | loop _ ih => exact Program.closed_loop.mpr ih

-- 从输出恢复输入，防止漏掉分支、区间块或请求。
def source : Output → Input
  | .part c => .part c.source
  | .request k => .request k
  | .seq a b => .seq (source a) (source b)
  | .branch a b => .branch (source a) (source b)
  | .loop a => .loop (source a)

variable {p : Input} {c : Output} {host ks : List Capability.Key} {q : Plan}
  {xs ys : List Instr} {full : Bool}

theorem retained (ok : assemble p = some c) : source c = p := by
  induction p generalizing c with
  | part s =>
    rw [assemble] at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | request => cases ok; rfl
  | seq _ _ ih jh | branch _ _ ih jh =>
    rw [assemble] at ok
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [source,ih left,jh right]
  | loop _ ih =>
    obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [source,ih body]

def check (host : List Capability.Key) (p : Input) : Option (Output × Plan) := do
  let c ← assemble p
  let q ← Capability.check host (projection c)
  return (c,q)

theorem checked : check host p = some (c,q) ↔
    assemble p = some c ∧ Capability.check host (projection c) = some q := by
  simp [check,Option.bind_eq_some_iff]

-- 单独一个 core 片段没有能力请求。包装后保留完整计划。
theorem core_iff {program : Program} :
    (∃ out, check host (.part (.core program)) = some (out,q)) ↔ program.check = some q := by
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨made,cap⟩ := checked.mp ok
    rw [assemble] at made
    split at made
    · rename_i pass
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp pass
      cases eq
      cases made
      exact (Capability.checked.mp cap).1
    · contradiction
  · intro pass
    let cert : Certificate := ⟨.core program,.plain program,by simp [prepare,pass]⟩
    refine ⟨.part cert,checked.mpr ⟨?_,Capability.checked.mpr ⟨pass,?_⟩⟩⟩
    · have ready : prepare (.core program) = some (.plain program) := cert.valid
      rw [assemble]
      split <;> rename_i eq <;> rw [ready] at eq
      · cases eq; rfl
      · contradiction
    · simp [projection,Capability.Code.needs]

theorem block_iff :
    (∃ out, check host (.part (.core (.block xs))) = some (out,.block xs)) ↔
      ∃ h, Owner.run xs = some (empty,h) := by
  rw [core_iff,Program.block_iff,Owner.closedRun_iff]

-- 一旦各个片段通过，外层组合唯一剩下的条件就是宿主授权。
theorem accepts (ok : assemble p = some c) :
    (check host p).isSome = true ↔ ∀ k ∈ (projection c).needs, k ∈ host := by
  have eq : (check host p).isSome = (Capability.check host (projection c)).isSome := by
    rw [check,ok]
    change (Option.bind (Capability.check host (projection c)) _).isSome = _
    cases Capability.check host (projection c) <;> rfl
  rw [eq,Capability.accepts,Capability.within_iff,and_iff_right (E.Program.closed_iff.mp (composed c))]

theorem coverage (ok : check host p = some (c,q)) :
    Observe q xs full ↔ ∃ keys, Capability.Trace (projection c) q xs keys full :=
  Capability.coverage (checked.mp ok).2

theorem safe_prefix (ok : check host p = some (c,q))
    (seen : Capability.Trace (projection c) q xs ks full) (pre : ys <+: xs) :
    (∀ k ∈ ks, k ∈ host) ∧ Owner.SafeRun ys :=
  Capability.safe_prefix (checked.mp ok).2 seen pre

theorem closed (ok : check host p = some (c,q))
    (seen : Capability.Trace (projection c) q xs ks true) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.ClosedRun xs :=
  Capability.closed (checked.mp ok).2 seen

end SHITalgebra.E
