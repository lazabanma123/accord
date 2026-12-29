import SHITalgebra.Core.E.Dep
import SHITalgebra.Core.Storage.Creation

/-! 从带来源的创建事件提取一次分支调用的依赖。先收集，再擦除来源并交给 E。
两臂从同一入口扫描，不要求返回槽拥有唯一的静态父槽。 -/
namespace SHITalgebra.E.Dep
open Owner
open Creation (Event Kind)
open Bundle (Links)

structure Arm where
  ops : List Event
  result : Name

def Arm.path (a : Arm) : ScopeStack.Path := .enter (a.ops.map Event.instr) (.give a.result)

structure BranchCall where
  setup : List Event
  excl : List Name
  yes : Arm
  no : Arm
  ret : Name
  tail : List Instr

namespace BranchCall

def program (b : BranchCall) : Program :=
  .seq (.block (b.setup.map Event.instr))
    (.seq (.call .plain b.ret (.branch b.yes.path b.no.path) [] b.excl) (.block b.tail))

-- 普通整槽指令擦除了 provider 名。擦除前必须检查调用者的分配器确实借给了本次调用。
def visible (st : Creation.State) (excl : List Name) : Event → Bool
  | .alloc _ _ _ _ viaName => (st.env viaName).isNone || excl.contains viaName
  | _ => true

def origins (b : BranchCall) : Option (Creation.History × Creation.History) := do
  let start ← Creation.scan {} b.setup
  guard ((b.yes.ops ++ b.no.ops).all (visible start b.excl))
  guard (b.tail.all fun | .create .. => false | _ => true)
  let l ← Creation.scan start b.yes.ops
  let r ← Creation.scan start b.no.ops
  return (l.history,r.history)

def inferEach (b : BranchCall) : Option (Links × Links) := do
  let (l,r) ← b.origins
  return (l.links,r.links)

def infer (b : BranchCall) : Option Links := do
  let (l,r) ← b.inferEach
  return l ++ r

def check (b : BranchCall) : Option Plan := do
  let d ← b.infer
  Dep.check d b.program

-- 对任意分配点，边表包含在该点解析到的分配器槽，而非出口时的同名变量。
def Records (d : Links) (start : Creation.State) (ops : List Event) : Prop :=
  ∀ ⦃pre post : List Event⦄ ⦃x s n kind viaName⦄,
    ops = pre ++ .alloc x s n kind viaName :: post →
    ∃ st parent, Creation.scan start pre = some st ∧ st.env viaName = some parent ∧
      parent ∈ st.history.allocators ∧ (s,parent) ∈ d

variable {b : BranchCall} {d : Links} {q : Plan} {st last : Creation.State} {ops : List Event}

theorem records (pass : Creation.scan st ops = some last)
    (includeAll : ∀ e ∈ last.history.links, e ∈ d) : Records d st ops := by
  intro pre post x s n kind viaName eq
  subst ops
  induction pre generalizing st with
  | nil =>
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨parent,bound,alloc,_,added⟩ := Creation.alloc_origin one
    exact ⟨st,parent,rfl,bound,alloc,includeAll _ (Creation.scan_keeps_edge rest
      (by rw [added]; exact List.mem_cons_self))⟩
  | cons i pre ih =>
    obtain ⟨m,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨u,parent,ran,found,alloc,edge⟩ := ih rest
    exact ⟨u,parent,by simp [Creation.scan,first,ran],found,alloc,edge⟩

def Sources (b : BranchCall) (d : Links) : Prop :=
  ∃ start, Creation.scan {} b.setup = some start ∧ Creation.OK start ∧
    (b.yes.ops ++ b.no.ops).all (visible start b.excl) = true ∧
    Records d {} b.setup ∧ Records d start b.yes.ops ∧ Records d start b.no.ops

def SeparateSources (b : BranchCall) (l r : Links) : Prop :=
  ∃ start, Creation.scan {} b.setup = some start ∧ Creation.OK start ∧
    (b.yes.ops ++ b.no.ops).all (visible start b.excl) = true ∧
    Records l {} b.setup ∧ Records r {} b.setup ∧
    Records l start b.yes.ops ∧ Records r start b.no.ops

theorem inferred_each {left right : Links} (pass : b.inferEach = some (left,right)) :
    SeparateSources b left right := by
  obtain ⟨⟨_,_⟩,origin,out⟩ := Option.bind_eq_some_iff.mp pass
  cases out
  obtain ⟨start,init,more⟩ := Option.bind_eq_some_iff.mp origin
  obtain ⟨_,access,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨l,first,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨r,second,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨start,init,(Creation.scan_sound Creation.start_ok init).1,?_,
    records init ?_,records init ?_,records first (fun _ => id),records second (fun _ => id)⟩
  · simpa [guard] using access
  · rintro ⟨c,p⟩ edge
    exact Creation.scan_keeps_edge first edge
  · rintro ⟨c,p⟩ edge
    exact Creation.scan_keeps_edge second edge

theorem Records.mono {more : Links} (src : Records d st ops)
    (sub : ∀ e ∈ d, e ∈ more) : Records more st ops := by
  intro pre post x s n kind viaName eq
  obtain ⟨u,parent,ran,bound,alloc,edge⟩ := src eq
  exact ⟨u,parent,ran,bound,alloc,sub _ edge⟩

theorem inferred (pass : b.infer = some d) : Sources b d := by
  obtain ⟨⟨l,r⟩,both,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨start,init,good,access,base,_,yes,no⟩ := inferred_each both
  exact ⟨start,init,good,access,base.mono (fun _ => List.mem_append_left _),
    yes.mono (fun _ => List.mem_append_left _),no.mono (fun _ => List.mem_append_right _)⟩

theorem checked (ok : b.check = some q) :
    ∃ d, Sources b d ∧ Dep.check d b.program = some q := by
  obtain ⟨links,pass,valid⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨links,inferred pass,valid⟩

theorem prefix_sound {xs ys : List Instr} {full : Bool} (ok : b.check = some q)
    (seen : Observe q xs full) (pre : ys <+: xs) :
    ∃ d e k, Sources b d ∧ Owner.run ys = some (e,k) ∧ OwnOK e (project k) ∧
      NoFuture k ∧ Bundle.Valid d (project k) := by
  obtain ⟨links,src,pass⟩ := checked ok
  have wf : NoFuture {} := by intro a r gen hit; cases hit
  obtain ⟨e,k,ran,owns,safe,valid⟩ :=
    Dep.prefix_sound (Dep.check_iff.mp pass) wf rfl seen pre
  exact ⟨links,e,k,src,ran,owns,safe,valid⟩

end BranchCall
end SHITalgebra.E.Dep
