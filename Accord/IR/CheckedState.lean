import Std.Data.HashSet.Lemmas
import SHITalgebra.Derived.L1.L1Unwind

/-! 降解器只从空表出发，通过创建事件和作用域清理推进。
    证明字段在执行时擦除，堆见证只用于复用已有的清理定理。 -/
namespace Accord
open SHITalgebra
open Owner.Creation

structure CheckedState extends State where
  valid : OK toState
  realized : ∃ h, NoFuture h ∧ project h = toState.table

namespace CheckedState

def start : CheckedState :=
  ⟨{}, start_ok, ⟨{}, (by intro a s g found; cases found), rfl⟩⟩

private theorem afterStep (st : CheckedState) {ev : Event} {out : State}
    (pass : step st.toState ev = some out) :
    ∃ h, NoFuture h ∧ project h = out.table := by
  obtain ⟨h,wf,proj⟩ := st.realized
  have accepted := (step_sound st.valid pass).2
  have owns := st.valid.owns
  rw [← proj] at accepted owns
  obtain ⟨_,k,_,eq,safe⟩ := Owner.sound wf owns accepted
  exact ⟨k,safe,eq⟩

def advance (st : CheckedState) (ev : Event) : Option CheckedState :=
  match pass : step st.toState ev with
  | none => none
  | some out => some ⟨out, (step_sound st.valid pass).1, afterStep st pass⟩

private theorem afterExit (st : CheckedState) {ids : List Owner.Name} {out : State}
    {ops : List Owner.Instr} (pass : L1.Unwind.unwind st.toState ids [] = some (out,ops)) :
    OK out ∧ ∃ h, NoFuture h ∧ project h = out.table := by
  obtain ⟨h,wf,proj⟩ := st.realized
  obtain ⟨valid,k,_,eq,safe,_⟩ := L1.Unwind.delivered st.valid wf proj pass
  exact ⟨valid,k,safe,eq⟩

open SHITalgebra.Owner SHITalgebra.Owner.Bundle

-- 解释器在出口前已处理返回值。这里仅处理没有待移交字段的清理。
def exitPlan (st : CheckedState) (ids : List Owner.Name) : Option (State × List Instr) :=
  L1.Unwind.unwind st.toState ids []

def exitKnown (st : CheckedState) (ids : List Owner.Name) : Option (State × List Instr) := do
  let order := owners st.env ids st.history.created.reverse
  if Aggregate.covers st.toState ids (ResultExit.layout st.toState ids) ∧
      (∀ x ∈ ids, st.env x = none ∨ x ∈ order) then
    let code := cleanup st.env order
    let (env,ops) ← lower st.env code
    -- 入口的有效性由 st.valid 保证，出口仍须按原有依赖检查父槽。
    let t ← execute Table.step st.table ops
    if Bundle.valid st.history.links t then
      return (⟨env,t,st.history.retain t⟩, code)
    else none
  else none

@[csimp] theorem exitPlan_eq_known : @exitPlan = @exitKnown := by
  funext st ids
  have good := (valid_iff _ _).mpr st.valid.recorded.valid
  simp [exitPlan, L1.Unwind.unwind, ResultExit.emit, ResultExit.Branch.locals,
    scan, lower, bindings, Aggregate.close, Deferred.unpack_visible, finish, generate,
    st.valid.recorded.once, st.valid.recorded.age, good, moveAll, moves, exitKnown]
  split
  · rename_i covered
    split
    · rename_i found
      rw [ite_eq_left ⟨covered,found⟩]
      cases lower st.env (cleanup st.env (owners st.env ids st.history.created.reverse)) with
      | none => rfl
      | some p =>
        simp only [Option.bind_some]
        cases run : execute Table.step st.table p.2 with
        | none => rfl
        | some t =>
          simp only [Option.bind_some]
          split <;> simp [run]
    · rename_i missing
      simp [missing]
  · rename_i missing
    simp [missing]

def unwind (st : CheckedState) (ids : List Owner.Name) : Option (CheckedState × List Owner.Instr) :=
  match pass : exitPlan st ids with
  | none => none
  | some (out,ops) => some (⟨out, (afterExit st pass).1, (afterExit st pass).2⟩, ops)

-- 最小空槽。记录中有 n 个活槽，前 n 个都占用时就选择 n。
def freeSlot (st : CheckedState) : Slot :=
  let n := st.history.created.length
  ((List.range n).find? fun s => !st.table.live s).getD n

def indexedSlot (st : CheckedState) : Slot :=
  let xs := st.history.created
  let n := xs.length
  let slots := List.range n
  -- 顺序创建且未留下空洞时，直接取末尾。乱序或有空洞时再建集合。
  if xs == slots then n else
    let used := Std.HashSet.ofList xs
    (slots.find? fun s => !used.contains s).getD n

@[csimp] theorem freeSlot_eq_indexed : @freeSlot = @indexedSlot := by
  funext st
  have same : (Std.HashSet.ofList st.history.created).contains = st.table.live := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList, List.contains_iff_mem,
      st.valid.recorded.cover]
  simp only [indexedSlot, freeSlot, same]
  split
  · rename_i dense
    have full : (List.range st.history.created.length).find? (fun s => !st.table.live s) = none := by
      apply List.find?_eq_none.mpr
      intro s mem
      rw [← beq_iff_eq.mp dense] at mem
      simp [(st.valid.recorded.cover s).mp mem]
    rw [full]
    rfl
  · rfl

end CheckedState
end Accord
