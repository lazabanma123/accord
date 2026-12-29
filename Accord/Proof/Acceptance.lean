import Accord.Interpreter

/-! 从真实解释器的成功结果中提取实际过程、控制流路径和 E 见证。
    每个过程独立观察。调用指令记录交接，子调用的指令不会拼进本帧的投影。 -/
namespace Accord.Acceptance
open SHITalgebra Projection

private theorem bindOk {α β : Type} {m : Check α} {f : α → Check β} {v}
    (hit : (m >>= f) = .ok v) : ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m with
  | error => contradiction
  | ok x => exact ⟨x,rfl,hit⟩

/-- 与执行器相同的单步函数。子过程从下一层调用深度进入。 -/
def step (ps : Array Procedure) (depth : Nat) :=
  Run.executeOp ps depth (Run.executeCode ps (depth+1))

/-- 最终帧与驱动结果只差出口字段。路径按实际条件选择，回放只允许重选创建槽。 -/
def Certified (ps : Array Procedure) (depth : Nat) (p : Procedure) (s t : Run.Frame) : Prop :=
  ∃ last ops d ys,
    Drive.run Run.tick Run.popCond (step ps depth) s.exec.fuel p.code s = .ok (last,t.exit) ∧
    t = {last with exit := t.exit} ∧
    Drive.Trace Run.tick Run.popCond (step ps depth) p.code s last ops t.exit ∧
    ExecutionPath p.code ops t.exit ∧
    Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
    ys.map Replay.eraseHint = (ops.flatMap Op.effects).map Replay.eraseHint ∧
    (E.check [] (.part (.core (.block ys)))).isSome = true ∧
    Owner.ClosedRun ys ∧ ∀ zs, zs <+: ys → Owner.SafeRun zs

/-- 对所有通过最终投影检查的过程成立，无须额外假定入口、路径或回放成功。 -/
theorem executeCode_safe {code : CheckedProcedures} {p depth s t}
    (member : p ∈ code.items)
    (ran : Run.executeCode code.items depth p.code s = .ok t) :
    Certified code.items depth p s t := by
  unfold Run.executeCode at ran
  cases budget : 129 - depth with
  | zero => rw [budget,Run.executeBudget] at ran; contradiction
  | succ n =>
    rw [budget,Run.executeBudget] at ran
    have next : n = 129 - (depth+1) := by omega
    rw [next] at ran
    change Run.executeFrame (step code.items depth) p.code s = .ok t at ran
    unfold Run.executeFrame at ran
    obtain ⟨⟨last,out⟩,hit,eq⟩ := bindOk ran
    cases eq
    obtain ⟨ops,trace,path⟩ := Drive.sound hit
    obtain ⟨d,ys,replay,pass⟩ := Replay.checked_any (code.projected p member) path.project
    exact ⟨last,ops,d,ys,hit,rfl,trace,path,replay,Replay.same_ops replay,
      core_checked (by rw [pass]; rfl),E.Program.closed pass .done,
      fun _ => E.Program.safe_prefix pass .done⟩

def initial (traceEvents : Bool) (fuel : Nat) (heapLimit : Option Nat) (grants : List String) :
    Run.Frame :=
  {exec := ⟨heapLimit,fuel,if traceEvents then some #[] else none,some grants,{},none⟩}

/-- 保存实际 main 的选择、初始预算、最终整数与事件，以及入口额外检查的两个退出条件。 -/
def Entry (code : CheckedProcedures) (traceEvents : Bool) (fuel : Nat)
    (heapLimit : Option Nat) (grants : List String) (out : Output) : Prop :=
  ∃ p f,
    code.items.find? (·.name == "main") = some p ∧ p ∈ code.items ∧ p.name = "main" ∧
    Run.executeCode code.items 1 p.code (initial traceEvents fuel heapLimit grants) = .ok f ∧
    f.exit = some .returned ∧ Run.finish f = .ok (.scalar out.value) ∧
    f.exec.events.getD #[] = out.events ∧ f.exec.pool.entries.isEmpty = true ∧
    f.exec.remaining = heapLimit ∧
    Certified code.items 1 p (initial traceEvents fuel heapLimit grants) f

private theorem finished {f : Run.Frame} {v} (ok : Run.finish f = .ok v) :
    f.exit = some .returned := by
  unfold Run.finish at ok
  cases e : f.exit with
  | none => rw [e] at ok; contradiction
  | some d =>
    rw [e] at ok
    cases d <;> first | rfl | contradiction

theorem interpret_safe {code : CheckedProcedures} {traceEvents fuel heapLimit grants out}
    (ran : interpret code.items traceEvents fuel heapLimit grants = .ok out) :
    Entry code traceEvents fuel heapLimit grants out := by
  unfold interpret at ran
  obtain ⟨_,_,rest⟩ := bindOk ran
  cases found : code.items.find? (·.name == "main") with
  | none => rw [found] at rest; contradiction
  | some p =>
    rw [found] at rest
    obtain ⟨f,executed,tail⟩ := bindOk rest
    obtain ⟨v,pass,last⟩ := bindOk tail
    cases v with
    | closure | record | fixedArray => contradiction
    | scalar value =>
      dsimp only at last
      split at last
      · rename_i empty
        split at last
        · contradiction
        · rename_i restored
          cases last
          have member := Array.mem_of_find?_eq_some found
          have named := Array.find?_some found
          exact ⟨p,f,found,member,eq_of_beq named,executed,
            finished pass,pass,rfl,empty,by simpa using restored,
            executeCode_safe (code := code) member executed⟩
      · contradiction

theorem run_safe {program : Executable} {traceEvents fuel heapLimit out}
    (ran : program.run traceEvents fuel heapLimit = .ok out) :
    Entry program.code traceEvents fuel heapLimit program.grants out :=
  interpret_safe (code := program.code) ran

private theorem granted {src target limits grants program}
    (ok : checkProgram src target limits grants = .ok program) : program.grants = grants := by
  unfold checkProgram at ok
  obtain ⟨_,_,compiled⟩ := bindOk ok
  obtain ⟨⟨_,_⟩,_,checked⟩ := bindOk compiled
  obtain ⟨p,_,result⟩ := bindOk checked
  cases result
  exact p.property

/-- 从源码入口的一次成功执行得到见证。入口和投影均来自这次 checkProgram 的同一份产物。 -/
theorem runSource_safe {src traceEvents fuel heapLimit target limits grants out}
    (ran : runSource src traceEvents fuel heapLimit target limits grants = .ok out) :
    ∃ program,
      checkProgram src target limits grants = .ok program ∧
      program.grants = grants ∧ Boundary.authorize program.code.items grants = .ok () ∧
      program.run traceEvents fuel heapLimit = .ok out ∧
      interpret program.code.items traceEvents fuel heapLimit grants = .ok out ∧
      Entry program.code traceEvents fuel heapLimit grants out := by
  unfold runSource at ran
  obtain ⟨program,checked,hit⟩ := bindOk ran
  have same := granted checked
  refine ⟨program,checked,same,?_,hit,?_,?_⟩
  · rw [← same]; exact program.authorized
  · rw [← same]; exact hit
  · rw [← same]; exact run_safe (program := program) hit

end Accord.Acceptance
