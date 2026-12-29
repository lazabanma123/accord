import SHITalgebra.Core.Control.Loop

/-! 一个 while 中有一个二臂分支。条件和分支的布尔选择任意。
进入分支前的局部名由循环体持有，分支局部名先清理。 -/
namespace SHITalgebra.Owner

namespace Jump

inductive Flow where
  | fallthrough
  | continueLoop
  | breakLoop
  deriving DecidableEq, Repr

structure Arm where
  code : List Instr
  flow : Flow

structure Loop where
  test : List Instr
  before : List Instr
  arms : Bool → Arm
  after : List Instr

-- 只拼接这条路径实际抵达的指令。退出内层后，正常路径仍可使用外层局部名。
def edge (p : Loop) (env : Env) (b : Bool) : Option (List Instr) := do
  let (mid, _) ← lower env p.before
  let arm := p.arms b
  let inner ← block mid arm.code
  let rest := if arm.flow = .fallthrough then p.after else []
  let outer ← withCleanup env (p.before ++ inner ++ rest) (bindings (p.before ++ rest))
  return outer ++ (if arm.flow = .breakLoop then [] else p.test)

-- 一项选择表示条件为真且走指定臂。空列表表示本次条件为假。
-- 判断点已经完成了首次求值，每次回边都包含下一次条件求值。
def trace (p : Loop) (env : Env) : List Bool → Option (List Instr)
  | [] => some []
  | b :: bs => do
    let step ← edge p env b
    if (p.arms b).flow = .breakLoop then return step
    let rest ← trace p env bs
    return step ++ rest

theorem skip_after {p : Loop} {b : Bool} (jump : (p.arms b).flow ≠ .fallthrough)
    (env : Env) (other : List Instr) :
    edge { p with after := other } env b = edge p env b := by
  simp [edge, jump]

-- break 边本身不再依赖条件。进入循环前的首次条件仍由检查器执行。
theorem break_skips_test {p : Loop} {b : Bool} (stop : (p.arms b).flow = .breakLoop)
    (env : Env) (other : List Instr) :
    edge { p with test := other } env b = edge p env b := by
  simp [edge, stop]

theorem break_stops {p : Loop} {b : Bool} (stop : (p.arms b).flow = .breakLoop)
    (env : Env) (bs : List Bool) :
    trace p env (b :: bs) = edge p env b := by
  simp [trace, stop]

end Jump

namespace Frame
open Jump

variable {aliases : List Alias} {f g : Frame aliases} {p : Loop}

-- H 是条件为假时的出口，也是下一次判断点的契约。两臂分别与空路径比较。
def checkJumps (f : Frame aliases) (p : Loop) : Option (Frame aliases) := do
  let head ← f.advance p.test
  let left ← edge p head.env true
  let right ← edge p head.env false
  let _ ← head.loop? left
  head.loop? right

theorem checkJumps_iff : f.checkJumps p = some g ↔
    f.advance p.test = some g ∧ ∀ b, (edge p g.env b).bind g.advance = some g := by
  constructor
  · intro done
    unfold checkJumps at done
    obtain ⟨head, first, rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r, right, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨step, rfl⟩ := loop_iff.mp b
    refine ⟨first, fun choice => ?_⟩
    cases choice
    · exact Option.bind_eq_some_iff.mpr ⟨r, right, step⟩
    · exact Option.bind_eq_some_iff.mpr ⟨l, left, (loop_iff.mp a).1⟩
  · rintro ⟨first, both⟩
    obtain ⟨l, left, a⟩ := Option.bind_eq_some_iff.mp (both true)
    obtain ⟨r, right, b⟩ := Option.bind_eq_some_iff.mp (both false)
    simp [checkJumps, first, left, right, loop_iff.mpr ⟨a, rfl⟩, loop_iff.mpr ⟨b, rfl⟩]

-- 每一轮可选择不同的臂。break 截断后面的选择，不能再执行下一轮。
theorem trace_checked (checked : f.checkJumps p = some g) (choices : List Bool) :
    ∃ code, trace p g.env choices = some code ∧ g.advance code = some g := by
  induction choices with
  | nil => exact ⟨[], rfl, advance_iff.mpr rfl⟩
  | cons b bs ih =>
    obtain ⟨step, gen, typed⟩ := Option.bind_eq_some_iff.mp ((checkJumps_iff.mp checked).2 b)
    by_cases stop : (p.arms b).flow = .breakLoop
    · exact ⟨step, (break_stops stop _ _).trans gen, typed⟩
    obtain ⟨rest, built, tail⟩ := ih
    refine ⟨step ++ rest, by simp [trace, gen, stop, built], advance_iff.mpr ?_⟩
    rw [eval_append, advance_iff.mp typed]
    exact advance_iff.mp tail

-- 与检查所有有限选择等价。逆向只需分别选一次真臂和假臂。
theorem all_traces_iff : f.checkJumps p = some g ↔
    f.advance p.test = some g ∧
    ∀ choices, (trace p g.env choices).bind g.advance = some g := by
  rw [checkJumps_iff]
  constructor
  · intro checked
    exact ⟨checked.1, fun choices =>
      Option.bind_eq_some_iff.mpr (trace_checked (checkJumps_iff.mpr checked) choices)⟩
  · rintro ⟨first, paths⟩
    refine ⟨first, fun b => ?_⟩
    have single : trace p g.env [b] = edge p g.env b := by
      by_cases stop : (p.arms b).flow = .breakLoop <;> simp [trace, stop]
    rw [← single]
    exact paths [b]

-- 即使一直选择回边，任一已走到的指令前缀也有合法参考执行。
theorem jumps_prefix_sound {h : Heap} {choices : List Bool} {code part : List Instr}
    (wf : NoFuture h) (entry : project h = f.table)
    (checked : f.checkJumps p = some g) (built : trace p g.env choices = some code)
    (pre : part <+: p.test ++ code) :
    ∃ e k, evalWith Heap.step f.env h part = some (e, k) ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨first, paths⟩ := all_traces_iff.mp checked
  have typed := paths choices
  rw [built] at typed
  have full : evalWith Table.step f.env f.table (p.test ++ code) = some (g.env, g.table) := by
    rw [eval_append, advance_iff.mp first]
    exact advance_iff.mp typed
  exact prefix_sound wf entry full pre

-- 从任意匹配入口的堆出发，首次条件、选中的各轮和公共后缀都能执行。
theorem jumps_then_sound {h : Heap} {last : Frame aliases} {tail : List Instr}
    (wf : NoFuture h) (entry : project h = f.table)
    (checked : f.checkJumps p = some g) (after : g.advance tail = some last)
    (choices : List Bool) :
    ∃ code k, trace p g.env choices = some code ∧
      evalWith Heap.step f.env h (p.test ++ (code ++ tail)) = some (last.env, k) ∧
      project k = last.table ∧ NoFuture k := by
  obtain ⟨code, built, typed⟩ := trace_checked checked choices
  have full : evalWith Table.step f.env f.table (p.test ++ (code ++ tail)) =
      some (last.env, last.table) := by
    rw [eval_append, advance_iff.mp (checkJumps_iff.mp checked).1]
    change evalWith Table.step g.env g.table (code ++ tail) = _
    rw [eval_append, advance_iff.mp typed]
    exact advance_iff.mp after
  rw [← entry] at full
  obtain ⟨k, ran, proj, safe⟩ := (sound wf (entry.symm ▸ f.owns) full).2
  exact ⟨code, k, built, ran, proj, safe⟩

end Frame
end SHITalgebra.Owner
