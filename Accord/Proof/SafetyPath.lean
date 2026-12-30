import Accord.Proof.SafetyFailure
import Accord.Proof.SafetyHistory

/-! 一个过程的一次实际执行按出现次序切分。前面的回放终点就是
    当前指令的回放起点，所有位置使用同一组具体原语动作。 -/
namespace Accord.Run.Safety
open Acceptance Entry

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op} {err : String}
open SHITalgebra Projection NameBalance
variable {ops pre post : List Op} {last : Frame} {ys : List Owner.Instr} {a b : Replay.Cursor}

private theorem startTracked (h : FrameOK program.code d p root) : Tracked root root := by
  have source := h.verified.entry.1
  rw [Origin.Verified] at source
  exact source.2.1

theorem History.walk (history : History program.code.items d (Before program.code.items d p.code root) f ops g)
    (entered : Entered program trace fuel limit d p root) (start : Tracked root f) :
    Walk program.code.items d (Access.Verified program.code (128-d) (d+1)) root f ops g := by
  have h := entered.checked
  induction history with
  | nil => exact .nil start
  | clock clk _ ih => exact .clock start clk (ih (start.clock clk))
  | test cond _ ih => exact .test start cond (ih (start.test cond))
  | one here ok _ ih =>
    obtain ⟨_,_,_,_,_,replayed⟩ := entered.replay here
    exact .one start (Before.route h.verified h.depth here) ok
      (ih (replayed.succeeded _ ok).2.1.tracked)

structure Position (code : CheckedProcedures) (d : Nat) (p : Procedure) (root last : Frame)
    (pre : List Op) (op : Op) (post : List Op) (ys : List Owner.Instr)
    (f g : Frame) (a b : Replay.Cursor) : Prop where
  here : Before code.items d p.code root op f
  safe : AtStep code d p root op f
  site : Site code.items d (Access.Verified code (128-d) (d+1)) root last pre op post ys f g a b
  before : AggregateSafety.State p root pre f a
  after : AggregateSafety.State p root (pre ++ [op]) g b
  storage : StorageSafety.Facts p.modes f g op
  aggregate : AggregateSafety.Relevant op → AggregateSafety.Certificate p root pre op f g a b

/-- 任意一次出现。执行的两段保留时钟与控制跳转，E 的两段保留端口交接。 -/
theorem Entered.position (entered : Entered program trace fuel limit d p root)
    (path : ExecutionPrefix p.code ops)
    (history : History program.code.items d (Before program.code.items d p.code root) root ops last)
    {z : Replay.Cursor} (ran : Replay.run {} (ops.flatMap Op.effects) = some (z,ys))
    (safe : ∀ zs, zs <+: ys → Owner.SafeRun zs) (eq : ops = pre ++ op :: post) :
    ∃ f g a b, Position program.code d p root last pre op post ys f g a b := by
  obtain ⟨f,g,before,here,ok,after⟩ := history.split eq
  have h := entered.checked
  have localStep := entered.at_step here
  have left := before.walk entered (startTracked h)
  obtain ⟨_,_,_,_,_,proof⟩ := localStep.replay
  have right := after.walk entered (proof.succeeded _ ok).2.1.tracked
  rw [eq] at path
  have check := h.verified.entry.1.prepared
  have fit := CheckedProcedures.handoff_prefix h.verified.member path
  have route := Before.route h.verified h.depth here
  rw [eq,← List.singleton_append,← List.append_assoc,List.flatMap_append] at ran
  obtain ⟨b,us,prefixRun,le⟩ := Replay.run_prefix ran (List.prefix_append _ _)
  have walked := left.append (.one left.last route ok (.nil right.first))
  have more : ExecutionPrefix p.code ((pre ++ [op]) ++ post) := by simpa
  have count := occupancy walked
    (fun i m => CheckedProcedures.handoff_prefix h.verified.member more i (List.mem_append_left _ m))
    prefixRun ((check.ready more).front rfl)
  rw [List.flatMap_append,List.flatMap_singleton] at prefixRun
  obtain ⟨a,front,part,beg,one,rfl⟩ := Replay.cut prefixRun
  have site : Site program.code.items d (Access.Verified program.code (128-d) (d+1))
      root last pre op post ys f g a b :=
    ⟨left,route,ok,right,localStep.exactPorts,front,part,beg,one,Replay.same_ops one,
      le,safe _ ((List.prefix_append _ _).trans le),safe _ le⟩
  obtain ⟨init,kept,_⟩ := Access.at_site h.verified path site
  refine ⟨f,g,a,b,here,localStep,site,⟨left.last,init.valid,?_⟩,
    ⟨right.first,kept.valid,count⟩,StorageSafety.at_site h.verified path site,
    AggregateSafety.at_site h.verified path site⟩
  exact occupancy left (fun i m => fit i (List.mem_append_left _ m)) beg ((check.ready path).front rfl)

theorem History.keeps (history : History program.code.items d (Before program.code.items d p.code root) f ops g)
    (entered : Entered program trace fuel limit d p root) (start : Access.Valid p.modes f) :
    Access.Keeps p.modes f g := by
  induction history with
  | nil => exact start.same rfl rfl rfl rfl
  | clock clk _ ih => exact (start.clock clk).trans (ih (start.clock clk).valid)
  | test test _ ih => exact (start.test test).trans (ih (start.test test).valid)
  | one here ran _ ih =>
    obtain ⟨_,_,_,_,_,restore⟩ := Before.verified_site entered.checked.verified here
    exact (restore ran).trans (ih (restore ran).valid)

/-- 一个见证涵盖整条正常路径或中断前缀。即使没有执行过任何实指令，
    也有最后一帧的物理状态、共享保护与资源计数。 -/
structure Matched (code : CheckedProcedures) (d : Nat) (p : Procedure) (root last : Frame)
    (ops : List Op) (ys : List Owner.Instr) (z : Replay.Cursor) : Prop where
  history : History code.items d (Before code.items d p.code root) root ops last
  path : ExecutionPrefix p.code ops
  replay : Replay.run {} (ops.flatMap Op.effects) = some (z,ys)
  shape : ys.map Replay.eraseHint = (ops.flatMap Op.effects).map Replay.eraseHint
  safe : ∀ zs, zs <+: ys → Owner.SafeRun zs
  state : AggregateSafety.State p root ops last z
  keeps : Access.Keeps p.modes root last
  locate : ∀ pre op post, ops = pre ++ op :: post →
    ∃ f g a b, Position code d p root last pre op post ys f g a b

theorem Entered.matched (entered : Entered program trace fuel limit d p root)
    (path : ExecutionPrefix p.code ops)
    (history : History program.code.items d (Before program.code.items d p.code root) root ops last)
    {z : Replay.Cursor} (ran : Replay.run {} (ops.flatMap Op.effects) = some (z,ys))
    (safe : ∀ zs, zs <+: ys → Owner.SafeRun zs) :
    Matched program.code d p root last ops ys z := by
  have h := entered.checked
  have walk := history.walk entered (startTracked h)
  have keep := history.keeps entered h.verified.entry.2.1
  have ready := h.verified.entry.1.prepared.ready path
  exact ⟨history,path,ran,Replay.same_ops ran,safe,⟨walk.last,keep.valid,
      occupancy walk (CheckedProcedures.handoff_prefix h.verified.member path) ran ready⟩,
    keep,fun _ _ _ eq => entered.position path history ran safe eq⟩

/-- 将真实驱动器的运行结果与同一次回放绑在一起。 -/
def Observed (code : CheckedProcedures) (d : Nat) (p : Procedure) (root : Frame) :
    Check Frame → Prop
  | .ok done =>
    ∃ last ops ys z, Drive.Trace tick popCond (step code.items d) p.code root last ops done.exit ∧
      done = {last with exit := done.exit} ∧ Matched code d p root last ops ys z ∧ Owner.ClosedRun ys
  | .error err =>
    ∃ last ops ys z, Drive.Failure tick popCond (step code.items d) true root.exec.fuel p.code root ops err ∧
      Matched code d p root last ops ys z ∧
      History.Cut code.items d (Before code.items d p.code root) last err

theorem Entered.observed (entered : Entered program trace fuel limit d p root) :
    Observed program.code d p root (executeCode program.code.items d p.code root) := by
  have h := entered.checked
  cases e : executeCode program.code.items d p.code root with
  | ok done =>
    obtain ⟨last,ops,z,ys,_,eq,t,path,replay,_,_,closed,safe⟩ :=
      executeCode_safe (code := program.code) h.verified.member e
    exact ⟨last,ops,ys,z,t,eq,entered.matched path.asPrefix (.trace t) replay safe,closed⟩
  | error err =>
    obtain ⟨ops,z,ys,cut,_,path,replay,_,_,safe⟩ :=
      executeCode_error_safe (code := program.code) h.verified.member h.depth e
    obtain ⟨last,w,stop⟩ := History.failure cut
    exact ⟨last,ops,ys,z,cut,entered.matched path w replay safe,stop⟩

end Accord.Run.Safety
