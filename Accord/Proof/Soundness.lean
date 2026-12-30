import Accord.Proof.QuotaSound
import Accord.Proof.SafetyCalls

/-! L1 资源可靠性。入口是经过整表复核的 Executable，语义为有限预算下的
    参考解释器。对每一个到达的调用帧同时覆盖正常出口与失败前缀。 -/
namespace Accord.Run.Safety
open Acceptance Entry

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op} {err : String}

structure FrameSafe (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat)
    (d : Nat) (p : Procedure) (root : Frame) : Prop where
  checked : FrameOK program.code d p root
  observed : Observed program.code d p root (executeCode program.code.items d p.code root)
  conserves : ∀ ⦃f ops g⦄,
    History program.code.items d (Before program.code.items d p.code root) f ops g → Quota.Balance f g
  path : Access.Path program.code d (Access.Verified program.code (128-d) (d+1)) p root
  atStep : ∀ ⦃op f⦄, Before program.code.items d p.code root op f →
    AtStep program.code d p root op f
  calls : ∀ ⦃op f⦄, Before program.code.items d p.code root op f →
    Calls program trace fuel limit d f op
  closed : ∀ g, executeCode program.code.items d p.code root = .ok g →
    Normal program.code.items d (Sound program.code (128-d) (d+1)) p root g ∧
    Acceptance.Certified program.code.items d p root g
  stopped : ∀ err, executeCode program.code.items d p.code root = .error err →
    Aborted program.code.items d (Sound program.code (128-d) (d+1)) p root err ∧
    Chain (Active.infer program.code.items) program.code err d p root ∧
    CauseOfFailure program trace fuel limit err

theorem Entered.frame_safe (entered : Entered program trace fuel limit d p root) :
    FrameSafe program trace fuel limit d p root := by
  have h := entered.checked
  have start : Tracked root root := by
    have orig := h.verified.entry.1
    rw [Origin.Verified] at orig
    exact orig.2.1
  have tree := (procedure_sound (code := program.code) h.verified.member start h.depth).1
  refine ⟨h,entered.observed,fun _ _ _ => entered.conserved,h.verified.path,fun _ _ => entered.at_step,
    fun _ _ => entered.calls,?_,?_⟩
  · exact fun _ ran => ⟨tree.ok ran h.depth,executeCode_safe (code := program.code) h.verified.member ran⟩
  intro err failed
  have chain := entered.chain failed
  exact ⟨tree.error failed h.depth,chain,explain chain entered failed⟩

/-- 中断时保留真实安全前缀，不要求程序继续执行清理。
    若过程主体已经完成，空资源表和额度恢复都已保证，只有返回值种类仍待检查。 -/
def Failed (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat) (err : String) :=
  let ps := program.code.items
  let s := initial trace fuel limit program.grants
  ∃ p, ps.find? (·.name == "main") = some p ∧
    ((executeCode ps 1 p.code s = .error err ∧
      Aborted ps 1 (Sound program.code 127 2) p s err ∧
      Chain (Active.infer ps) program.code err 1 p s ∧ CauseOfFailure program trace fuel limit err) ∨
     ∃ t, executeCode ps 1 p.code s = .ok t ∧ EmptyStore t ∧ t.exec.remaining = limit ∧
       err = "入口未返回整数" ∧ ∃ v, finish t = .ok v ∧ ∀ x, v ≠ .scalar x)

/-- 入口存在、任意深度的调用、任意指令前缀、正常清场与中断分开陈述。
    不把分配成功、动态值总是有效或外部服务可用当作静态检查的结论。 -/
structure Soundness (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat) : Prop where
  start : ∃ p, program.code.items.find? (·.name == "main") = some p ∧
    Entered program trace fuel limit 1 p (initial trace fuel limit program.grants)
  frames : ∀ ⦃d p root⦄, Entered program trace fuel limit d p root →
    FrameSafe program trace fuel limit d p root
  finished : ∀ p t, program.code.items.find? (·.name == "main") = some p →
    executeCode program.code.items 1 p.code (initial trace fuel limit program.grants) = .ok t →
    EmptyStore t ∧ t.exec.remaining = limit ∧ ∃ v, finish t = .ok v
  success : ∀ out, program.run trace fuel limit = .ok out →
    CleanEntry program.code trace fuel limit program.grants out
  failure : ∀ err, program.run trace fuel limit = .error err → Failed program trace fuel limit err

theorem soundness (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat) :
    Soundness program trace fuel limit := by
  obtain ⟨p,pick,_⟩ := program.entry
  refine ⟨⟨p,pick,.main pick⟩,fun _ _ _ h => h.frame_safe,
    ?_,
    fun _ ran => (run_safe ran).clean,?_⟩
  · intro q t found ran
    obtain ⟨clean,fin⟩ := main_finished (program := program) found ran
    exact ⟨clean,main_quota (program := program) found ran,fin⟩
  intro err failed
  obtain ⟨main,found,body⟩ := run_error_safe failed
  refine ⟨main,found,?_⟩
  rcases body with ⟨abort,_⟩ | ⟨t,ok,_⟩
  · have entered : Entered program trace fuel limit 1 main (initial trace fuel limit program.grants) :=
      .main found
    exact .inl ⟨abort,entered.frame_safe.stopped err abort⟩
  obtain ⟨clear,reason⟩ := after_main found ok failed
  have paid := main_quota (program := program) found ok
  cases reason with
  | budget _ wrong => exact False.elim (wrong paid)
  | kind fin other => exact .inr ⟨t,ok,clear,paid,rfl,_,fin,other⟩

/-- 只需真实检查成功，不向调用者另索资源、调用或路径假设。 -/
theorem runSource_sound {src target limits grants}
    (checked : checkProgram src target limits grants = .ok program)
    (trace : Bool) (fuel : Nat) (limit : Option Nat) :
    runSource src trace fuel limit target limits grants = program.run trace fuel limit ∧
    Soundness program trace fuel limit := by
  unfold runSource
  rw [checked]
  exact ⟨rfl,soundness ..⟩

end Accord.Run.Safety
