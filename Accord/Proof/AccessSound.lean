import Accord.Proof.AccessRoute

/-! 从 checkProgram 交付的过程开始，不要求外部另证每个入口的权限。
    每一帧的实际前缀与 E 使用同一列指令。权限结论在失败调用内部也成立。 -/
namespace Accord.Run.Access
open Acceptance

variable {code : CheckedProcedures} {d n : Nat} {p : Procedure} {s t : Frame}
    {src : SourceText} {trace : Bool} {fuel : Nat} {limit : Option Nat} {grants : List String}

/-- 成功时保留执行出口，失败时保留最后成功的帧和实际中断点。
    两种情况都能在同一个 Paired 里任取位置继续分析。 -/
def Path (code : CheckedProcedures) (d : Nat) (sub : ChildProof) (p : Procedure) (s : Frame) :=
  let ps := code.items
  ∃ last ops ys, ExecutionPrefix p.code ops ∧ Paired ps d sub s last ops ys ∧
    NameBalance.Ready s {} ops ∧ Origin.Sourced ps last ∧ Keeps p.modes s last ∧
    ((∃ t, executeCode ps d p.code s = .ok t ∧ t = {last with exit := t.exit} ∧
      ExecutionPath p.code ops t.exit) ∨
     (∃ err, executeCode ps d p.code s = .error err ∧ Stop ps d sub last p.code ops err))

def Verified (code : CheckedProcedures) : Nat → Nat → ChildProof
  | 0, _, _, _ => False
  | n+1, d, p, s =>
    Origin.Verified code (n+1) d p s ∧ Valid p.modes s ∧
    Path code d (Verified code n (d+1)) p s

theorem Path.preserves {sub} (h : Path code d sub p s) :
    Preserves p.modes s (executeCode code.items d p.code s) := by
  intro t ran
  obtain ⟨last,_,_,_,_,_,_,keeps,exit⟩ := h
  rcases exit with ⟨_,ok,eq,_⟩ | ⟨_,failed,_⟩
  · rw [ran] at ok
    cases ok
    rw [eq]
    exact keeps.trans (keeps.valid.same rfl rfl rfl rfl)
  · rw [ran] at failed; contradiction

theorem verify (origin : Origin.Verified code n d p s) (h : Valid p.modes s) :
    Verified code n d p s ∧ Preserves p.modes s (executeCode code.items d p.code s) := by
  induction n generalizing d p s with
  | zero => rw [Origin.Verified] at origin; contradiction
  | succ n ih =>
    have mem : p ∈ code.items := by rw [Origin.Verified] at origin; exact origin.1
    have child : Children code.items d (Origin.Verified code n (d+1)) (Verified code n (d+1)) :=
      fun _ _ witness init => ih witness init
    obtain ⟨last,ops,ys,path,run,ready,sourced,exit⟩ := origin.path
    obtain ⟨walk,stable⟩ := paired mem child run h path
    have done : Path code d (Verified code n (d+1)) p s := by
      refine ⟨last,ops,ys,path,walk,ready,sourced,stable,?_⟩
      rcases exit with good | ⟨err,ran,cut⟩
      · exact .inl good
      exact .inr ⟨err,ran,stop mem child run.walk.last stable.valid cut⟩
    rw [Verified]
    exact ⟨⟨origin,h,done⟩,done.preserves⟩

theorem Verified.entry (h : Verified code n d p s) :
    Origin.Verified code n d p s ∧ Valid p.modes s ∧
      Preserves p.modes s (executeCode code.items d p.code s) := by
  cases n <;> rw [Verified] at h
  · contradiction
  · exact ⟨h.1,h.2.1,h.2.2.preserves⟩

theorem Verified.member (h : Verified code n d p s) : p ∈ code.items := by
  have o := h.entry.1
  cases n <;> rw [Origin.Verified] at o
  · contradiction
  · exact o.1

theorem Verified.path (h : Verified code (n+1) d p s) :
    Path code d (Verified code n (d+1)) p s := by
  rw [Verified] at h
  exact h.2.2

/-- 已取得子帧的证明时，不必重新分析子过程。 -/
theorem reuse : Children code.items d (Verified code n (d+1)) (Verified code n (d+1)) :=
  fun _ _ child _ => ⟨child,child.entry.2.2⟩

theorem at_site {root last pre op post ys f g a b}
    (h : Verified code (n+1) d p root) (path : ExecutionPrefix p.code (pre ++ op :: post))
    (site : Site code.items d (Verified code n (d+1)) root last pre op post ys f g a b) :
    Keeps p.modes root f ∧ Keeps p.modes f g ∧ Keeps p.modes g last := by
  have safe := path.allOps (allowed h.member)
  have before := (walk reuse site.left h.entry.2.1
    (fun _ m => safe _ (List.mem_append_left _ m))).2
  have atOp := (route reuse site.left.last before.valid site.route (safe _ (by simp))).2 site.ran
  have after := (walk reuse site.right atOp.valid (fun _ m => safe _ (by simp [m]))).2
  exact ⟨before,atOp,after⟩

theorem main_verified (pick : code.items.find? (·.name == "main") = some p) :
    Verified code 128 1 p (initial trace fuel limit grants) :=
  (verify (Origin.main_verified pick) (blank rfl rfl)).1

theorem runSource_verified {target limits out}
    (ran : runSource src trace fuel limit target limits grants = .ok out) :
    ∃ program p, checkProgram src target limits grants = .ok program ∧
      program.grants = grants ∧ program.code.items.find? (·.name == "main") = some p ∧
      CleanEntry program.code trace fuel limit grants out ∧
      Verified program.code 128 1 p (initial trace fuel limit grants) := by
  obtain ⟨program,p,ok,same,hit,clean,_⟩ := Origin.runSource_verified ran
  exact ⟨program,p,ok,same,hit,clean,main_verified hit⟩

theorem runSource_failure {target limits err}
    (failed : runSource src trace fuel limit target limits grants = .error err) :
    checkProgram src target limits grants = .error err ∨
    ∃ program, checkProgram src target limits grants = .ok program ∧
      program.run trace fuel limit = .error err ∧
      ((program.code.items.find? (·.name == "main") = none ∧ err = "缺少 main") ∨
        ∃ p, program.code.items.find? (·.name == "main") = some p ∧
          Verified program.code 128 1 p (initial trace fuel limit program.grants)) := by
  rcases Origin.runSource_failure failed with bad | ⟨program,ok,ran,body⟩
  · exact .inl bad
  refine .inr ⟨program,ok,ran,?_⟩
  rcases body with missing | ⟨p,hit,_⟩
  · exact .inl missing
  · exact .inr ⟨p,hit,main_verified hit⟩

end Accord.Run.Access
