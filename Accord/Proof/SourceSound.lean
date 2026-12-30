import Accord.Proof.ProcedureSound

/-! L1 源码解释入口。成功时无需额外假设堆有界；失败时区分静态拒绝、
    缺失入口、执行中断与过程结束后的出口拒绝。 -/
namespace Accord.Acceptance
open Run

variable {code : CheckedProcedures} {p : Procedure} {s t : Frame} {depth : Nat}
    {src : SourceText} {traceEvents : Bool} {fuel : Nat} {heapLimit : Option Nat} {grants : List String}
    {out : Output} {err : String}

theorem Sound.ok (h : Sound code (129-depth) depth p s)
    (ran : executeCode code.items depth p.code s = .ok t) (room : depth ≤ 128) :
    Normal code.items depth (Sound code (128-depth) (depth+1)) p s t := by
  rw [show 129-depth = 128-depth+1 by omega,Sound,ran] at h
  exact h.2.2

theorem Sound.error (h : Sound code (129-depth) depth p s)
    (ran : executeCode code.items depth p.code s = .error err) (room : depth ≤ 128) :
    Aborted code.items depth (Sound code (128-depth) (depth+1)) p s err := by
  rw [show 129-depth = 128-depth+1 by omega,Sound,ran] at h
  exact h.2.2

theorem initial_tracked :
    Tracked (initial traceEvents fuel heapLimit grants) (initial traceEvents fuel heapLimit grants) :=
  Tracked.start ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ rfl rfl (by intro _ _; simp [initial])

def CleanEntry (code : CheckedProcedures) (traceEvents : Bool) (fuel : Nat)
    (heapLimit : Option Nat) (grants : List String) (out : Output) : Prop :=
  let s := initial traceEvents fuel heapLimit grants
  ∃ p t, code.items.find? (·.name == "main") = some p ∧ p ∈ code.items ∧
    executeCode code.items 1 p.code s = .ok t ∧
    Normal code.items 1 (Sound code 127 2) p s t ∧
    t.exit = some .returned ∧ finish t = .ok (.scalar out.value) ∧
    t.exec.events.getD #[] = out.events ∧ t.exec.remaining = heapLimit ∧ Cleared t

theorem Entry.clean (h : Entry code traceEvents fuel heapLimit grants out) :
    CleanEntry code traceEvents fuel heapLimit grants out := by
  obtain ⟨p,t,pick,member,_,ran,exit,fin,events,budget,_⟩ := h
  obtain ⟨tree,post⟩ := procedure_sound (code := code) (depth := 1) (s := initial traceEvents fuel heapLimit grants)
    member initial_tracked (by decide)
  exact ⟨p,t,pick,member,ran,tree.ok ran (by decide),exit,fin,events,budget,
    finish_cleared (post t ran).toWithin fin⟩

theorem runSource_sound {target limits}
    (ran : runSource src traceEvents fuel heapLimit target limits grants = .ok out) :
    ∃ program,
      checkProgram src target limits grants = .ok program ∧ program.grants = grants ∧
      Boundary.authorize program.code.items grants = .ok () ∧
      program.run traceEvents fuel heapLimit = .ok out ∧
      CleanEntry program.code traceEvents fuel heapLimit grants out := by
  obtain ⟨program,checked,same,auth,hit,_,entry⟩ := runSource_safe ran
  exact ⟨program,checked,same,auth,hit,entry.clean⟩

def StoppedEntry (program : Executable) (traceEvents : Bool) (fuel : Nat)
    (heapLimit : Option Nat) (err : String) : Prop :=
  let ps := program.code.items
  let s := initial traceEvents fuel heapLimit program.grants
  (ps.find? (·.name == "main") = none ∧ err = "缺少 main") ∨
  ∃ p, ps.find? (·.name == "main") = some p ∧ p ∈ ps ∧
    ((executeCode ps 1 p.code s = .error err ∧ Aborted ps 1 (Sound program.code 127 2) p s err) ∨
      ∃ t, executeCode ps 1 p.code s = .ok t ∧ Normal ps 1 (Sound program.code 127 2) p s t)

theorem runSource_failure {target limits}
    (failed : runSource src traceEvents fuel heapLimit target limits grants = .error err) :
    checkProgram src target limits grants = .error err ∨
    ∃ program, checkProgram src target limits grants = .ok program ∧
      program.run traceEvents fuel heapLimit = .error err ∧
      StoppedEntry program traceEvents fuel heapLimit err := by
  rcases runSource_error_safe failed with rejected | ⟨program,checked,hit,entry⟩
  · exact .inl rejected
  refine .inr ⟨program,checked,hit,?_⟩
  rcases entry with missing | ⟨p,pick,rest⟩
  · exact .inl missing
  have member := Array.mem_of_find?_eq_some pick
  have tree := (procedure_sound (code := program.code) (depth := 1)
    (s := initial traceEvents fuel heapLimit program.grants) member initial_tracked (by decide)).1
  refine .inr ⟨p,pick,member,?_⟩
  rcases rest with ⟨ran,_⟩ | ⟨t,ran,_⟩
  · exact .inl ⟨ran,tree.error ran (by decide)⟩
  · exact .inr ⟨t,ran,tree.ok ran (by decide)⟩

end Accord.Acceptance