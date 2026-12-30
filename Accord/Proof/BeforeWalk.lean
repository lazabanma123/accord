import Accord.Proof.MemoryReady
import Accord.Proof.InputSteps

/-! 从真实的步前位置同时恢复静态前缀和实际中间帧。后续分析只使用这条路径
    上已核对的权限、调用路线和名字计数，不要求检查器猜测运行时的物理槽。 -/
namespace Accord.Run.Before
open SHITalgebra Projection Run Run.Physical Acceptance NameBalance

variable {code : CheckedProcedures} {d n : Nat} {p : Procedure} {root f g : Frame} {op : Op}

theorem located {ps : Array Procedure} {sub : ChildProof} {c : Code}
    (next : Route.Children ps d sub) (start : Tracked root f) (here : Before ps d c f op g) :
    ∃ pre, ExecutionPrefix c (pre ++ [op]) ∧ Walk ps d sub root f pre g := by
  induction here with
  | clock clk _ ih =>
    obtain ⟨pre,path,w⟩ := ih (start.clock clk)
    exact ⟨pre,path,.clock start clk w⟩
  | @block ops xs x tail _ _ _ eq run clk =>
    have w := Walk.block next start run
    refine ⟨xs,.block ?_,?_⟩
    · rw [eq]
      exact ⟨tail,by simp⟩
    · simpa using w.append (.clock w.last clk (.nil (w.last.clock clk)))
  | first _ ih =>
    obtain ⟨pre,path,w⟩ := ih start
    exact ⟨pre,.first path,w⟩
  | next trace _ ih =>
    have a := Walk.trace next start trace
    obtain ⟨_,path,w⟩ := ih a.last
    obtain ⟨_,_,actual⟩ := trace
    refine ⟨_,?_,a.append w⟩
    rw [List.append_assoc]
    exact .next actual.path path
  | branch cond _ ih =>
    obtain ⟨pre,path,w⟩ := ih (start.test cond)
    refine ⟨pre,?_,.test start cond w⟩
    split at path
    · exact .left path
    · exact .right path
  | test clk _ ih =>
    obtain ⟨pre,path,w⟩ := ih (start.clock clk)
    cases path with
    | block m => exact ⟨pre,.test m,.clock start clk w⟩
  | body cond _ ih =>
    have a := Walk.condition next start cond
    obtain ⟨_,path,w⟩ := ih a.last
    refine ⟨_,?_,a.append w⟩
    rw [List.append_assoc]
    exact .body path
  | again cond trace dest _ ih =>
    have a := Walk.condition next start cond
    have b := Walk.trace next a.last trace
    obtain ⟨_,path,w⟩ := ih b.last
    obtain ⟨_,_,actual⟩ := trace
    refine ⟨_,?_,(a.append b).append w⟩
    rw [List.append_assoc]
    exact .again dest actual.path path

private theorem children : Route.Children code.items d (Sound code (128-d) (d+1)) := by
  intro q mem room child bound
  have h := procedure_sound (code := code) (depth := d+1) mem bound (by omega)
  rw [show 129-(d+1) = 128-d by omega] at h
  exact h

theorem verified_site (v : Access.Verified code (n+1) d p root)
    (here : Before code.items d p.code root op f) :
    ∃ pre, ExecutionPrefix p.code (pre ++ [op]) ∧
      Walk code.items d (Access.Verified code (128-d) (d+1)) root root pre f ∧
      Route code.items d (Access.Verified code (128-d) (d+1)) f op ∧
      Lower.respects p.modes [] op ∧ Access.Preserves p.modes f (step code.items d f op) := by
  have origin := v.entry.1
  rw [Origin.Verified] at origin
  obtain ⟨member,start,sourced,_⟩ := origin
  obtain ⟨pre,path,w⟩ := located (children (code := code)) start here
  have cover := Origin.covered member (code.results _ member) path
  have allow := path.allOps (Access.allowed (code := code) member)
  have oc : Origin.Children code.items d (Sound code (128-d) (d+1))
      (Origin.Verified code (128-d) (d+1)) :=
    fun _ _ sound prep src init => Origin.verify sound prep src init
  have ac : Access.Children code.items d (Origin.Verified code (128-d) (d+1))
      (Access.Verified code (128-d) (d+1)) :=
    fun _ _ parent init => Access.verify parent init
  obtain ⟨w',hf⟩ := Origin.walk code.ports oc w sourced (fun x m => cover x (List.mem_append_left _ m))
  obtain ⟨w'',k⟩ := Access.walk ac w' v.entry.2.1 (fun x m => allow x (List.mem_append_left _ m))
  have r := (inspect_step op w.last (children (code := code) (d := d))).1
  have r' := (Origin.route code.ports oc hf r (cover op (by simp))).1
  have permitted := allow op (by simp)
  obtain ⟨atOp,kept⟩ := Access.route ac w.last k.valid r' permitted
  exact ⟨_,path,w'',atOp,permitted,kept⟩

theorem tracked (v : Access.Verified code (n+1) d p root)
    (here : Before code.items d p.code root op f) : Tracked root f := by
  obtain ⟨_,_,w,_⟩ := verified_site v here
  exact w.last

theorem route (v : Access.Verified code (n+1) d p root) (_depth : d ≤ 128)
    (here : Before code.items d p.code root op f) :
    Route code.items d (Access.Verified code (128-d) (d+1)) f op := by
  obtain ⟨_,_,_,r,_⟩ := verified_site v here
  exact r

theorem handoff (v : Access.Verified code (n+1) d p root) (_depth : d ≤ 128)
    (here : Before code.items d p.code root op f) : op.exactHandoff := by
  obtain ⟨_,path,_⟩ := verified_site v here
  exact CheckedProcedures.handoff_prefix v.member path op (by simp)

theorem site (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128)
    (here : Before code.items d p.code root op f) :
    Access.Valid p.modes f ∧ Lower.respects p.modes [] op ∧
    (∀ g, step code.items d f op = .ok g → Access.Keeps p.modes f g ∧
      ∀ i ∈ PortScan.mentioned op, count g i ≤ 1) ∧
    ∀ i ∈ PortScan.mentioned op, count f i ≤ 1 := by
  obtain ⟨pre,path,w,r,permit,kept⟩ := verified_site v here
  have origin := v.entry.1
  have check := origin.prepared
  have init := origin.initial
  rw [Origin.Verified] at origin
  obtain ⟨mem,start,src,_⟩ := origin
  have sound := (procedure_sound (code := code) mem start depth).1
  rw [show 129-d = 128-d+1 by omega] at sound
  have verified := (Access.verify (Origin.verify sound check src init).1 v.entry.2.1).1
  obtain ⟨valid,_,_,_,_,before⟩ := Entry.at_action verified path w
  refine ⟨valid,permit,?_,?_⟩
  · intro g ok
    have track := (inspect_step op w.last (children (code := code) (d := d))).2
    have full := w.append (.one w.last r ok (.nil (track g ok)))
    obtain ⟨b,_,ran,_⟩ := path.safe (code.projected _ mem)
    have counts := occupancy full (CheckedProcedures.handoff_prefix v.member path) ran (check.ready path)
    refine ⟨kept ok,?_⟩
    intro i hit
    have nop : ports op = [] := by cases op <;> first | rfl | simp [PortScan.mentioned] at hit
    have z : offset root {} (pre ++ [op]) i = 0 := by
      simpa [offset,nop] using PortScan.aligned check (fun _ => rfl) path hit
    rw [counts,z,Int.add_zero]
    unfold mark
    split <;> decide
  · intro i hit
    rw [before i hit]
    unfold mark
    split <;> decide

end Accord.Run.Before
