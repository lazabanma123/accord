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

private theorem detailed (v : Access.Verified code (n+1) d p root)
    (here : Before code.items d p.code root op f) :
    Origin.Sourced code.items f ∧ CallStack.need op ≤ f.stack.length ∧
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
  obtain ⟨_,scan⟩ := Option.isSome_iff_exists.mp (code.stack p member)
  have enough := Walk.arguments (children (code := code)) start here (Nat.zero_le _) scan
  exact ⟨hf,enough,_,path,w'',atOp,permitted,kept⟩

theorem arguments (v : Access.Verified code (n+1) d p root)
    (here : Before code.items d p.code root op f) :
    Origin.Sourced code.items f ∧ CallStack.need op ≤ f.stack.length :=
  ⟨(detailed v here).1,(detailed v here).2.1⟩

theorem verified_site (v : Access.Verified code (n+1) d p root)
    (here : Before code.items d p.code root op f) :
    ∃ pre, ExecutionPrefix p.code (pre ++ [op]) ∧
      Walk code.items d (Access.Verified code (128-d) (d+1)) root root pre f ∧
      Route code.items d (Access.Verified code (128-d) (d+1)) f op ∧
      Lower.respects p.modes [] op ∧ Access.Preserves p.modes f (step code.items d f op) :=
  (detailed v here).2.2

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

theorem reindex (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128) :
    Access.Verified code (128-d+1) d p root := by
  have origin := v.entry.1
  have check := origin.prepared
  have init := origin.initial
  rw [Origin.Verified] at origin
  obtain ⟨mem,start,src,_⟩ := origin
  have sound := (procedure_sound (code := code) mem start depth).1
  rw [show 129-d = 128-d+1 by omega] at sound
  exact (Access.verify (Origin.verify sound check src init).1 v.entry.2.1).1

theorem balance (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128)
    (here : Before code.items d p.code root op f) (ok : step code.items d f op = .ok g) :
    Steps f g (resident op) := by
  obtain ⟨_,path,w,_⟩ := verified_site v here
  obtain ⟨_,_,_,_,ran,aligned⟩ := Entry.at_action (reindex v depth) path w
  refine instruction (run := executeCode code.items (d+1)) w.last ok (handoff v depth here) ran ?_
  rintro t args target fields slots rfl x ⟨act,m,k,eq⟩
  exact aligned x (List.mem_map.mpr ⟨(x,k),List.mem_filterMap.mpr ⟨act,m,eq⟩,rfl⟩)

theorem site (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128)
    (here : Before code.items d p.code root op f) :
    Access.Valid p.modes f ∧ Lower.respects p.modes [] op ∧
    (∀ g, step code.items d f op = .ok g → Access.Keeps p.modes f g ∧
      ∀ i ∈ PortScan.mentioned op, count g i ≤ 1) ∧
    ∀ i ∈ PortScan.mentioned op, count f i ≤ 1 := by
  obtain ⟨pre,path,w,r,permit,kept⟩ := verified_site v here
  have origin := v.entry.1
  have check := origin.prepared
  have mem := v.member
  have verified := reindex v depth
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

theorem target_mentioned {t : Token} {args : List (Passing × Nat)} {target : Option Nat}
    {outputs : Option (List (Nat × Ty))} {slots : List Nat} {x : Nat} (name : x ∈ ResultPorts.targets target outputs)
    (fit : (Op.invoke t args target outputs slots).exactHandoff) :
    x ∈ PortScan.mentioned (.invoke t args target outputs slots) := by
  have creates : Owner.Instr.create x 0 0 ∈
      (Op.invoke t args target outputs slots).effects.map Replay.eraseHint := by
    simp only [Op.exactHandoff] at fit
    rw [fit]
    apply List.mem_append_right
    simp only [ResultPorts.targets,ResultPorts.owners_eq] at name
    exact List.mem_map.mpr ⟨x,name,rfl⟩
  obtain ⟨act,hit,eq⟩ := List.mem_map.mp creates
  simp only [PortScan.mentioned]
  refine List.mem_map.mpr ⟨(x,0),List.mem_filterMap.mpr ⟨act,hit,?_⟩,rfl⟩
  cases act <;> simp [Replay.eraseHint] at eq
  simp [requiresName,eq]


theorem new_target {t args target fields slots x}
    (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128)
    (here : Before code.items d p.code root (.invoke t args target fields slots) f)
    (ok : step code.items d f (.invoke t args target fields slots) = .ok g)
    (new : x ∈ ResultPorts.targets target fields) (hold : (.taken,x) ∉ args) :
    x ∉ f.vacant := by
  intro inUse
  have fit := handoff v depth here
  have one := ((site v depth here).2.2.1 g ok).2 x (target_mentioned new fit)
  have eq := balance v depth here ok x
  change count g x = count f x + net x (Op.invoke t args target fields slots).effects at eq
  change (Op.invoke t args target fields slots).effects.map Replay.eraseHint =
    (args.filterMap Passing.effect).map Replay.eraseHint ++
      (target.toList ++ ((fields.getD []).filter (·.2.resource)).map Prod.fst).map born at fit
  rw [← erase_net,fit,net_append,erase_net,Access.noConsumption hold,net_births] at eq
  rw [ResultPorts.targets,ResultPorts.owners_eq] at new
  have born := List.count_pos_iff.mpr new
  have old := List.count_pos_iff.mpr inUse
  have pos : 0 < count f x := by unfold count mark; split <;> omega
  omega
end Accord.Run.Before
