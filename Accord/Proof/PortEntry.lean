import Accord.Proof.PortScan
import Accord.Proof.ReturnPaths
import Accord.Proof.SourceSound

/-! 从真正的形参入口和空帧入口取得端口核对前提。只对已核对的过程使用结论。
    直接调用按参数位置计数，两个共享形参即使同槽也各自记一项。 -/
namespace Accord.PortScan
open Run NameBalance SHITalgebra Acceptance

variable {ps : Array Procedure} {p : Procedure} {s t a b : Frame} {ops : List Op}
    {args : List Input.Arg} {cross : Bool} {sub : ChildProof} {d : Nat}

theorem input_counts (mix : MixedInputs a b args cross) (i : Nat) :
    count b i = inputs (args.map Prod.fst) cross i := by
  cases i with
  | zero =>
    cases cross <;> simp [inputs,count,mark,mix.root,List.count_eq_zero_of_not_mem mix.placeholders.1]
  | succ j =>
    rw [inputs,List.getElem?_map]
    cases atJ : args[j]? with
    | none =>
      have big := List.getElem?_eq_none_iff.mp atJ
      obtain ⟨x,y⟩ := mix.outside (j+1) (by omega)
      simp [count,mark,x,List.count_eq_zero_of_not_mem y]
    | some arg =>
      have h := mix.binding j arg atJ
      unfold Input.Bound at h
      split at h
      · rename_i yes
        split at h
        · simp [count,mark,yes,h.1,mix.placeholders.2 _ h.2]
        · obtain ⟨slot,_,live,missing⟩ := h
          simp [count,mark,yes,live,List.count_eq_zero_of_not_mem missing]
      · rename_i no
        simp [count,mark,no,h.1,List.count_eq_zero_of_not_mem h.2.1]

def Prepared (p : Procedure) (s : Frame) : Prop :=
  check (count s) p.code = true

theorem Prepared.ready (h : Prepared p s) (path : ExecutionPrefix p.code ops) :
    NameBalance.Ready s {} ops :=
  PortScan.ready h (fun _ => rfl) path

theorem crosses_eq {layout : Option ReturnCheck.Fields} {q : Procedure} (modes : args.map Prod.fst = q.modes)
    (ports : ResultPorts.compatible (ReturnCheck.view q).layout layout)
    : ExitPorts.crosses q = Cross q args layout := by
  have present : (ReturnCheck.first q.code).isSome = layout.isSome := by
    change ResultPorts.compatible (ReturnCheck.first q.code) layout = true at ports
    cases shape : ReturnCheck.first q.code <;> rw [shape] at ports <;>
      cases layout <;> first | contradiction | rfl
  rw [ExitPorts.crosses,←modes,present,List.any_map]
  change (q.output.isSome || args.any (·.1.heap) || layout.isSome) = Cross q args layout
  rw [Bool.or_comm,←Bool.or_assoc]
  rfl

theorem direct {layout : Option ReturnCheck.Fields} (ok : audit ps) (mem : p ∈ ps)
    (modes : args.map Prod.fst = p.modes)
    (ports : ResultPorts.compatible (ReturnCheck.view p).layout layout)
    (mix : MixedInputs a b args (Cross p args layout)) :
    Prepared p (stamp b s!"Call {p.name}") := by
  have all := Array.all_eq_true_iff_forall_mem.mp ok p mem
  simp only [checkOne,Bool.and_eq_true] at all
  have cert := all.1
  rw [crosses_eq modes ports] at cert
  have eq : count (stamp b s!"Call {p.name}") = inputs p.modes (Cross p args layout) := by
    funext i
    rw [← modes]
    exact input_counts mix i
  unfold Prepared
  rw [eq]
  exact cert

theorem from_empty (ok : audit ps) (mem : p ∈ ps) (used : usesEmpty ps p.name)
    (plain : s.env = Owner.empty ∧ s.vacant = []) : Prepared p s := by
  have all := Array.all_eq_true_iff_forall_mem.mp ok p mem
  simp only [checkOne,Bool.and_eq_true,used,Bool.not_true,Bool.or_false] at all
  have eq : count s = fun _ => 0 := by
    funext i
    rw [count,plain.1,plain.2]
    rfl
  unfold Prepared
  rw [eq]
  exact all.2

/-- 从真实的调用分解中增强子证明。包括尚未归还的子调用，
    无需先假设它返回成功。 -/
theorem prepare_invoke {site target fields hints}
    (ok : audit ps)
    (checked : ReturnCheck.check (ps.map ReturnCheck.view) (.invoke site args target fields hints))
    (route : Route ps d sub a (.invoke site args target fields hints)) :
    Route ps d (fun p s => sub p s ∧ Prepared p s) a (.invoke site args target fields hints) := by
  cases route with
  | basic => contradiction
  | refused e reject => exact .refused e reject
  | invoke pick room modes entered mix called proof handoff =>
    exact .invoke pick room modes entered mix called
      ⟨proof,direct ok (Array.mem_of_find?_eq_some pick) modes (ReturnCheck.linked checked pick).2 mix⟩ handoff

/-- 闭包没有资源形参帧。只对核对过空帧入口的目标给出额外结论。 -/
theorem prepare_apply {site n} (ok : audit ps) (route : Route ps d sub a (.apply site n)) :
    Route ps d (fun p s => sub p s ∧ (usesEmpty ps p.name → Prepared p s)) a (.apply site n) := by
  cases route with
  | basic => contradiction
  | refused e reject => exact .refused e reject
  | partialApp name vals caller load save => exact .partialApp name vals caller load save
  | apply pick room load plain called proof handoff =>
    exact .apply pick room load plain called
      ⟨proof,fun seen => from_empty ok (Array.mem_of_find?_eq_some pick) seen plain⟩ handoff

theorem Prepared.normal (pre : Prepared p s) (done : Normal ps d sub p s t) :
    ∃ last ops ys, t = {last with exit := t.exit} ∧ ExecutionPath p.code ops t.exit ∧
      Paired ps d sub s last ops ys ∧ NameBalance.Ready s {} ops := by
  obtain ⟨last,ops,_,ys,_,out,_,path,_,_,_,_,paired,_⟩ := done
  exact ⟨last,ops,ys,out,path,paired,pre.ready path.asPrefix⟩

theorem Prepared.aborted {err} (pre : Prepared p s) (failed : Aborted ps d sub p s err) :
    ∃ last ops ys, ExecutionPrefix p.code ops ∧ Paired ps d sub s last ops ys ∧
      Stop ps d sub s last p.code ops err ∧ NameBalance.Ready s {} ops := by
  obtain ⟨last,ops,_,ys,_,path,_,_,paired,stop⟩ := failed
  exact ⟨last,ops,ys,path,paired,stop,pre.ready path⟩

theorem main_entry {trace fuel limit grants} (ok : audit ps)
    (pick : ps.find? (·.name == "main") = some p) :
    Prepared p (initial trace fuel limit grants) := by
  have tag := Array.find?_some pick
  exact from_empty (s := initial trace fuel limit grants) ok
    (Array.mem_of_find?_eq_some pick) (by simp [usesEmpty,tag]) ⟨rfl,rfl⟩

/-- 对已核对的真实源码程序，取得完整主过程路径、资源回放以及每个调用点的
    端口条件。Paired.names 可继续在任一指令处切开。 -/
theorem runSource_names {src : SourceText} {trace fuel limit target limits grants out} {program : Executable}
    (checked : checkProgram src target limits grants = .ok program)
    (ran : runSource src trace fuel limit target limits grants = .ok out) :
    let s := initial trace fuel limit grants
    ∃ p t last ops ys,
      program.code.items.find? (·.name == "main") = some p ∧
      executeCode program.code.items 1 p.code s = .ok t ∧
      finish t = .ok (.scalar out.value) ∧ Cleared t ∧
      t = {last with exit := t.exit} ∧ ExecutionPath p.code ops t.exit ∧
      Paired program.code.items 1 (Sound program.code 127 2) s last ops ys ∧
      NameBalance.Ready s {} ops := by
  obtain ⟨_,same,_,_,_,entry⟩ := runSource_sound ran
  rw [checked] at same
  cases same
  obtain ⟨p,t,pick,_,hit,normal,_,done,_,_,clean⟩ := entry
  obtain ⟨last,ops,ys,path⟩ := Prepared.normal (main_entry program.code.ports pick) normal
  exact ⟨p,t,last,ops,ys,pick,hit,done,clean,path⟩

/-- 静态检查通过后仍可能报错。执行中断只取最后一个
    成功步骤为止。若错误来自出口复核，则保留走完的过程及其实际出口。 -/
theorem runSource_failed_names {src : SourceText} {trace fuel limit target limits grants err}
    {program : Executable} (checked : checkProgram src target limits grants = .ok program)
    (failed : runSource src trace fuel limit target limits grants = .error err) :
    let ps := program.code.items
    let s := initial trace fuel limit program.grants
    let sub := Sound program.code 127 2
    ∃ p last ops ys,
      ps.find? (·.name == "main") = some p ∧
      ExecutionPrefix p.code ops ∧ Paired ps 1 sub s last ops ys ∧ NameBalance.Ready s {} ops ∧
      ((executeCode ps 1 p.code s = .error err ∧ Stop ps 1 sub s last p.code ops err) ∨
        ∃ t, executeCode ps 1 p.code s = .ok t ∧ t = {last with exit := t.exit} ∧
          ExecutionPath p.code ops t.exit) := by
  rcases runSource_failure failed with bad | ⟨_,same,_,stopped⟩
  · rw [checked] at bad; contradiction
  rw [checked] at same
  cases same
  obtain ⟨p,pick,_,failure⟩ := stopped
  rcases failure with ⟨ran,abort⟩ | ⟨t,ran,normal⟩
  · obtain ⟨last,ops,ys,path,pair,stop,safe⟩ := Prepared.aborted (main_entry program.code.ports pick) abort
    exact ⟨p,last,ops,ys,pick,path,pair,safe,.inl ⟨ran,stop⟩⟩
  · obtain ⟨last,ops,ys,out,path,pair,safe⟩ := Prepared.normal (main_entry program.code.ports pick) normal
    exact ⟨p,last,ops,ys,pick,path.asPrefix,pair,safe,.inr ⟨t,ran,out,path⟩⟩

end Accord.PortScan
