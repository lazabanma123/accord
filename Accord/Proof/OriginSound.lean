import Accord.Proof.OriginRoute

/-! 从源码入口逐层取得端口条件，不再假设动态目标属于空帧核对范围。
    入口、成功出口和中断前缀均基于同一份受检过程和真实执行结果。 -/
namespace Accord.Run.Origin
open Acceptance PortScan

variable {code : CheckedProcedures} {d n : Nat} {p : Procedure} {s t : Frame}
  {src : SourceText} {trace : Bool} {fuel : Nat} {limit : Option Nat} {grants : List String}

/-- 子调用在自己的入口上具备同样的结论。第零层不可进入。 -/
def Verified (code : CheckedProcedures) : Nat → Nat → ChildProof
  | 0, _, _, _ => False
  | n+1, d, p, s =>
    p ∈ code.items ∧ Tracked s s ∧ Sourced code.items s ∧ Prepared p s ∧ Entry.Initial code.items p s ∧
    match executeCode code.items d p.code s with
    | .ok t => Normal code.items d (Verified code n (d+1)) p s t ∧ Sourced code.items t
    | .error err => Aborted code.items d (Verified code n (d+1)) p s err

theorem verify (sound : Sound code n d p s) (ready : Prepared p s) (h : Sourced code.items s)
    (initial : Entry.Initial code.items p s) :
    Verified code n d p s ∧ Preserves code.items (executeCode code.items d p.code s) := by
  induction n generalizing d p s with
  | zero => rw [Sound] at sound; contradiction
  | succ n ih =>
    have child : Children code.items d (Sound code n (d+1)) (Verified code n (d+1)) :=
      fun _ _ proof check bound start => ih proof check bound start
    rw [Sound] at sound
    rw [Verified]
    obtain ⟨mem,tracked,body⟩ := sound
    cases ran : executeCode code.items d p.code s with
    | ok t =>
      rw [ran] at body
      obtain ⟨last,ops,a,ys,hit,exit,trace,path,replay,check,closed,safe,w,endAt⟩ := body
      obtain ⟨run,out⟩ := paired code.ports child w h (covered mem (code.results _ mem) path.asPrefix)
      have ht : Sourced code.items t := by rw [exit]; exact out.same rfl rfl rfl rfl
      exact ⟨⟨mem,tracked,h,ready,initial,⟨last,ops,a,ys,hit,exit,trace,path,replay,check,closed,safe,run,endAt⟩,ht⟩,
        fun _ eq => by cases eq; exact ht⟩
    | error err =>
      rw [ran] at body
      obtain ⟨last,ops,a,ys,cut,path,replay,safe,w,endAt⟩ := body
      obtain ⟨run,out⟩ := paired code.ports child w h (covered mem (code.results _ mem) path)
      exact ⟨⟨mem,tracked,h,ready,initial,last,ops,a,ys,cut,path,replay,safe,run,
        stop mem (code.results _ mem) code.ports child endAt out⟩,fun _ eq => by contradiction⟩

theorem Verified.prepared (v : Verified code n d p s) : Prepared p s := by
  cases n <;> rw [Verified] at v
  · contradiction
  · exact v.2.2.2.1

theorem Verified.initial (v : Verified code n d p s) : Entry.Initial code.items p s := by
  cases n <;> rw [Verified] at v
  · contradiction
  · exact v.2.2.2.2.1

theorem Verified.preserves (v : Verified code n d p s) :
    Preserves code.items (executeCode code.items d p.code s) := by
  intro out ok
  cases n <;> rw [Verified] at v
  · contradiction
  · rw [ok] at v
    exact v.2.2.2.2.2.2

/-- 在指定指令的具体出现位置，切出两份带来源条件的实际帧。 -/
theorem at_site {root last pre op post ys f g a b}
    (mem : p ∈ code.items) (path : ExecutionPrefix p.code (pre ++ op :: post))
    (h : Sourced code.items root)
    (site : Site code.items d (Verified code n (d+1)) root last pre op post ys f g a b) :
    Sourced code.items f ∧ Sourced code.items g := by
  have same : Children code.items d (Verified code n (d+1)) (Verified code n (d+1)) :=
    fun _ _ child _ _ _ => ⟨child,child.preserves⟩
  have hf := (walk code.ports same site.left h
    (fun op m => covered mem (code.results _ mem) path op (List.mem_append_left _ m))).2
  exact ⟨hf,(route code.ports same hf site.route (covered mem (code.results _ mem) path op (by simp))).2 site.ran⟩

theorem main_verified {p : Procedure} (pick : code.items.find? (·.name == "main") = some p) :
    Verified code 128 1 p (initial trace fuel limit grants) := by
  have sound := (procedure_sound (code := code) (depth := 1) (s := initial trace fuel limit grants)
    (Array.mem_of_find?_eq_some pick) initial_tracked (by decide)).1
  exact (verify sound (main_entry code.ports pick) (empty _) (Entry.origin_main (by
    have name := Array.find?_some pick
    simpa using name))).1

/-- 子帧和主帧可用同一条定理取得路径。失败时保留精确的停点和可用的子证明。 -/
theorem Verified.path (v : Verified code (n+1) d p s) :
    let ps := code.items
    let sub := Verified code n (d+1)
    ∃ last ops ys, ExecutionPrefix p.code ops ∧ Paired ps d sub s last ops ys ∧
      NameBalance.Ready s {} ops ∧ Sourced ps last ∧
      ((∃ t, executeCode ps d p.code s = .ok t ∧ t = {last with exit := t.exit} ∧
        ExecutionPath p.code ops t.exit) ∨
       (∃ err, executeCode ps d p.code s = .error err ∧ Stop ps d sub s last p.code ops err)) := by
  rw [Verified] at v
  obtain ⟨mem,_,start,pre,_,body⟩ := v
  cases ran : executeCode code.items d p.code s with
  | ok t =>
    rw [ran] at body
    obtain ⟨last,ops,_,ys,_,eq,_,path,_,_,_,_,pair,_⟩ := body.1
    have ht : Sourced code.items last :=
      body.2.same (by rw [eq]) (by rw [eq]) (by rw [eq]) (by rw [eq])
    exact ⟨last,ops,ys,path.asPrefix,pair,pre.ready path.asPrefix,ht,.inl ⟨t,ran,eq,path⟩⟩
  | error err =>
    rw [ran] at body
    obtain ⟨last,ops,_,ys,_,path,_,_,pair,cut⟩ := body
    have same : Children code.items d (Verified code n (d+1)) (Verified code n (d+1)) :=
      fun _ _ child _ _ _ => ⟨child,child.preserves⟩
    have ht := (walk code.ports same pair.walk start (covered mem (code.results _ mem) path)).2
    exact ⟨last,ops,ys,path,pair,pre.ready path,ht,.inr ⟨err,ran,cut⟩⟩

/-- 任意实际完成的动态应用，包括部分应用，取到的名字有构造指令见证。
    即使执行的目标恰名为 main，也不能靠入口名特例冒充闭包来源。 -/
theorem application {ps : Array Procedure} {d sub root last pre site k post ys f g a b}
    (h : Sourced ps f)
    (atOp : Site ps d sub root last pre (.apply site k) post ys f g a b) :
    ∃ name args caller, Route.Loaded f caller k name args ∧ Source ps name ∧
      PortScan.usesEmpty ps name ∧ Values ps args := by
  have pass := atOp.ran
  cases atOp.route with
  | basic => contradiction
  | refused e none => unfold step at pass; rw [none] at pass; contradiction
  | partialApp name args caller read _ =>
    obtain ⟨src,vs,_⟩ := h.loaded read
    exact ⟨_,_,_,read,src,src.checked,vs⟩
  | apply _ _ load _ _ _ _ =>
    obtain ⟨_,_,read,_⟩ := load
    obtain ⟨src,vs,_⟩ := h.loaded read
    exact ⟨_,_,_,read,src,src.checked,vs⟩

theorem runSource_verified {target limits out}
    (ran : runSource src trace fuel limit target limits grants = .ok out) :
    ∃ program p, checkProgram src target limits grants = .ok program ∧
      program.grants = grants ∧ program.code.items.find? (·.name == "main") = some p ∧
      CleanEntry program.code trace fuel limit grants out ∧
      Verified program.code 128 1 p (initial trace fuel limit grants) := by
  obtain ⟨program,ok,same,_,_,clean⟩ := runSource_sound ran
  have entry := clean
  obtain ⟨p,_,hit,_⟩ := entry
  exact ⟨program,p,ok,same,hit,clean,main_verified hit⟩

theorem runSource_failure {target limits err}
    (failed : runSource src trace fuel limit target limits grants = .error err) :
    checkProgram src target limits grants = .error err ∨
    ∃ program, checkProgram src target limits grants = .ok program ∧
      program.run trace fuel limit = .error err ∧
      ∃ p, program.code.items.find? (·.name == "main") = some p ∧
        Verified program.code 128 1 p (initial trace fuel limit program.grants) := by
  rcases Acceptance.runSource_failure failed with bad | ⟨program,ok,ran,body⟩
  · exact .inl bad
  refine .inr ⟨program,ok,ran,?_⟩
  obtain ⟨p,hit,_⟩ := body
  exact ⟨p,hit,main_verified hit⟩

end Accord.Run.Origin
