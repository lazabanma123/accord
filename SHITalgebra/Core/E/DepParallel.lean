import SHITalgebra.Core.E.DepPartial
import SHITalgebra.Core.Concurrency.Interleave

/-! 两臂有限读写接入 E。此处 Event.addr 表示整槽所有者名，
每个名字由同一个入口帧解析。片段中不允许移动、释放或分配。 -/
namespace SHITalgebra.E.Dep.Flow.Parallel
open Owner
open Renew (Cursor Cmd OK)
open Storage
open Split (Event)
open Storage.SplitCommute (Tagged event)
open Storage.Interleave (Cross Shuffle)

def emit (p : Event) : Cmd :=
  match p.action with
  | .read => .event (.read p.addr)
  | .write n => .event (.write p.addr n)

def cmds (t : List Tagged) := t.map fun e => emit (event e)
def body (t : List Tagged) : Code := .block (cmds t)

def allow (s : Cursor) (a b : List Event) : Bool :=
  (a ++ b).all (fun p => (s.frame.env p.addr).isSome) &&
    a.all (fun p => b.all fun q => decide (p.addr ≠ q.addr ∨
      (p.action = .read ∧ q.action = .read)))

variable {s : Cursor} {a b : List Event} {t : List Tagged} {p q : Event}
  {h k : Heap} {x y : Slot} {xs : List Instr}

theorem allow_iff : allow s a b = true ↔
    (∀ p ∈ a ++ b, ∃ z, s.frame.env p.addr = some z) ∧ Cross a b := by
  simp only [allow,Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists,
    decide_eq_true_eq,Interleave.Cross,SplitCommute.Independent]

-- 同槽只能跨臂共享读。名字的分离性由入口所有权单射保证。
theorem disjoint (pass : allow s a b = true) (l : p ∈ a) (r : q ∈ b)
    (first : s.frame.env p.addr = some x) (second : s.frame.env q.addr = some y) :
    x ≠ y ∨ (p.action = .read ∧ q.action = .read) := by
  rcases (allow_iff.mp pass).2 p l q r with ne | reads
  · exact .inl (fun eq => ne (s.frame.owns.unique first (eq.symm ▸ second)))
  · exact .inr reads

private theorem one (ok : OK s) (bound : s.frame.env p.addr = some x) :
    Renew.step s (emit p) = some s := by
  have alive := (s.frame.owns.cover x).mpr ⟨p.addr,bound⟩
  have typed : s.frame.advance [(emit p).instr] = some s.frame := by
    apply Frame.advance_iff.mpr
    cases p with
    | mk name op =>
      dsimp only at bound alive
      cases op <;> simp [emit,Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,
        execute,Table.step,Table.lookup,Table.applyAt,bound,alive]
  have record : Renew.record s (emit p) = some s.book := by
    cases p with
    | mk _ action => cases action <;> rfl
  have links : (s.links.filter fun e => s.frame.table.live e.1) = s.links :=
    List.filter_eq_self.mpr (fun ⟨_,_⟩ mem => ok.current mem)
  have alloc := List.filter_eq_self.mpr ok.providers
  simp [Renew.step,record,typed,Renew.Cursor.book,Creation.History.retain,
    (Bundle.valid_iff _ _).mpr ok.valid,links,alloc,guard]

-- 串行资源投影只观察名字是否在入口有绑定。跨臂冲突由 allow 单独检查。
theorem body_iff (initial : OK s) {u : Cursor} :
    build s (body t) = some u ↔
      u = s ∧ ∀ e ∈ t, ∃ z, s.frame.env (event e).addr = some z := by
  unfold body cmds
  rw [build]
  induction t with
  | nil => simp [Renew.run,eq_comm]
  | cons e rest ih =>
    rw [List.map_cons,Renew.run]
    cases h : s.frame.env (event e).addr with
    | some z =>
      rw [one initial h,Option.bind_some,ih,List.forall_mem_cons]
      exact and_congr_right fun _ => ⟨fun r => ⟨⟨z,h⟩,r⟩,And.right⟩
    | none =>
      have fail : Renew.step s (emit (event e)) = none := by
        cases tried : Renew.step s (emit (event e)) with
        | none => rfl
        | some v =>
          have ran := Frame.advance_iff.mp (Renew.stepped tried).1
          generalize event e = op at ran h
          obtain ⟨_,act⟩ := op
          cases act <;> simp [emit,Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,h] at ran
      simp [fail,h]

theorem unchanged (initial : OK s) (pass : allow s a b = true) (schedule : Shuffle a b t) :
    build s (body t) = some s :=
  (body_iff initial).mpr ⟨rfl,fun _ mem =>
    (allow_iff.mp pass).1 _ (Interleave.member schedule mem)⟩

-- 堆数据按入口所有者名观察。缺失值的占位零不用于批准任何访问。
def values (s : Cursor) (h : Heap) : Split.Bytes :=
  ⟨fun name => ((s.frame.env name).bind h.data).getD 0,h.acc⟩

private theorem transfer {e : Env}
    (ran : evalWith Heap.step s.frame.env h [(emit p).instr] = some (e,k)) :
    e = s.frame.env ∧ values s k = Split.apply (values s h) p := by
  obtain ⟨name,action⟩ := p
  cases bind : s.frame.env name with
  | none => cases action <;> simp [emit,Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,bind] at ran
  | some x =>
    cases cell : h.data x with
    | none =>
      cases action <;> simp [emit,Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,
        execute,Heap.step,Heap.lookup,bind,cell] at ran
    | some val =>
      cases action <;> simp [emit,Cmd.instr,Creation.Event.instr,evalWith,lower,resolve,
        execute,Heap.step,Heap.lookup,Heap.applyAt,bind,cell] at ran
      · obtain ⟨rfl,rfl⟩ := ran
        simp [values,Split.apply,bind,cell]
      · rename_i n
        obtain ⟨rfl,rfl⟩ := ran
        refine ⟨rfl,?_⟩
        simp only [values,Split.apply,Split.Bytes.mk.injEq,and_true]
        funext y
        by_cases eq : y = name
        · subst y; simp [put,bind]
        · cases other : s.frame.env y with
          | none => simp [put,eq,other]
          | some r =>
            have ne : r ≠ x := by
              intro same
              subst r
              exact eq (s.frame.owns.unique other bind)
            simp [put,eq,ne,other]

theorem project_run {e : Env}
    (ran : evalWith Heap.step s.frame.env h ((cmds t).map Cmd.instr) = some (e,k)) :
    values s k = (t.map event).foldl Split.apply (values s h) := by
  induction t generalizing h with
  | nil =>
    simp [cmds,evalWith,lower,execute] at ran
    rw [← ran.2]; rfl
  | cons op rest ih =>
    change evalWith Heap.step s.frame.env h
      ([(emit (event op)).instr] ++ (cmds rest).map Cmd.instr) = _ at ran
    rw [eval_append] at ran
    obtain ⟨⟨mid,m⟩,step,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rfl,eq⟩ := transfer step
    rw [List.map_cons,List.foldl_cons,← eq]
    exact ih tail

theorem serial_data (initial : OK s) (pass : allow s a b = true) (schedule : Shuffle a b t)
    (wf : NoFuture h) (entry : project h = s.frame.table) :
    ∃ k, Result s s h k ((cmds t).map Cmd.instr) ∧
      (values s k).data = ((a ++ b).foldl Split.apply (values s h)).data := by
  obtain ⟨m,k,result,exit⟩ := Flow.sound initial (unchanged initial pass schedule) wf entry
    (show Observe (body t).plan ((cmds t).map Cmd.instr) true from .done)
  have eq := exit rfl
  subst m
  refine ⟨k,result,?_⟩
  rw [project_run result.ran]
  exact Interleave.erased (allow_iff.mp pass).2 schedule _

theorem safe_prefix (initial : OK s) (pass : allow s a b = true) (schedule : Shuffle a b t)
    (wf : NoFuture h) (entry : project h = s.frame.table)
    (pre : xs <+: (cmds t).map Cmd.instr) :
    ∃ m k, Result s m h k xs ∧ Bundle.Valid m.links (project k) :=
  Flow.prefix_sound initial (unchanged initial pass schedule) wf entry
    (show Observe (body t).plan ((cmds t).map Cmd.instr) true from .done) pre

-- 可以嵌入嵌套作用域和循环。此结论只涉及资源表，不允许删除运行时读写。
theorem insert {u : Cursor} {tail : Code} (initial : OK s)
    (pass : allow s a b = true) (schedule : Shuffle a b t) :
    build s (.seq (body t) tail) = some u ↔ build s tail = some u := by
  rw [build,unchanged initial pass schedule]
  rfl

-- 只检查两臂和串行前后段，返回公共清理指令。调度由 program 独立实例化。
def check (before : Code) (a b : List Event) (after : Code) : Option (List Cmd) := do
  let s ← build emptyState before
  guard (allow s a b)
  let .seq _ (.block clean) ← Partial.finish (.seq before after) | none
  return clean

def program (before : Code) (t : List Tagged) (after : Code) (clean : List Cmd) :=
  Code.seq before (.seq (body t) (.seq after (.block clean)))

variable {before after : Code} {clean : List Cmd}

theorem checked (pass : check before a b after = some clean) :
    ∃ s, build emptyState before = some s ∧ allow s a b = true ∧
      ∀ t, Shuffle a b t → Flow.check (program before t after clean) =
        some (program before t after clean).plan := by
  obtain ⟨s,start,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp rest
  have valid : allow s a b = true := by simpa [guard] using gate
  obtain ⟨whole,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨base,point,ops,_,_,rfl⟩ := Partial.finished done
  change some ops = some clean at eq
  cases eq
  obtain ⟨out,front,last⟩ := seq_iff.mp (Partial.empty_exit.mp base)
  obtain ⟨mid,first,next⟩ := seq_iff.mp front
  have same := Option.some.inj (first.symm.trans start)
  subst mid
  refine ⟨s,start,valid,fun t schedule => Partial.empty_exit.mpr ?_⟩
  exact seq_iff.mpr ⟨s,start,(insert (Flow.verified empty_ok start).1 valid schedule).mpr
    (seq_iff.mpr ⟨out,next,last⟩)⟩

theorem accepted (pass : check before a b after = some clean) (schedule : Shuffle a b t) :
    E.Program.check (program before t after clean).program = some (program before t after clean).plan := by
  obtain ⟨_,_,_,all⟩ := checked pass
  exact (Flow.checked (all t schedule)).1

theorem closed (pass : check before a b after = some clean) (schedule : Shuffle a b t)
    (seen : Observe (program before t after clean).plan xs true) :
    Owner.ClosedRun xs :=
  E.Program.closed (accepted pass schedule) seen

-- 外部给出的调度也要核对两臂，不能只把它当作某个可通过的串行程序。
def instantiate (before : Code) (a b : List Event) (t : List Tagged) (after : Code) :
    Option Code := do
  let clean ← check before a b after
  if Shuffle a b t then some (program before t after clean) else none

theorem instantiated {c : Code} (ok : instantiate before a b t after = some c) :
    Shuffle a b t ∧ Flow.check c = some c.plan ∧ E.Program.check c.program = some c.plan := by
  obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · rename_i order
    cases eq
    obtain ⟨_,_,_,all⟩ := checked pass
    exact ⟨order,all t order,accepted pass order⟩
  · contradiction

end SHITalgebra.E.Dep.Flow.Parallel
