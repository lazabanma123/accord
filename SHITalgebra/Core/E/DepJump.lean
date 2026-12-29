import SHITalgebra.Core.E.DepFlow
import SHITalgebra.Core.Control.Jump

/-! 将带创建来源的二臂循环编为已有的 E 片段。只让回边进入 loop，
break 和条件为假的路径在循环之外汇合。 -/
namespace SHITalgebra.E.Dep.Flow.Jumps
open Owner
open Renew (Cmd Cursor OK)

structure Loop where
  test : List Cmd
  before : List Cmd
  arms : Bool → List Cmd
  dest : Bool → Jump.Flow
  after : List Cmd

def Loop.erase (p : Loop) : Jump.Loop where
  test := p.test.map Cmd.instr
  before := p.before.map Cmd.instr
  arms b := ⟨(p.arms b).map Cmd.instr,p.dest b⟩
  after := p.after.map Cmd.instr

-- 保留创建事件的分配来源。作用域清理只会生成 free。
def releases (env : Env) (names : List Name) : List Cmd :=
  (cleanup env names).filterMap fun
    | .free x => some (.free x)
    | _ => none

theorem erased_releases (env : Env) (names : List Name) :
    (releases env names).map Cmd.instr = cleanup env names := by
  unfold releases
  induction names generalizing env with
  | nil => rfl
  | cons x xs ih =>
    rw [cleanup]
    cases env x with
    | none => exact ih env
    | some => simp [Cmd.instr,ih]

private def scope (env : Env) (body : List Cmd) (locals : List Name) : Option (List Cmd) := do
  let (mid,_) ← lower env (body.map Cmd.instr)
  return body ++ releases mid locals

private theorem erased_scope {env : Env} {body out : List Cmd} {locals : List Name}
    (pass : scope env body locals = some out) :
    withCleanup env (body.map Cmd.instr) locals = some (out.map Cmd.instr) := by
  obtain ⟨⟨mid,ops⟩,step,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  simp [withCleanup,step,erased_releases]

def edge (p : Loop) (env : Env) (b : Bool) : Option (List Cmd) := do
  let (mid,_) ← lower env (p.before.map Cmd.instr)
  let inner ← scope mid (p.arms b) (bindings ((p.arms b).map Cmd.instr))
  let rest := if p.dest b = .fallthrough then p.after else []
  let outer ← scope env (p.before ++ inner ++ rest) (bindings ((p.before ++ rest).map Cmd.instr))
  return outer ++ (if p.dest b = .breakLoop then [] else p.test)

variable {p : Loop} {env : Env} {b : Bool} {cmds : List Cmd} {xs ys : List Instr}

theorem erased_edge (pass : edge p env b = some cmds) :
    Jump.edge p.erase env b = some (cmds.map Cmd.instr) := by
  obtain ⟨⟨mid,ops⟩,step,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨inner,first,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨outer,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have final := erased_scope last
  cases dest : p.dest b <;>
    simp [List.map_append,dest] at final <;>
    simp [Jump.edge,Loop.erase,step,Owner.block,erased_scope first,dest,final]

-- 选取一个目的地的所有臂。只有两臂都不去这里时才生成空块。
def pick (go : Bool → Bool) (ops : Bool → List Cmd) : Code :=
  if go true then
    if go false then .branch (.block (ops true)) (.block (ops false)) else .block (ops true)
  else if go false then .block (ops false) else .block []

private theorem block_obs {cs : List Cmd} :
    Observe (Code.block cs).plan xs true ↔ xs = cs.map Cmd.instr := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .done

private theorem branch_obs {l r : Code} :
    Observe (Code.branch l r).plan xs true ↔ Observe l.plan xs true ∨ Observe r.plan xs true := by
  constructor
  · intro h; cases h with
    | left one => exact .inl one
    | right one => exact .inr one
  · exact Or.rec Observe.left Observe.right

theorem picked {go : Bool → Bool} {ops : Bool → List Cmd} :
    Observe (pick go ops).plan xs true ↔
      (∃ i, go i = true ∧ xs = (ops i).map Cmd.instr) ∨ ((∀ i, go i = false) ∧ xs = []) := by
  cases a : go true <;> cases d : go false <;>
    simp [pick,a,d,Bool.exists_bool,Bool.forall_bool,branch_obs,block_obs,or_comm]

def stops (p : Loop) (i : Bool) : Bool := decide (p.dest i = .breakLoop)
def back (p : Loop) (ops : Bool → List Cmd) := pick (fun i => !stops p i) ops
def exit (p : Loop) (ops : Bool → List Cmd) : Code := .branch (.block []) (pick (stops p) ops)
def rounds (p : Loop) (ops : Bool → List Cmd) : Code := .seq (.loop (back p ops)) (exit p ops)

variable {ops : Bool → List Cmd}

theorem exit_iff : Observe (exit p ops).plan xs true ↔
    xs = [] ∨ ∃ i, p.dest i = .breakLoop ∧ xs = (ops i).map Cmd.instr := by
  rw [exit,branch_obs,block_obs,picked]
  simp only [List.map_nil,stops,decide_eq_true_eq]
  exact ⟨fun h => h.elim Or.inl (fun d => d.elim Or.inr (fun e => .inl e.2)),
    fun h => h.imp_right Or.inl⟩

def Generated (p : Loop) (env : Env) (ops : Bool → List Cmd) : Prop :=
  ∀ i, edge p env i = some (ops i)

theorem trace_observed (gen : Generated p env ops) (choices : List Bool) :
    ∃ code, Jump.trace p.erase env choices = some code ∧ Observe (rounds p ops).plan code true := by
  induction choices with
  | nil => exact ⟨[],rfl,.next .stop (.left .done)⟩
  | cons i is ih =>
    have one := erased_edge (gen i)
    by_cases stop : p.dest i = .breakLoop
    · refine ⟨_,(Jump.break_stops (p := p.erase) (b := i) stop env is).trans one,?_⟩
      exact .next .stop (exit_iff.mpr (.inr ⟨i,stop,rfl⟩))
    obtain ⟨tail,rest,obs⟩ := ih
    have take : Observe (back p ops).plan ((ops i).map Cmd.instr) true :=
      picked.mpr (.inl ⟨i,by simp [stops,stop],rfl⟩)
    refine ⟨(ops i).map Cmd.instr ++ tail,?_,?_⟩
    · rw [Jump.trace,one]
      have ne : (p.erase.arms i).flow ≠ .breakLoop := stop
      simp [ne,rest]
    cases obs with
    | next front last =>
      rw [← List.append_assoc]
      exact .next (.again take front) last

private theorem trace_of_rounds (gen : Generated p env ops)
    (steps : Observe (.loop (back p ops).plan) xs true) (last : Observe (exit p ops).plan ys true) :
    ∃ choices, Jump.trace p.erase env choices = some (xs ++ ys) := by
  generalize eq : Plan.loop (back p ops).plan = current at steps
  generalize done : true = full at steps
  induction steps <;> cases eq <;> cases done
  · rcases exit_iff.mp last with rfl | ⟨i,stop,rfl⟩
    · exact ⟨[],rfl⟩
    · exact ⟨[i],(Jump.break_stops (p := p.erase) (b := i) stop env []).trans (erased_edge (gen i))⟩
  · rename_i take _ _ ih
    obtain ⟨tail,rest⟩ := ih rfl rfl
    rcases picked.mp take with ⟨i,go,rfl⟩ | ⟨_,rfl⟩
    · have ne : (p.erase.arms i).flow ≠ .breakLoop := by
        simpa [stops,Loop.erase] using go
      refine ⟨i :: tail,?_⟩
      rw [Jump.trace,erased_edge (gen i)]
      simp [ne,rest,List.append_assoc]
    · exact ⟨tail,rest⟩

theorem trace_iff (gen : Generated p env ops) :
    Observe (rounds p ops).plan xs true ↔ ∃ choices, Jump.trace p.erase env choices = some xs := by
  constructor
  · intro h
    cases h with
    | next steps last => exact trace_of_rounds gen steps last
  · rintro ⟨choices,e⟩
    obtain ⟨_,run,seen⟩ := trace_observed gen choices
    exact Option.some.inj (run.symm.trans e) ▸ seen

-- 首次条件只检查一次。内外清理均依据实际判断点的所有者环境生成。
def compile (s : Cursor) (p : Loop) : Option (Cursor × Code) := do
  let head ← Renew.run s p.test
  let l ← edge p head.frame.env true
  let r ← edge p head.frame.env false
  let body := rounds p (fun i => if i then l else r)
  let out ← build head body
  return (out,.seq (.block p.test) body)

variable {s u : Cursor} {c : Code}

theorem compiled (pass : compile s p = some (u,c)) :
    ∃ head ops, Renew.run s p.test = some head ∧ Generated p head.frame.env ops ∧
      build head (rounds p ops) = some u ∧ c = .seq (.block p.test) (rounds p ops) := by
  obtain ⟨head,start,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨l,left,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨r,right,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨out,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨head,(fun i => if i then l else r),start,by intro i; cases i <;> assumption,last,rfl⟩

theorem accepted (pass : compile s p = some (u,c)) : build s c = some u := by
  obtain ⟨head,_,start,_,last,rfl⟩ := compiled pass
  exact seq_iff.mpr ⟨head,start,last⟩

-- 零轮决定出口帧。回边与出口的依赖信息可以不同。
theorem verified (initial : OK s) (pass : compile s p = some (u,c)) :
    E.build s.frame c.program = some (u.frame,c.plan) ∧
      s.frame.checkJumps p.erase = some u.frame := by
  refine ⟨(Flow.verified initial (accepted pass)).2,?_⟩
  obtain ⟨head,ops,start,gen,last,_⟩ := compiled pass
  obtain ⟨first,good⟩ := Renew.advanced initial start
  have typed := (E.verified (Flow.verified good last).2).2
  have align : head.frame = u.frame := by
    obtain ⟨mid,zero,post⟩ := typed (ops := []) (.next .stop (.left .done))
    have eq : head.frame.advance [] = some head.frame := Frame.advance_iff.mpr rfl
    exact (Option.some.inj (eq.symm.trans zero)).trans (post rfl)
  rw [← align,Frame.all_traces_iff]
  refine ⟨first,fun choices => ?_⟩
  obtain ⟨code,trace,seen⟩ := trace_observed gen choices
  obtain ⟨mid,step,post⟩ := typed seen
  exact Option.bind_eq_some_iff.mpr ⟨code,trace,by rw [step,post rfl,align]⟩

theorem execution_iff (initial : OK s) (pass : compile s p = some (u,c)) :
    Observe c.plan xs true ↔ ∃ choices code, Jump.trace p.erase u.frame.env choices = some code ∧
      xs = p.erase.test ++ code := by
  obtain ⟨head,ops,start,gen,_,rfl⟩ := compiled pass
  have first := (Frame.checkJumps_iff.mp (verified initial pass).2).1
  have align := Option.some.inj ((Renew.advanced initial start).1.symm.trans first)
  rw [← align]
  constructor
  · intro seen
    cases seen with
    | next front rest =>
      cases front
      obtain ⟨choices,trace⟩ := (trace_iff gen).mp rest
      exact ⟨choices,_,trace,rfl⟩
  · rintro ⟨choices,code,trace,rfl⟩
    exact .next .done ((trace_iff gen).mpr ⟨choices,trace⟩)

theorem execution (initial : OK s) (pass : compile s p = some (u,c)) (choices : List Bool) :
    ∃ code, Jump.trace p.erase u.frame.env choices = some code ∧
      Observe c.plan (p.erase.test ++ code) true := by
  obtain ⟨code,trace,_⟩ := Frame.trace_checked (verified initial pass).2 choices
  exact ⟨code,trace,(execution_iff initial pass).mpr ⟨choices,code,trace,rfl⟩⟩

theorem prefix_sound {h : Heap} {choices : List Bool} (initial : OK s)
    (pass : compile s p = some (u,c)) (wf : NoFuture h) (entry : project h = s.frame.table)
    (run : Jump.trace p.erase u.frame.env choices = some xs) (pre : ys <+: p.erase.test ++ xs) :
    ∃ m k, Result s m h k ys ∧ Bundle.Valid m.links (project k) := by
  obtain ⟨_,eq,seen⟩ := execution initial pass choices
  cases Option.some.inj (eq.symm.trans run)
  exact Flow.prefix_sound initial (accepted pass) wf entry seen pre

-- 前段可以交接活资源。后段检查一次，必须能接住条件为假和每条 break。
def check (before : Code) (p : Loop) (after : Code) : Option Code := do
  let s ← build emptyState before
  let (u,c) ← compile s p
  let out ← build u after
  let whole := Code.seq before (.seq c after)
  if same Frame.start out.frame (names whole.program) then some whole else none

variable {before after whole : Code}

theorem checked (pass : check before p after = some whole) :
    Flow.check whole = some whole.plan ∧
    ∃ s u c, build emptyState before = some s ∧ compile s p = some (u,c) ∧
      whole = .seq before (.seq c after) := by
  obtain ⟨start,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨out,j⟩,step,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨last,final,eq⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i emptyExit
  cases eq
  have path := seq_iff.mpr ⟨start,first,seq_iff.mpr ⟨out,accepted step,final⟩⟩
  exact ⟨by simp [Flow.check,path,emptyExit],start,out,j,first,step,rfl⟩

theorem closed (pass : check before p after = some whole)
    (front : Observe before.plan xs true) (tail : Observe after.plan ys true) (choices : List Bool) :
    E.Program.check whole.program = some whole.plan ∧
    ∃ start out code k, build emptyState before = some start ∧
      start.frame.checkJumps p.erase = some out ∧ Jump.trace p.erase out.env choices = some code ∧
      Owner.run (xs ++ ((p.erase.test ++ code) ++ ys)) = some (empty,k) ∧ NoFuture k ∧
      (∀ z, k.data z = none) ∧
      ∀ z gen, ReturnBalance.created {} k z gen = ReturnBalance.freed {} k z gen := by
  obtain ⟨ok,s,u,c,first,step,rfl⟩ := checked pass
  have initial := (Flow.verified empty_ok first).1
  obtain ⟨code,run,seen⟩ := execution initial step choices
  obtain ⟨k,finish⟩ := Flow.closed ok (.next front (.next seen tail))
  exact ⟨(Flow.checked ok).1,s,u.frame,code,k,first,(verified initial step).2,run,finish⟩

end SHITalgebra.E.Dep.Flow.Jumps
