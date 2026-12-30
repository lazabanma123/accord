import Accord.Proof.OperandSafetyLoop
import Accord.Proof.OperandSafetyLocal
import Accord.Proof.OperandSafetyFields
import Accord.Proof.OperandSafetyBranches

/-! 把调用点条件送到包含失败指令的真实控制路径上。普通返回也经过同一份检查。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {a f g : Frame}
  {op : Op} {xs ys : List Op} {d : Nat} {sub : ChildProof} {c : Code} {out : Option Exit}
  {r : Claim} {q : List (Row × Op)}

def Ready (ps : Array Procedure) (t : Table) (r : Claim) (q : List (Row × Op)) :=
  ∀ ⦃s op⦄, (s,op) ∈ q → need s op ∧ ValidSite ps t s op ∧
    (delivers r.result (s,op)) ∧ (r.branch → gives t (s,op)) ∧
    Origin.Listed ps op ∧ Fields t s op

structure Returns (ps : Array Procedure) (t : Table) (r : Claim) (f : Frame) : Prop where
  raw : Raw ps t f
  result : ∀ v, f.result = some v → Holds ps t r.result v
  branch : r.branch → Pair t.tag f

def Live (ps : Array Procedure) (t : Table) (r : Claim) (s : Row) (f : Frame) :=
  Matches ps t s f ∧ Returns ps t r f

def Move (ps : Array Procedure) (t : Table) (d : Nat) (sub : ChildProof) :=
  ∀ ⦃s a f g op⦄, Tracked a f → Matches ps t s f → Raw ps t f → ValidSite ps t s op →
    Origin.Listed ps op → Fields t s op → Route ps d sub f op → step ps d f op = .ok g →
    Matches ps t (advance ps t s op) g ∧ Raw ps t g

def Arrives (ps : Array Procedure) (t : Table) (r : Claim) (last : Option Row) (g : Frame)
    (out : Option Exit) :=
  Returns ps t r g ∧ (out = none → ∃ u, last = some u ∧ Matches ps t u g)

theorem Ready.append {l m} (h : Ready ps t r (l ++ m)) : Ready ps t r l ∧ Ready ps t r m :=
  ⟨fun _ _ x => h (List.mem_append_left _ x),fun _ _ x => h (List.mem_append_right _ x)⟩

theorem Live.clock (fit : Live ps t r s f) (ok : tick f = .ok g) : Live ps t r s g := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  refine ⟨⟨fit.1.stack,fit.1.vars,fit.1.entry,?_,fit.1.info.facts,
      fun _ _ hit => fit.1.info.guarded hit,fit.1.info.fresh⟩,
    Origin.Sourced.same fit.2.raw rfl rfl rfl rfl,fit.2.result,
    fun req _ _ _ _ _ hit => fit.2.branch req hit⟩
  have test := fit.1.info.test
  cases mark : s.test <;> rw [mark] at test <;> exact test

private theorem chosen {side} (fit : Matches ps t s f) (ok : popCond f = .ok (side,g)) :
    Locals ps t (selected t s side).vars f := by
  unfold selected
  dsimp only
  split
  · rename_i x n k y mark held
    split
    · rename_i yes
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨⟨e,rfl⟩,rfl⟩ := yes
      subst side
      have test := fit.info.test
      rw [mark] at test
      obtain ⟨a,vs,src,stk⟩ := test
      have eq : a = t.tag := by
        by_cases diff : a = t.tag
        · exact diff
        simp [popCond,popInt,pop,stk,diff] at ok
        cases ok
      subst a
      intro i m mem v hit
      rcases List.mem_cons.mp mem with h|h
      · cases h; exact fit.info.guarded held src hit
      exact fit.vars h hit
    exact fit.vars
  exact fit.vars

theorem Live.test {b} (fit : Live ps t r s f) (ok : popCond f = .ok (b,g)) :
    Live ps t r (selected t s b) g := by
  have vars := chosen fit.1 ok
  have h := fit.1.stack.tail
  unfold popCond at ok
  obtain ⟨⟨n,rest⟩,pop,eq⟩ := bind_ok ok
  cases eq
  have raw := Origin.Sourced.integer fit.2.raw pop
  cases stk : f.stack with
  | nil => simp [popInt,Run.pop,stk] at pop; contradiction
  | cons v vs =>
    cases v <;> simp only [popInt,Run.pop,stk,pure_bind] at pop <;> try contradiction
    cases pop
    rw [stk] at h
    exact ⟨⟨h,vars,by simp [selected],trivial,by simp [Active.Knows,selected],
      by simp [selected],fit.1.info.fresh⟩,raw,fit.2.result,
      fun req _ _ _ _ _ hit => fit.2.branch req hit⟩

private theorem update (start : Tracked a f) (fit : Live ps t r s f)
    (required : delivers r.result (s,op)) (route : Route ps d sub f op)
    (ok : step ps d f op = .ok g) : ∀ v, g.result = some v → Holds ps t r.result v := by
  intro v val
  by_cases ret : op = .ret
  · subst op
    by_cases unknown : r.result = .opaque
    · rw [unknown]; trivial
    have top : s.top = r.result := by simpa [delivers,unknown] using required
    obtain ⟨w,tail,stk,holds⟩ := fit.1.stack.top (s := s) (f := f) top unknown
    simp only [step,executeOp,pop,stk,pure_bind] at ok
    cases ok
    cases val
    exact holds
  exact fit.2.result v ((result_kept start route ok ret).symm.trans val)

private theorem through (next : Route.Children ps d sub) (move : Move ps t d sub)
    (start : Tracked a f) (fit : Live ps t r s f)
    (pass : Ready ps t r (block ps t s (xs ++ ys)).sites)
    (run : Drive.runOps tick (step ps d) xs f = .ok g) :
    ∃ u, Live ps t r u g ∧ Ready ps t r (block ps t u ys).sites ∧
      (block ps t s (xs ++ ys)).post = (block ps t u ys).post := by
  unfold Drive.runOps at run
  induction xs generalizing s f with
  | nil =>
    simp at run
    cases run
    exact ⟨s,fit,pass,rfl⟩
  | cons op xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,one,rest⟩ := bind_ok run
    obtain ⟨_,clock,ran⟩ := bind_ok one
    rw [List.cons_append,block] at pass ⊢
    obtain ⟨_,safe,req,pair,whereAt,fields⟩ := pass (List.mem_cons_self)
    have tracked := start.clock clock
    obtain ⟨route,kept⟩ := inspect_step op tracked next
    have h := fit.clock clock
    obtain ⟨post,raw⟩ := move tracked h.1 h.2.raw safe whereAt fields route ran
    exact ih (s := advance ps t s op) (kept _ ran)
      ⟨post,raw,update tracked h req route ran,
        fun yes => pair_step tracked h.1 route ran (h.2.branch yes) (pair yes)⟩
      (fun _ _ x => pass (List.mem_cons_of_mem _ x)) rest

private theorem doneBlock (next : Route.Children ps d sub) (move : Move ps t d sub)
    (start : Tracked a f) (fit : Live ps t r s f)
    (pass : Ready ps t r (block ps t s xs).sites)
    (run : Drive.runOps tick (step ps d) xs f = .ok g) :
    Arrives ps t r (block ps t s xs).post g none := by
  obtain ⟨u,h,_,eq⟩ := through (ys := []) next move start fit (by simpa) run
  simp only [List.append_nil,block] at eq
  exact ⟨h.2,fun _ => ⟨u,eq,h.1⟩⟩

theorem Arrives.normal {last : Option Row} (h : Arrives ps t r last g none) :
    Live ps t r (last.getD {}) g := by
  obtain ⟨u,eq,fit⟩ := h.2 rfl
  rw [eq]
  exact ⟨fit,h.1⟩

private theorem condition {b} {body : Code}
    (next : Route.Children ps d sub) (move : Move ps t d sub)
    (start : Tracked a f) (fit : Live ps t r s f)
    (pass : Ready ps t r (block ps t (header ps t s xs body) xs).sites)
    (test : Drive.testCond tick popCond (step ps d) xs f = .ok (b,g)) :
    Live ps t r (header ps t s xs body) g := by
  unfold Drive.testCond at test
  obtain ⟨_,clk,rest⟩ := bind_ok test
  obtain ⟨_,ran,pop⟩ := bind_ok rest
  have atHead : Live ps t r (header ps t s xs body) f := ⟨fit.1.headerStart ..,fit.2⟩
  have done := doneBlock next move (start.clock clk) (atHead.clock clk) pass ran
  obtain ⟨u,eq,holds⟩ := done.2 rfl
  refine ⟨headerTest eq holds ?_,(done.normal.test pop).2⟩
  unfold popCond at pop
  obtain ⟨⟨_,_⟩,one,post⟩ := bind_ok pop
  cases post
  rw [popInt_shape one]

theorem Arrives.merge {l m : Option Row}
    (hit : Arrives ps t r l g out ∨ Arrives ps t r m g out) :
    Arrives ps t r (Accord.OperandSafety.Calls.merge l m) g out := by
  rcases hit with h|h
  · refine ⟨h.1,fun eq => ?_⟩
    obtain ⟨u,rfl,fit⟩ := h.2 eq
    cases m
    · exact ⟨u,rfl,fit⟩
    refine ⟨_,rfl,local_only ?_ fun yes => fit.info.fresh (Bool.and_eq_true_iff.mp yes).1⟩
    exact fun _ _ mem => fit.vars (List.mem_filter.mp mem).1
  · refine ⟨h.1,fun eq => ?_⟩
    obtain ⟨u,rfl,fit⟩ := h.2 eq
    cases l
    · exact ⟨u,rfl,fit⟩
    refine ⟨_,rfl,local_only ?_ fun yes => fit.info.fresh (Bool.and_eq_true_iff.mp yes).2⟩
    exact fun _ _ mem => fit.vars (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)

theorem visit (next : Route.Children ps d sub) (move : Move ps t d sub)
    (start : Tracked a f) (run : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fit : Live ps t r s f) (pass : Ready ps t r (scan ps t s c).sites) :
    Arrives ps t r (scan ps t s c).post g out := by
  induction run generalizing s with
  | block run =>
    rw [scan] at pass ⊢
    exact doneBlock next move start fit pass run
  | exit => exact ⟨fit.2,by simp⟩
  | next clk left clk' _ first last =>
    rw [scan] at pass ⊢
    have mid := (Walk.visit next (start.clock clk) left).last
    have h := first (start.clock clk) (fit.clock clk) pass.append.1
    exact last (mid.clock clk') (h.normal.clock clk') pass.append.2
  | skip clk _ first =>
    rw [scan] at pass
    exact ⟨(first (start.clock clk) (fit.clock clk) pass.append.1).1,by simp⟩
  | left cond clk _ first =>
    rw [scan] at pass ⊢
    exact Arrives.merge (.inl (first ((start.test cond).clock clk)
      ((fit.test cond).clock clk) pass.append.1))
  | right cond clk _ last =>
    rw [scan] at pass ⊢
    exact Arrives.merge (.inr (last ((start.test cond).clock clk)
      ((fit.test cond).clock clk) pass.append.2))
  | done cond =>
    rw [scan] at pass ⊢
    have h := condition next move start fit pass.append.1 cond
    exact ⟨h.2,fun _ => ⟨_,rfl,h.1⟩⟩
  | stop cond clk body first =>
    rw [scan] at pass ⊢
    have h := condition next move start fit pass.append.1 cond
    have mid := (Walk.condition next start cond).last
    have k := first (mid.clock clk) (h.clock clk) pass.append.2
    exact ⟨k.1,fun _ => ⟨_,rfl,headerBack body.path (by simp) k.2⟩⟩
  | ret cond clk _ first =>
    rw [scan] at pass
    have h := condition next move start fit pass.append.1 cond
    have mid := (Walk.condition next start cond).last
    exact ⟨(first (mid.clock clk) (h.clock clk) pass.append.2).1,by simp⟩
  | again cond clk body back _ first rest =>
    have check := pass
    rw [scan] at check
    have h := condition next move start fit check.append.1 cond
    have mid := (Walk.condition next start cond).last
    have k := first (mid.clock clk) (h.clock clk) check.append.2
    have last := (Walk.visit next (mid.clock clk) body).last
    have resume := headerBack body.path (by rcases back with rfl|rfl <;> simp) k.2
    have restFit := rest last ⟨resume,k.1⟩ (by rw [scan,header_again]; exact check)
    rw [scan,header_again] at restFit
    rw [scan]
    exact restFit

theorem before (next : Route.Children ps d sub) (move : Move ps t d sub)
    (start : Tracked a f) (site : Before ps d c f op g)
    (fit : Live ps t r s f) (pass : Ready ps t r (scan ps t s c).sites) :
    ∃ u, Matches ps t u g ∧ need u op ∧ ValidSite ps t u op ∧ Raw ps t g := by
  induction site generalizing s with
  | clock clk _ ih => exact ih (start.clock clk) (fit.clock clk) pass
  | block eq run clk =>
    rw [eq,scan] at pass
    obtain ⟨u,h,tail,_⟩ := through next move start fit pass run
    rw [block] at tail
    have req := tail List.mem_cons_self
    exact ⟨u,(h.clock clk).1,req.1,req.2.1,(h.clock clk).2.raw⟩
  | first _ ih =>
    rw [scan] at pass
    exact ih start fit pass.append.1
  | next actual _ ih =>
    rw [scan] at pass
    have last := (Walk.trace next start actual).last
    obtain ⟨_,clk,run⟩ := actual
    have h := visit next move (start.clock clk) run (fit.clock clk) pass.append.1
    exact ih last h.normal pass.append.2
  | branch cond _ ih =>
    rw [scan] at pass
    split at ih
    · rename_i yes
      rw [yes] at cond
      exact ih (start.test cond) (fit.test cond) pass.append.1
    rename_i no
    rw [Bool.eq_false_iff.mpr no] at cond
    exact ih (start.test cond) (fit.test cond) pass.append.2
  | @test _ _ ops _ _ body clk _ ih =>
    rw [scan] at pass
    have atHead : Live ps t r (header ps t s ops body) _ := ⟨fit.1.headerStart ..,fit.2⟩
    exact ih (start.clock clk) (atHead.clock clk) (by rw [scan]; exact pass.append.1)
  | body cond _ ih =>
    rw [scan] at pass
    have h := condition next move start fit pass.append.1 cond
    exact ih (Walk.condition next start cond).last h pass.append.2
  | again cond body back _ ih =>
    rw [scan] at pass
    have h := condition next move start fit pass.append.1 cond
    have mid := (Walk.condition next start cond).last
    have last := (Walk.trace next mid body).last
    obtain ⟨_,clk,run⟩ := body
    have k := visit next move (mid.clock clk) run (h.clock clk) pass.append.2
    have resume := headerBack run.path (by rcases back with rfl|rfl <;> simp) k.2
    exact ih last ⟨resume,k.1⟩ (by rw [scan,header_again]; exact pass)

end Accord.Run.Entry.Operand.Call
