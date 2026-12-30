import Accord.Proof.OriginStep
import Accord.Proof.PortEntry

/-! 从已装入的实参和已弹出的函数值确定子过程入口。
    调用若中断，仍保留子证明，不要求先得到成功返回。 -/
namespace Accord.Run.Origin
open Physical Acceptance PortScan

variable {ps : Array Procedure} {d : Nat} {sub next : ChildProof} {op : Op}
    {root f g t : Frame} {xs : List Op} {e : String}

def Preserves (ps : Array Procedure) (r : Check Frame) :=
  ∀ ⦃out⦄, r = .ok out → Sourced ps out

def Children (ps : Array Procedure) (d : Nat) (sub next : ChildProof) :=
  ∀ ⦃p s⦄, sub p s → Prepared p s → Sourced ps s →
    next p s ∧ Preserves ps (executeCode ps (d+1) p.code s)

/-- 直接调用从实参计算入口。动态调用从闭包的实际来源取得空帧证明。
    若仅部分应用，原目标不变，参数附在此前的捕获环境之后。 -/
theorem route (audit : PortScan.audit ps) (ih : Children ps d sub next) (h : Sourced ps f)
    (r : Route ps d sub f op) :
    Route ps d next f op ∧ (Listed ps op → Preserves ps (step ps d f op)) := by
  cases r with
  | basic plain =>
    exact ⟨.basic plain,fun atOp _ ok => h.basic atOp plain ok⟩
  | refused err reject =>
    refine ⟨.refused err reject,?_⟩
    intro _ _ ok
    unfold step at ok
    rw [reject] at ok
    contradiction
  | partialApp name args caller popped save =>
    refine ⟨.partialApp name args caller popped save,?_⟩
    intro _ _ ok
    unfold step at ok
    rw [save] at ok
    cases ok
    obtain ⟨source,bound,rest⟩ := h.loaded popped
    exact rest.pushed (.closure source bound)
  | invoke pick room modes entered mix called proof handoff =>
    obtain ⟨caller,child⟩ := h.entered entered
    obtain ⟨cert,post⟩ := ih proof (direct audit (Array.mem_of_find?_eq_some pick) modes mix)
      (child.same rfl rfl rfl rfl)
    refine ⟨.invoke pick room modes entered mix called cert handoff,?_⟩
    intro _ out ok
    unfold step at ok
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨_,pass,rfl,_⟩ := handoff done out ran res
    exact (caller.returned (post ran) pass).same rfl rfl rfl rfl
  | apply pick room read plain called proof handoff =>
    obtain ⟨args,ix,popped,filled⟩ := read
    obtain ⟨source,bound,caller⟩ := h.loaded popped
    have name := Array.find?_some pick
    simp only [beq_iff_eq] at name
    have pre := from_empty audit (Array.mem_of_find?_eq_some pick)
      (by rw [name]; exact source.checked) plain
    obtain ⟨cert,post⟩ := ih proof pre (Sourced.spread bound filled)
    refine ⟨.apply pick room ⟨args,ix,popped,filled⟩ plain called cert handoff,?_⟩
    intro _ _ ok
    unfold step at ok
    rw [called] at ok
    obtain ⟨_,ran,res⟩ := bind_ok ok
    obtain ⟨_,fin,eq⟩ := bind_ok res
    cases eq
    exact ⟨caller.stack.cons ((post ran).finished fin),caller.vars,caller.result,caller.trees⟩

theorem walk (audit : PortScan.audit ps) (ih : Children ps d sub next)
    (w : Walk ps d sub root f xs t) (h : Sourced ps f) (used : ∀ op ∈ xs, Listed ps op) :
    Walk ps d next root f xs t ∧ Sourced ps t := by
  induction w with
  | nil start => exact ⟨.nil start,h⟩
  | clock tracked ticked _ tail =>
    have kept := ticked
    unfold tick at kept
    split at kept
    · contradiction
    cases kept
    obtain ⟨steps,endAt⟩ := tail (h.same rfl rfl rfl rfl) used
    exact ⟨.clock tracked ticked steps,endAt⟩
  | test tracked cond _ tail =>
    have kept := cond
    unfold popCond at kept
    obtain ⟨⟨_,_⟩,one,eq⟩ := bind_ok kept
    cases eq
    obtain ⟨steps,endAt⟩ := tail (h.integer one) used
    exact ⟨.test tracked cond steps,endAt⟩
  | one tracked call ok _ tail =>
    obtain ⟨proof,post⟩ := route audit ih h call
    obtain ⟨steps,endAt⟩ := tail (post (used _ (by simp)) ok)
      (fun op m => used op (List.mem_cons_of_mem _ m))
    exact ⟨.one tracked proof ok steps,endAt⟩

theorem stop {code} (audit : PortScan.audit ps) (ih : Children ps d sub next)
    (cut : Stop ps d sub f code xs e) (h : Sourced ps f) : Stop ps d next f code xs e := by
  cases cut with
  | clock failed => exact .clock failed
  | test failed => exact .test failed
  | limit => exact .limit
  | op pre call failed => exact .op pre (route audit ih h call).1 failed

theorem paired {ys} (audit : PortScan.audit ps) (ih : Children ps d sub next)
    (run : Paired ps d sub f t xs ys) (h : Sourced ps f) (used : ∀ op ∈ xs, Listed ps op) :
    Paired ps d next f t xs ys ∧ Sourced ps t := by
  obtain ⟨allSteps,done⟩ := walk audit ih run.walk h used
  refine ⟨⟨allSteps,run.ports,?_⟩,done⟩
  intro pre post eq
  obtain ⟨mid,d,zs,before,after,cut⟩ := run.split pre post eq
  rw [eq] at used
  obtain ⟨left,hm⟩ := walk audit ih before h (fun op m => used op (List.mem_append_left _ m))
  have right := (walk audit ih after hm (fun op m => used op (List.mem_append_right _ m))).1
  exact ⟨mid,d,zs,left,right,cut⟩

end Accord.Run.Origin
