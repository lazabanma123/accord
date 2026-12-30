import Accord.Proof.AccessReturn
import Accord.Proof.OriginSound

/-! 从父过程递归到实际进入的每个子帧。调用返回时恢复可见名字的独占性，
    并逐槽保留整个调用期间未移交的对象。 -/
namespace Accord.Run.Access
open Physical Acceptance Lower

variable {code : CheckedProcedures} {ps : Array Procedure} {d : Nat} {sub next : ChildProof}
    {op : Op} {root f g t : Frame} {xs : List Op} {e : String} {ms : List Passing}

theorem blank {f : Frame} (env : f.env = SHITalgebra.Owner.empty) (bundle : f.bundle = none) :
    Valid ms f := by
  constructor
  · simp [env,SHITalgebra.Owner.empty]
  · simp [env,SHITalgebra.Owner.empty]
  · simp [Fields,bundle]

theorem loaded {name args n} (read : Route.Loaded f g n name args) (h : Valid ms f) :
    Keeps ms f g := by
  obtain ⟨_,_,_,args,pop,_⟩ := read
  rw [pop_shape pop,popArgs_shape args]
  exact h.same rfl rfl rfl rfl

theorem Valid.stamped (hv : Valid ms f) (label : String) : Keeps ms f (stamp f label) :=
  hv.same rfl rfl rfl rfl

def Preserves (ms : List Passing) (f : Frame) (r : Check Frame) :=
  ∀ ⦃out⦄, r = .ok out → Keeps ms f out

def Children (ps : Array Procedure) (d : Nat) (sub next : ChildProof) :=
  ∀ ⦃p s⦄, sub p s → Valid p.modes s →
    next p s ∧ Preserves p.modes s (executeCode ps (d+1) p.code s)

theorem route (ih : Children code.items d sub next) (bound : Tracked root f)
    (h : Valid ms f) (r : Route code.items d sub f op) (allow : respects ms [] op) :
    Route code.items d next f op ∧ Preserves ms f (step code.items d f op) := by
  cases r with
  | basic plain =>
    exact ⟨.basic plain,fun _ ok => (bound.local_access plain ok).2.2 h allow⟩
  | refused err reject =>
    refine ⟨.refused err reject,?_⟩
    intro _ ok
    unfold step at ok
    rw [reject] at ok
    contradiction
  | partialApp name args caller popped save =>
    refine ⟨.partialApp name args caller popped save,?_⟩
    intro _ ok
    unfold step at ok
    rw [save] at ok
    cases ok
    have k := loaded popped h
    exact k.trans (k.valid.same rfl rfl rfl rfl)
  | invoke pick room modes entry mix called proof handoff =>
    have accepted := (Bool.and_eq_true _ _).mp (code.access _ (Array.mem_of_find?_eq_some pick))
    have send := accepted.1
    rw [← modes] at send
    have permit := Access.permit allow
    have base := entered h permit entry
    rw [modes] at base
    obtain ⟨cert,post⟩ := ih proof (base.stamped _).valid
    refine ⟨.invoke pick room modes entry mix called cert handoff,?_⟩
    intro out ok
    unfold step at ok
    rw [called] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨_,pass,rfl,hand⟩ := handoff done out ran res
    have subrun := post ran
    have child := (base.stamped _).trans subrun
    rw [← modes] at child
    have last := returned bound.toWithin h permit entry send child pass hand
    exact last.trans (last.valid.same rfl rfl rfl rfl)
  | apply pick room read plain called proof handoff =>
    obtain ⟨args,ix,popped,exactSize,filled⟩ := read
    have start := Route.spread_shape filled
    obtain ⟨cert,_⟩ := ih proof (blank plain.1 (by rw [start]))
    refine ⟨.apply pick room ⟨args,ix,popped,exactSize,filled⟩ plain called cert handoff,?_⟩
    intro _ ok
    unfold step at ok
    rw [called] at ok
    obtain ⟨_,_,res⟩ := bind_ok ok
    obtain ⟨_,_,eq⟩ := bind_ok res
    cases eq
    have k := loaded popped h
    exact k.trans (k.valid.same rfl rfl rfl rfl)


theorem Valid.clock (h : Valid ms f) (ticked : tick f = .ok g) : Keeps ms f g := by
  unfold tick at ticked
  split at ticked
  · contradiction
  cases ticked
  exact h.same rfl rfl rfl rfl

theorem Valid.test {c} (h : Valid ms f) (taken : popCond f = .ok (c,g)) : Keeps ms f g := by
  unfold popCond at taken
  obtain ⟨⟨_,_⟩,pop,eq⟩ := bind_ok taken
  cases eq
  rw [popInt_shape pop]
  exact h.same rfl rfl rfl rfl

theorem walk (ih : Children code.items d sub next)
    (w : Walk code.items d sub root f xs t) (h : Valid ms f)
    (allowed : ∀ op ∈ xs, respects ms [] op) :
    Walk code.items d next root f xs t ∧ Keeps ms f t := by
  induction w with
  | nil start => exact ⟨.nil start,h.same rfl rfl rfl rfl⟩
  | clock tracked ticked _ tail =>
    have one := h.clock ticked
    obtain ⟨steps,last⟩ := tail one.valid allowed
    exact ⟨.clock tracked ticked steps,one.trans last⟩
  | test tracked cond _ tail =>
    have one := h.test cond
    obtain ⟨steps,last⟩ := tail one.valid allowed
    exact ⟨.test tracked cond steps,one.trans last⟩
  | one tracked call ok _ tail =>
    obtain ⟨proof,post⟩ := route ih tracked h call (allowed _ (by simp))
    have one := post ok
    obtain ⟨steps,last⟩ := tail one.valid (fun op m => allowed op (List.mem_cons_of_mem _ m))
    exact ⟨.one tracked proof ok steps,one.trans last⟩

theorem allowed {p : Procedure} (mem : p ∈ code.items) :
    p.code.allOps (respects p.modes []) :=
  ((Bool.and_eq_true _ _).mp (code.access p mem)).2

theorem stop {entry} {p : Procedure} (mem : p ∈ code.items) (ih : Children code.items d sub next)
    (bound : Tracked root f) (h : Valid p.modes f) (cut : Stop code.items d sub entry f p.code xs e) :
    Stop code.items d next entry f p.code xs e := by
  cases cut with
  | clock failed => exact .clock failed
  | test failed => exact .test failed
  | limit => exact .limit
  | op pre size call failed place =>
    exact .op pre size (route ih bound h call (pre.allOps (allowed mem) _ (by simp))).1 failed place

theorem paired {p : Procedure} {ys} (mem : p ∈ code.items) (ih : Children code.items d sub next)
    (run : Paired code.items d sub f t xs ys) (h : Valid p.modes f)
    (path : ExecutionPrefix p.code xs) :
    Paired code.items d next f t xs ys ∧ Keeps p.modes f t := by
  have safe := path.allOps (allowed mem)
  obtain ⟨allSteps,done⟩ := walk ih run.walk h safe
  refine ⟨⟨allSteps,run.ports,?_⟩,done⟩
  intro pre post eq
  obtain ⟨mid,d,zs,before,after,cut⟩ := run.split pre post eq
  rw [eq] at safe
  obtain ⟨left,hm⟩ := walk ih before h (fun op m => safe op (List.mem_append_left _ m))
  have right := (walk ih after hm.valid (fun op m => safe op (List.mem_append_right _ m))).1
  exact ⟨mid,d,zs,left,right,cut⟩


end Accord.Run.Access
