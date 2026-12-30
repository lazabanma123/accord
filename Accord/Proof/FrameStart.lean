import Accord.IR.FrameInputs
import Accord.Proof.OriginStep
import Accord.Proof.PortEntry

/-! 一份入口描述同时适用于主入口、整个直接调用表和函数值调用。
    普通参数从实际装入循环取得，默认堆的来源由对应的调用指令给出。 -/
namespace Accord.Run.Entry
open FrameInputs

structure Holds (s : State) (f : Frame) : Prop where
  heap : s.heap → f.env 0 = some 0
  vars : ∀ ⦃i⦄, i ∈ s.vars → i ∈ f.vars

def Initial (ps : Array Procedure) (p : Procedure) (f : Frame) :=
  Holds (FrameInputs.initial ps p) f

variable {ps : Array Procedure} {p : Procedure} {a b f : Frame}

theorem origin_main (main : p.name = "main") : Initial ps p f := by
  unfold Initial FrameInputs.initial
  simp [main]
  constructor <;> simp

private theorem fromArgs
    (heap : ¬PortScan.usesEmpty ps p.name →
      ps.all (fun q => q.code.allOps (grants p)) → f.env 0 = some 0)
    (values : ∀ i, i < p.arity → i < p.modes.length →
      ¬p.modes[i]?.any Passing.heap → i+1 ∈ f.vars) : Initial ps p f := by
  by_cases main : p.name = "main"
  · exact origin_main main
  unfold Initial FrameInputs.initial
  simp only [beq_iff_eq,main,↓reduceIte]
  constructor
  · simp only [Bool.and_eq_true]
    intro h
    exact heap (fun h' => by simpa [h'] using h.1) h.2
  intro j mem
  simp only [Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_filterMap,List.mem_range] at mem
  obtain ⟨i,lt,h⟩ := mem
  split at h
  · contradiction
  cases h
  exact values i (by omega) (by omega) (by assumption)

theorem origin_direct {args : List Input.Arg} {t : Token} {cols : Option (List (Nat × Ty))}
    {target slots}
    (listed : ∀ q, ps.all (fun r => r.code.allOps (grants q)) →
      grants q (.invoke t args target cols slots))
    (pick : ps.find? (·.name == t.text) = some p) (modes : args.map Prod.fst = p.modes)
    (mix : MixedInputs a b args (Cross p args cols)) :
    Initial ps p (stamp b s!"Call {p.name}") := by
  apply fromArgs
  · intro _ check
    have name := Array.find?_some pick
    simp only [beq_iff_eq] at name
    have shared : Cross p args cols := by
      simpa only [grants,name,bne_self_eq_false,Bool.false_or,Cross] using listed p check
    exact mix.root.trans (ite_eq_left shared)
  intro i _ lt no
  rw [←modes,List.length_map] at lt
  rw [←modes,List.getElem?_map,List.getElem?_eq_getElem lt] at no
  have h := mix.binding i args[i] (List.getElem?_eq_getElem lt)
  rw [Input.Bound,ite_eq_right (show ¬args[i].1.heap from no)] at h
  exact h.2.2

private abbrev Spread := Frame × Std.Legacy.Range

private theorem spreadVars {vs : List Value} {k : Value → Spread → Check (ForInStep Spread)}
    {s u : Spread} {i n : Nat} (len : i + vs.length = n) (atI : s.2 = [i:n])
    (known : ∀ j, j < i → j+1 ∈ s.1.vars) (done : forIn vs s k = .ok u)
    (one : ∀ v (z : Spread) j, z.2 = [j:n] → j < n →
      k v z = .ok (.yield ({z.1 with vars := z.1.vars.insert (j+1) v},[j+1:n]))) :
    ∀ j, j < n → j+1 ∈ u.1.vars := by
  induction vs generalizing s i with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    rw [←len]; simpa using known
  | cons v vs ih =>
    simp only [List.length_cons] at len
    rw [List.forIn_cons,one v s i atI (by omega)] at done
    refine ih (s := ({s.1 with vars := s.1.vars.insert (i+1) v},[i+1:n]))
      (i := i+1) (by omega) rfl ?_ done
    intro j lt
    apply Std.HashMap.mem_insert.mpr
    by_cases eq : i = j
    · subst j; exact .inl (by simp)
    exact .inr (known j (by omega))

theorem origin_apply {args : List Value} {ix}
    (empty : PortScan.usesEmpty ps p.name)
    (len : args.length = p.arity)
    (filled : Route.spread a args p.arity = .ok (f,ix)) :
    Initial ps p f := by
  apply fromArgs (fun contra => absurd empty contra)
  have h : ∀ j, j < p.arity → j+1 ∈ f.vars := by
    unfold Route.spread at filled
    refine spreadVars (i := 0) (by simpa using len) rfl (by simp) filled ?_
    intro v z j pos lt
    have next : Std.Stream.next? z.2 = some (j,[j+1:p.arity]) := by
      rw [pos]; change (if j < p.arity then _ else _) = _
      rw [ite_eq_left lt]
    simp only [next]
    rfl
  exact fun i lt _ _ => h i lt

end Accord.Run.Entry
