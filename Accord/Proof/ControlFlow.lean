import Accord.Proof.ControlState

/-! 正常顺序后继、循环跳转、真实返回对应不同的栈约束。
    条件弹栈发生在 Drive 中，不能只查扁平化后的资源事件。 -/
namespace Accord.ReturnControl
open Run Run.Physical Acceptance

def Returned (f : Frame) := f.stack = [] ∧ f.result.isSome

def Reached (base : Option State) (r : Result) (g : Frame) : Option Exit → Prop
  | none => ∃ t, r = some (some t) ∧ Fits t g
  | some .returned => Returned g
  | some _ => ∃ t, base = some t ∧ Fits t g

variable {f g a : Frame} {s : State} {r u : Result} {base : Option State}
    {dest : Option Exit} {ps : Array Procedure} {d : Nat} {sub : ChildProof}
    {code : Code} {ops : List Op}

private theorem merged (ok : (merge r u).isSome) :
    r.isSome ∧ u.isSome ∧
    (Reached base r g dest → Reached base (merge r u) g dest) ∧
    (Reached base u g dest → Reached base (merge r u) g dest) := by
  rcases r with _|(_|x) <;> rcases u with _|(_|y) <;> try contradiction
  all_goals refine ⟨rfl,rfl,?_⟩
  all_goals rcases dest with _|(_|_|_) <;> try exact ⟨id,id⟩
  all_goals
    constructor <;> intro h <;> first | exact h | skip
    all_goals
      obtain ⟨t,eq,step⟩ := h
      cases eq <;> exact ⟨_,rfl,step.weaken (by simp [below,join]; grind)⟩

private theorem looping {body : Code} (ok : (scan base s (.loop ops body)).isSome) :
    let t := pop (ops.foldl advance s)
    let r := scan (some s) t body
    below t s ∧ r.isSome ∧ back s r ∧ scan base s (.loop ops body) = some (some s) := by
  simp only [scan] at ok ⊢
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    obtain ⟨le,again⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨le,?_,again,rfl⟩
    cases eq : scan (some s) (pop (List.foldl advance s ops)) body with
    | none => rw [eq] at again; contradiction
    | some => rfl
  contradiction

private theorem repeated (seen : Reached (some s) r f dest)
    (repeatable : dest = none ∨ dest = some .again) (le : back s r) : Fits s f := by
  rcases repeatable with rfl|rfl
  · obtain ⟨t,eq,bound⟩ := seen
    rw [eq] at le
    exact bound.weaken le
  obtain ⟨_,eq,bound⟩ := seen
  cases eq; exact bound

theorem visit (next : Route.Children ps d sub) (start : Tracked a f)
    (actual : Drive.Visit tick popCond (step ps d) code f g ops dest)
    (initial : Fits s f) (pass : (scan base s code).isSome) :
    Reached base (scan base s code) g dest := by
  induction actual generalizing s base with
  | block ok => exact ⟨_,rfl,(block next start ok initial).2⟩
  | @exit e =>
    cases e
    case returned =>
      simp [scan,returns] at pass
      obtain ⟨size,value⟩ := pass
      exact ⟨List.length_eq_zero_iff.mp (Nat.le_zero.mp (size ▸ initial.size)),initial.ready value⟩
    all_goals
      cases base with
      | none => contradiction
      | some b =>
        simp [scan] at pass
        exact ⟨_,rfl,initial.weaken pass⟩
  | next clk left clk' _ first last =>
    rw [scan] at pass ⊢
    split at pass
    · rename_i t eq
      have ready := first (start.clock clk) (initial.clock clk) (base := base) (by rw [eq]; rfl)
      obtain ⟨_,same,bound⟩ := ready
      rw [eq] at same
      cases same
      exact last ((Walk.visit next (start.clock clk) left).last.clock clk') (bound.clock clk') pass
    · rename_i _ eq
      obtain ⟨_,same,_⟩ := first (start.clock clk) (initial.clock clk) pass
      exact False.elim (eq _ same)
  | @skip _ _ _ _ _ ex _ clk _ first =>
    rw [scan] at pass ⊢
    have seen := first (start.clock clk) (initial.clock clk) (base := base) (by
      split at pass <;> first | (rename_i eq; rw [eq]; rfl) | assumption)
    cases ex <;> exact seen
  | left cond clk _ ih =>
    rw [scan] at pass ⊢
    obtain ⟨ok,_,go,_⟩ := merged (base := base) (dest := _) (g := _) pass
    exact go (ih ((start.test cond).clock clk) ((initial.condition cond).clock clk) ok)
  | right cond clk _ ih =>
    rw [scan] at pass ⊢
    obtain ⟨_,ok,_,go⟩ := merged (base := base) (dest := _) (g := _) pass
    exact go (ih ((start.test cond).clock clk) ((initial.condition cond).clock clk) ok)
  | done cond =>
    obtain ⟨le,_,_,eq⟩ := looping pass
    exact ⟨_,eq,(test next start cond initial).2.weaken le⟩
  | stop cond clk _ ih =>
    obtain ⟨_,ok,_,eq⟩ := looping pass
    obtain ⟨valid,bound⟩ := test next start cond initial
    obtain ⟨_,same,post⟩ := ih (valid.clock clk) (bound.clock clk) ok
    cases same
    exact ⟨_,eq,post⟩
  | ret cond clk _ ih =>
    obtain ⟨_,ok,_,_⟩ := looping pass
    obtain ⟨valid,bound⟩ := test next start cond initial
    exact ih (valid.clock clk) (bound.clock clk) ok
  | again cond clk body jump _ first rest =>
    obtain ⟨_,ok,le,_⟩ := looping pass
    obtain ⟨valid,bound⟩ := test next start cond initial
    exact rest (Walk.visit next (valid.clock clk) body).last
      (repeated (first (valid.clock clk) (bound.clock clk) ok) jump le) pass

/-- 每条真正执行完的受检过程都抵达返回出口，且结果已就位、值栈清空。 -/
theorem end_state {p : Procedure} {bundle : CheckedProcedures}
    (member : p ∈ bundle.items) (start : Tracked f f) (empty : f.stack = [])
    (ran : executeCode bundle.items d p.code f = .ok g) :
    g.exit = some .returned ∧ Returned g := by
  have next : Route.Children bundle.items d (Sound bundle (129-(d+1)) (d+1)) :=
    fun _ mem enough _ hs => procedure_sound mem hs (by omega)
  have done : scan none {} p.code = some none := by
    have checked := bundle.control p member
    unfold check at checked
    rcases eq : scan none {} p.code with _|(_|t) <;> rw [eq] at checked <;>
      first | rfl | contradiction
  obtain ⟨last,ops,_,_,_,eq,⟨x,t,vis⟩,_⟩ := executeCode_safe (code := bundle) member ran
  have initial : Fits {} f := ⟨by simp [empty], fun h => by contradiction⟩
  have reached := visit next (start.clock t) vis (initial.clock t) (base := none)
    (by rw [done]; rfl)
  rw [done] at reached
  rcases out : g.exit with _|(_|_|_) <;> rw [out] at reached
  all_goals
    first
    | exact ⟨rfl,by rw [eq]; exact reached⟩
    | obtain ⟨_,no,_⟩ := reached; cases no

end Accord.ReturnControl
