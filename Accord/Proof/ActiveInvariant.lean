import Accord.Proof.ActiveSend

/-! 用真实执行路径的写回位置和新占位上界建立循环不变量。
    条件与主体各自保留它，提前离开和任意多次回边都使用同一条结论。 -/
namespace Accord.Active
open Run Run.Entry Run.Physical FrameInputs Acceptance

variable {s : State} {ps : Array Procedure} {d : Nat} {sub : ChildProof}
    {a f g : Frame} {xs test : List Op} {body c : Code} {out : Option Exit}

private theorem target_sub (op : Op) (before : List Nat) :
    Activation.added before op ⊆ targets op := by
  cases op
  case' mem i _ => cases i
  case' elements e _ => cases e
  all_goals first | exact List.Subset.refl _ | simp [Activation.added,Activation.moved,
    Activation.inheritFrom,targets] <;> split <;> simp

private theorem collect_sub {x y : Op → List Nat} (h : ∀ op, x op ⊆ y op) :
    collect x c ⊆ collect y c := by
  have subOps (xs : List Op) : xs.flatMap x ⊆ xs.flatMap y := by
    intro i m
    obtain ⟨op,mem,hit⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨op,mem,h op hit⟩
  induction c with
  | block xs => exact subOps _
  | exit => exact List.Subset.refl _
  | branch _ _ l r | seq _ _ l r =>
    exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp (fun h => l h) (fun h => r h))
  | loop test _ ih =>
    exact fun _ m => List.mem_append.mpr
      ((List.mem_append.mp m).imp (fun h => subOps test h) (fun h => ih h))

theorem closed_holes {row : Case} (mem : row ∈ (stable s c).cases) :
    collect (Activation.added ((stable s c).holes ++ row.holes)) c ⊆ (stable s c).holes := by
  obtain ⟨w,inCases,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  simp only [stable,loopHoles]
  split
  · rename_i checked
    intro i hit
    apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp checked
    refine collect_sub (fun op => added_mono op ?_) hit
    exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right
      (fun x => List.mem_flatMap.mpr ⟨w,inCases,x⟩))
  intro i m
  exact List.mem_eraseDups.mpr (List.mem_append_right _ (collect_sub (fun op => target_sub op _) m))

private theorem listed (keys : Op → List Nat) (path : ExecutionPath c xs out) :
    xs.flatMap keys ⊆ collect keys c := by
  intro i h
  induction path <;> simp only [collect,List.flatMap_append,List.mem_append] at * <;> grind

private theorem along (walk : Walk ps d sub a f xs g)
    (inside : ∀ keys : Op → List Nat, xs.flatMap keys ⊆ collect keys c)
    (h : Fits (stable s c) f) : Fits (stable s c) g := by
  induction walk with
  | nil => exact h
  | clock _ clk _ ih => exact ih inside (h.clock clk)
  | test _ cond _ ih =>
    unfold popCond at cond
    obtain ⟨⟨_,_⟩,pop,eq⟩ := bind_ok cond
    cases eq
    rw [popInt_shape pop] at ih
    exact ih inside ⟨h.certain,h.cases,trivial,.unknown,by simp [stable,Reads]⟩
  | @one f op g _ _ bound route ran _ ih =>
    apply ih (fun keys _ m => inside keys (List.mem_append_right _ m))
    have ch := (completed bound route ran).changes
    have each (keys : Op → List Nat) : keys op ⊆ collect keys c :=
      fun _ m => inside keys (List.mem_append_left _ m)
    have preserve {ls} (facts : Knows f (keep (collect touched c) ls)) :
        Knows g (keep (collect touched c) ls) := by
      intro k n mem
      have absent : k ∉ collect touched c := by simpa [keep] using (List.mem_filter.mp mem).2
      exact (ch.stable (fun hit => absent (each touched hit))).trans (facts mem)
    obtain ⟨row,mem,known,holes⟩ := h.cases
    refine ⟨preserve h.certain,⟨row,mem,?_,?_⟩,trivial,.unknown,by simp [stable,Reads]⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
      exact preserve known
    intro i hit
    rcases ch.vacant hit with old|new
    · exact holes old
    exact List.mem_append_left _ (closed_holes mem (each _ (added_mono op holes new)))

theorem Fits.stabilize (h : Fits s f) (c : Code) : Fits (stable s c) f := by
  have same : Changes f f (collect touched c) [] := .same rfl rfl
  obtain ⟨row,mem,known,holes⟩ := h.cases
  refine ⟨h.certain.keep same,⟨_,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩),
    known.keep same,?_⟩,trivial,.unknown,by simp [stable,Reads]⟩
  intro i hit
  refine List.mem_append.mpr ((List.mem_append.mp (holes hit)).imp_left ?_)
  intro m
  simp only [stable,loopHoles]
  split <;> exact List.mem_eraseDups.mpr (List.mem_append_left _ m)

theorem condition {side} (next : Route.Children ps d sub) (start : Tracked a f)
    (ok : Drive.testCond tick popCond (step ps d) test f = .ok (side,g))
    (h : Fits (stable s (.loop test body)) f) :
    Tracked a g ∧ Fits (stable s (.loop test body)) g := by
  have walk := Walk.condition next start ok
  exact ⟨walk.last,along walk (fun _ _ m => List.mem_append_left _ m) h⟩

theorem iteration (walk : Walk ps d sub a f xs g) (path : ExecutionPath body xs out)
    (h : Fits (stable s (.loop test body)) f) :
    Fits (stable s (.loop test body)) g := by
  exact along walk (fun _ _ m => List.mem_append_right _ (listed _ path m)) h

end Accord.Active
