import Accord.Proof.ActiveSend

/-! 用真实执行路径的写回位置和新占位上界建立循环不变量。
    条件与主体各自保留它，提前离开和任意多次回边都使用同一条结论。 -/
namespace Accord.Active
open Run Run.Entry Run.Physical FrameInputs Acceptance

variable {table : Table} {s : State} {ps : Array Procedure} {d : Nat} {sub : ChildProof}
    {a f g : Frame} {xs test : List Op} {body c : Code} {out : Option Exit}

private theorem target_sub (op : Op) (before : List Nat) :
    issued table before op ⊆ targets table op := by
  cases op
  case' mem i _ => cases i
  case' elements e _ => cases e
  all_goals first | exact List.Subset.refl _ | simp [issued,Activation.added,Activation.moved,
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

theorem closed_holes {row : Case} (mem : row ∈ (coarse table s c).cases) :
    collect (issued table ((coarse table s c).holes ++ row.holes)) c ⊆ (coarse table s c).holes := by
  obtain ⟨w,inCases,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  simp only [coarse,entryRows,loopHoles]
  split
  · rename_i checked
    intro i hit
    apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp checked
    refine collect_sub (fun op => issued_mono op ?_) hit
    exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right
      (fun x => List.mem_flatMap.mpr ⟨w,inCases,x⟩))
  intro i m
  exact List.mem_eraseDups.mpr (List.mem_append_right _ (collect_sub (fun op => target_sub op _) m))

private theorem listed (keys : Op → List Nat) (path : ExecutionPath c xs out) :
    xs.flatMap keys ⊆ collect keys c := by
  intro i h
  induction path <;> simp only [collect,List.flatMap_append,List.mem_append] at * <;> grind

private theorem preserves (walk : Walk ps d sub a f xs g)
    (inside : xs.flatMap touched ⊆ collect touched c) {ls}
    (facts : Knows f (keep (collect touched c) ls)) : Knows g (keep (collect touched c) ls) := by
  induction walk with
  | nil => exact facts
  | clock _ clk _ ih =>
    unfold tick at clk
    split at clk <;> cases clk
    exact ih inside facts
  | test _ cond _ ih =>
    unfold popCond at cond
    obtain ⟨⟨_,_⟩,pop,eq⟩ := bind_ok cond
    cases eq
    rw [popInt_shape pop] at ih
    exact ih inside facts
  | @one f op g _ _ bound route ran _ ih =>
    apply ih (fun _ m => inside (List.mem_append_right _ m))
    intro k n mem
    have absent : k ∉ collect touched c := by simpa [keep] using (List.mem_filter.mp mem).2
    have no : k ∉ touched op := fun hit => absent (inside (List.mem_append_left _ hit))
    exact ((completed bound route ran).changes.stable no).trans (facts mem)

theorem along (walk : Walk ps d sub a f xs g) (moves : Flow table xs f g)
    (inside : ∀ keys : Op → List Nat, xs.flatMap keys ⊆ collect keys c)
    (h : Fits (coarse table s c) f) : Fits (coarse table s c) g := by
  obtain ⟨row,mem,known,holes⟩ := h.cases
  refine ⟨preserves walk (inside _) h.certain,⟨row,mem,?_,?_⟩,trivial,.unknown,by simp [coarse,entryRows,Reads]⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    exact preserves walk (inside _) known
  exact moves _ holes (fun _ hit => List.mem_append_left _ (closed_holes mem (inside _ hit)))

theorem Fits.coarsen (h : Fits s f) (c : Code) : Fits (coarse table s c) f := by
  have same : Changes f f (collect touched c) [] := .same rfl rfl
  obtain ⟨row,mem,known,holes⟩ := h.cases
  refine ⟨h.certain.keep same,⟨_,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩),
    known.keep same,?_⟩,trivial,.unknown,by simp [coarse,entryRows,Reads]⟩
  intro i hit
  refine List.mem_append.mpr ((List.mem_append.mp (holes hit)).imp_left ?_)
  intro m
  simp only [coarse,entryRows,loopHoles]
  split <;> exact List.mem_eraseDups.mpr (List.mem_append_left _ m)

theorem whole_round (walk : Walk ps d sub a f xs g) (moves : Flow table xs f g) (path : ExecutionPath body xs out)
    (h : Fits (coarse table s (.loop test body)) f) :
    Fits (coarse table s (.loop test body)) g := by
  exact along walk moves (fun _ _ m => List.mem_append_right _ (listed _ path m)) h

theorem Fits.stabilize (h : Fits s f) (c : Code) : Fits (stable table s c) f := by
  cases c <;> try exact h.coarsen _
  rename_i test body
  let c := Control.loop test body
  simp only [stable,loopEntry]
  split
  · have same : Changes f f (collect touched c) [] := .same rfl rfl
    obtain ⟨row,mem,known,holes⟩ := h.cases
    exact ⟨h.certain.keep same,⟨_,List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩)),
      known.keep same,holes⟩,trivial,.unknown,by simp [candidates,entryRows,Reads]⟩
  exact h.coarsen _

theorem Fits.reenter {after : State} {preview : State → Option State}
    (h : Fits after f) (withinRows : subsumes (candidates s c preview) after)
    (names : g.vars = f.vars) (vacant : g.vacant = f.vacant) :
    Fits (candidates s c preview) g := by
  obtain ⟨row,mem,known,holes⟩ := h.cases
  obtain ⟨old,member,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp withinRows row mem)
  obtain ⟨sup,sub⟩ := Bool.and_eq_true_iff.mp both
  have all : Knows g ((candidates s c preview).facts ++ old.facts) := by
    intro i n seen
    rw [names]
    have found := List.contains_iff_mem.mp (List.all_eq_true.mp sub _ seen)
    exact (List.mem_append.mp found).elim (fun m => h.certain m) (fun m => known m)
  refine ⟨fun _ _ m => all (List.mem_append_left _ m),
    ⟨old,member,fun _ _ m => all (List.mem_append_right _ m),?_⟩,trivial,.unknown,by simp [candidates,entryRows,Reads]⟩
  rw [vacant]
  exact fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp sup _ (holes m))

theorem test_round {u : Frame} {b : Bool} (walk : Walk ps d sub a f test g)
    (flow : Flow table test f g) (pop : popCond u = .ok (b,g))
    (h : Fits (stable table s (.loop test body)) f)
    (done : Fits (block table (stable table s (.loop test body)) test).post u) :
    Fits (stable table s (.loop test body)) g := by
  simp only [stable,loopEntry] at h done ⊢
  split at h
  · rename_i withinRows
    rw [ite_eq_left withinRows] at done ⊢
    have pass := (Bool.and_eq_true_iff.mp withinRows).1
    unfold popCond at pop
    obtain ⟨⟨_,_⟩,ok,eq⟩ := bind_ok pop
    cases eq
    rw [popInt_shape ok]
    exact done.reenter pass rfl rfl
  rename_i bad
  rw [ite_eq_right bad]
  exact along walk flow (fun _ _ m => List.mem_append_left _ m) h

end Accord.Active
