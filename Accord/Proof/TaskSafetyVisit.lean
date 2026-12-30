import Accord.Proof.TaskSafetyLocal

/-! 沿真实控制路径组合单步任务交接。下一步可以失败，只有更新等待表时
    才要求该步成功。循环通过静态复核的包含关系回到原表。 -/
namespace Accord.TaskSafety
open Run Run.Physical Acceptance

def Steps (ps : Array Procedure) (d : Nat) (p : Procedure) (P : Outside) (root : Frame)
    (table : Table) : Prop :=
  ∀ ⦃f op s⦄, Before ps d p.code root op f → Fits P p.modes s f → permits table s op →
    Allowed table f op ∧ ∀ ⦃g⦄, step ps d f op = .ok g → Fits P p.modes (advance table s op) g

variable {ps : Array Procedure} {d : Nat} {p : Procedure} {P : Outside} {root f g : Frame}
    {s : State} {table : Table} {ms : List Passing} {op : Op} {xs ops tail : List Op}
    {c body : Code} {out : Option Exit} {l r : Report}

private def Arrives (P : Outside) (ms : List Passing) (r : Report) (f : Frame) : Option Exit → Prop
  | none => Fits P ms r.post f
  | some _ => Fits P ms r.exits f

private theorem Arrives.total (h : Arrives P ms r f out) : Fits P ms r.total f := by
  cases out
  · exact Fits.left h _
  · exact Fits.right _ h

private theorem then_last (h : Arrives P ms r f out) : Arrives P ms (merge l r r.post) f out := by
  cases out
  · exact h
  · exact Fits.right _ h

private theorem merged (h : Arrives P ms l f out ∨ Arrives P ms r f out) :
    Arrives P ms (merge l r (l.post ++ r.post).eraseDups) f out := by
  cases out <;> rcases h with h|h
  · exact (Fits.left h r.post).relax fun _ m => List.mem_eraseDups.mpr m
  · exact (Fits.right l.post h).relax fun _ m => List.mem_eraseDups.mpr m
  · exact Fits.left h _
  · exact Fits.right _ h

private theorem loop_checks (pass : (scan table s (.loop xs body)).safe) :
    let first := block table s xs
    let next := scan table first.post body
    first.safe ∧ next.safe ∧ first.post ⊆ s ∧ next.total ⊆ s := by
  simp only [scan,Bool.and_eq_true] at pass
  exact ⟨pass.1.1.1,pass.1.1.2,
    fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp pass.1.2 i m),
    fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp pass.2 i m)⟩

-- 基本块每一步各扣一次预算，已执行的前缀与余下步骤共享同一个入口。
private theorem through (steps : Steps ps d p P root table)
    (ran : Drive.runOps tick (step ps d) ops f = .ok g)
    (fits : Fits P p.modes s f) (pass : (block table s (ops ++ tail)).safe)
    (lift : ∀ ⦃xs op ys m h⦄, ops ++ tail = xs ++ op :: ys →
      Drive.runOps tick (step ps d) xs f = .ok m → tick m = .ok h →
      Before ps d p.code root op h) :
    Fits P p.modes (block table s ops).post g ∧ (block table (block table s ops).post tail).safe := by
  unfold Drive.runOps at ran
  induction ops generalizing f s with
  | nil => simp at ran; cases ran; exact ⟨fits,pass⟩
  | cons op rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨m,one,run⟩ := bind_ok ran
    obtain ⟨_,clk,ok⟩ := bind_ok one
    rw [List.cons_append,block] at pass
    obtain ⟨permit,post⟩ := Bool.and_eq_true_iff.mp pass
    have here := lift (xs := []) (op := op) (ys := rest ++ tail) rfl rfl clk
    refine ih run ((steps here (fits.clock clk) permit).2 ok) post ?_
    intro xs x ys k h eq seen budget
    apply lift (xs := op :: xs) (ys := ys) _ _ budget
    · simp [eq]
    · unfold Drive.runOps at seen ⊢
      rw [List.foldlM_cons,one]
      exact seen

private theorem through_block (steps : Steps ps d p P root table)
    (ran : Drive.runOps tick (step ps d) ops f = .ok g)
    (fits : Fits P p.modes s f) (pass : (block table s ops).safe)
    (lift : ∀ ⦃op h⦄, Before ps d (.block ops) f op h → Before ps d p.code root op h) :
    Fits P p.modes (block table s ops).post g :=
  (through (tail := []) steps ran fits (by simpa)
    (fun _ _ _ _ _ eq seen clk => lift (.block (by simpa using eq) seen clk))).1

private theorem condition {side} (steps : Steps ps d p P root table)
    (ran : Drive.testCond tick popCond (step ps d) ops f = .ok (side,g))
    (fits : Fits P p.modes s f) (pass : (block table s ops).safe)
    (lift : ∀ ⦃op h⦄, Before ps d (.loop ops body) f op h → Before ps d p.code root op h) :
    Fits P p.modes (block table s ops).post g := by
  unfold Drive.testCond at ran
  obtain ⟨_,clk,rest⟩ := bind_ok ran
  obtain ⟨_,run,pop⟩ := bind_ok rest
  exact (through_block steps run (fits.clock clk) pass (fun _ _ h => lift (.test clk h))).test pop

private theorem visit (steps : Steps ps d p P root table)
    (actual : Drive.Visit tick popCond (step ps d) c f g xs out)
    (fits : Fits P p.modes s f) (pass : (scan table s c).safe)
    (lift : ∀ ⦃op h⦄, Before ps d c f op h → Before ps d p.code root op h) :
    Arrives P p.modes (scan table s c) g out := by
  induction actual generalizing s with
  | block ok => exact through_block steps ok fits pass lift
  | exit => exact fits
  | next clk left clk' _ first last =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    rw [scan]
    have mid : Fits _ _ _ _ := first (fits.clock clk) pass.1
      (fun _ _ h => lift (.first (.clock clk h)))
    exact then_last (last (mid.clock clk') pass.2
      (fun _ _ h => lift (.next ⟨_,clk,left⟩ (.clock clk' h))))
  | skip clk _ first =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    have seen := first (fits.clock clk) pass.1 (fun _ _ h => lift (.first (.clock clk h)))
    exact Fits.left seen _
  | left cond clk _ first =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    rw [scan]
    exact merged (.inl (first ((fits.test cond).clock clk) pass.1
      (fun _ _ h => lift (.branch cond (.clock clk h)))))
  | right cond clk _ last =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    rw [scan]
    exact merged (.inr (last ((fits.test cond).clock clk) pass.2
      (fun _ _ h => lift (.branch cond (.clock clk h)))))
  | done cond =>
    obtain ⟨first,_,exit,_⟩ := loop_checks pass
    exact (condition steps cond fits first lift).relax exit
  | stop cond clk _ ih | ret cond clk _ ih =>
    obtain ⟨first,second,_,exit⟩ := loop_checks pass
    have h := condition steps cond fits first lift
    exact (ih (h.clock clk) second (fun _ _ site => lift (.body cond (.clock clk site)))).total.relax exit
  | again cond clk path dest _ first rest =>
    obtain ⟨test,second,_,exit⟩ := loop_checks pass
    have h := condition steps cond fits test lift
    have mid := first (h.clock clk) second (fun _ _ site => lift (.body cond (.clock clk site)))
    exact rest (mid.total.relax exit) pass (fun _ _ site => lift (.again cond ⟨_,clk,path⟩ dest site))

private theorem trace (steps : Steps ps d p P root table)
    (actual : Drive.Trace tick popCond (step ps d) c f g xs out)
    (fits : Fits P p.modes s f) (pass : (scan table s c).safe)
    (lift : ∀ ⦃op h⦄, Before ps d c f op h → Before ps d p.code root op h) :
    Arrives P p.modes (scan table s c) g out := by
  obtain ⟨_,clk,path⟩ := actual
  exact visit steps path (fits.clock clk) pass (fun _ _ site => lift (.clock clk site))

private theorem before_at (steps : Steps ps d p P root table)
    (site : Before ps d c f op g) (fits : Fits P p.modes s f) (pass : (scan table s c).safe)
    (lift : ∀ ⦃op h⦄, Before ps d c f op h → Before ps d p.code root op h) :
    Allowed table g op := by
  induction site generalizing s with
  | clock clk _ ih =>
    exact ih (fits.clock clk) pass (fun _ _ site => lift (.clock clk site))
  | block eq run clk =>
    rw [eq,scan] at pass
    obtain ⟨h,tail⟩ := through steps run fits pass
      (fun _ _ _ _ _ e seen t => lift (.block (eq.trans e) seen t))
    rw [block] at tail
    exact (steps (lift (.block eq run clk)) (h.clock clk) (Bool.and_eq_true_iff.mp tail).1).1
  | first _ ih =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    exact ih fits pass.1 (fun _ _ site => lift (.first site))
  | next actual _ ih =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    have h := trace steps actual fits pass.1 (fun _ _ site => lift (.first site))
    exact ih h pass.2 (fun _ _ site => lift (.next actual site))
  | @branch _ side _ _ _ _ _ cond _ ih =>
    simp only [scan,merge,Bool.and_eq_true] at pass
    cases side
    · exact ih (fits.test cond) pass.2 (fun _ _ site => lift (.branch cond site))
    · exact ih (fits.test cond) pass.1 (fun _ _ site => lift (.branch cond site))
  | test clk _ ih =>
    exact ih (fits.clock clk) (loop_checks pass).1 (fun _ _ site => lift (.test clk site))
  | body cond _ ih =>
    obtain ⟨test,second,_⟩ := loop_checks pass
    have h := condition steps cond fits test lift
    exact ih h second (fun _ _ site => lift (.body cond site))
  | again cond path dest _ ih =>
    obtain ⟨test,second,_,exit⟩ := loop_checks pass
    have h := condition steps cond fits test lift
    have mid := trace steps path h second (fun _ _ site => lift (.body cond site))
    exact ih (mid.total.relax exit) pass (fun _ _ site => lift (.again cond path dest site))

theorem allowed_before (steps : Steps ps d p P root table)
    (input : Fits P p.modes (table.entry p.name p.modes) root) (pass : (report table p).safe)
    (site : Before ps d p.code root op f) : Allowed table f op :=
  before_at steps site input pass (fun _ _ h => h)

theorem trailed (steps : Steps ps d p P root table)
    (input : Fits P p.modes (table.entry p.name p.modes) root) (pass : (report table p).safe)
    (path : Drive.Trace tick popCond (step ps d) p.code root g xs out) :
    Fits P p.modes (report table p).total g :=
  (trace steps path input pass (fun _ _ h => h)).total

end Accord.TaskSafety
