import Accord.Proof.NameSound

/-! 从编译器接受时保存的有限核对结果，推出任意实际执行前缀满足端口条件。 -/
namespace Accord.NameScan
open Run NameBalance SHITalgebra

variable {rule : Rule} {xs ys : List Op} {i : Nat} {v base : Int} {d : Option Exit} {code : Code}
    {left right : Checkpoint}

private def Fits (i : Nat) (v : Int) (xs : List Op) :=
  ∀ pre op rest, xs = pre ++ op :: rest → i ∈ rule.names op → v = bump rule i pre

private theorem plus (xs ys : List Op) :
    bump rule i (xs ++ ys) = bump rule i xs + bump rule i ys := by simp [bump,net_append]

private theorem fit_block (h : block rule i v xs) : Fits (rule := rule) i v xs := by
  induction xs generalizing v with
  | nil => simp [Fits]
  | cons op rest ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp h
    rintro (_|⟨x,pre⟩) y tail eq used
    · cases eq
      simp [used] at here
      exact here
    · simp only [List.cons_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,eq⟩
      have hit := ih more pre y tail eq used
      simp only [bump,List.flatMap_cons,net_append] at hit ⊢
      omega

private theorem Fits.append (a : Fits (rule := rule) i v xs) (b : Fits (rule := rule) i (v - bump rule i xs) ys) :
    Fits (rule := rule) i v (xs ++ ys) := by
  intro pre op rest eq used
  rcases List.append_eq_append_iff.mp eq with ⟨tail,eq,other⟩ | ⟨tail,eq,other⟩
  · subst pre
    rw [plus]
    have hv := b tail op rest other used
    omega
  · cases tail with
    | nil =>
      simp only [List.append_nil] at eq
      subst xs
      have h := b [] op rest other.symm used
      change v - bump rule i pre = 0 at h
      omega
    | cons hd tl =>
      simp only [List.cons_append,List.cons.injEq] at other
      rcases other with ⟨rfl,_⟩
      exact a pre op tl eq used

private theorem merge_ok (h : (merge left right).isSome) : left.isSome ∧ right.isSome ∧
    (∀ n, left = some (some n) → merge left right = left) ∧
    (∀ n, right = some (some n) → merge left right = right) := by
  rcases left with _|(_|x) <;> rcases right with _|(_|y) <;> simp [merge] at h ⊢
  exact h

private def Ending (v base : Int) (d : Option Exit) (s : Checkpoint) :=
  match d with
  | none => s = some (some v)
  | some .returned => True
  | some .stop | some .again => v = base

private theorem Ending.weaken (endAt : Ending v base d left)
    (same : ∀ n, left = some (some n) → right = left) : Ending v base d right := by
  rcases d with _|(_|_|_) <;> try exact endAt
  exact (same v endAt).trans endAt

private theorem same_exit {x : Int} (valid : compatible v left)
    (step : Ending x v d left) (exit : d = none ∨ d = some .again) : x = v := by
  rcases exit with rfl|rfl
  · change left = some (some x) at step
    rw [step] at valid
    exact beq_iff_eq.mp valid
  · exact step

private theorem split_loop {body : Code}
    (ok : (scan rule i v base (.loop xs body)).isSome) :
    Fits (rule := rule) i v xs ∧ bump rule i xs = 0 ∧ compatible v (scan rule i v v body) ∧
      scan rule i v base (.loop xs body) = some (some v) ∧ (scan rule i v v body).isSome := by
  rw [scan] at ok ⊢
  split at ok
  · rename_i h
    have parts := h
    simp only [Bool.and_eq_true,beq_iff_eq] at parts
    refine ⟨fit_block parts.1.1,parts.1.2,parts.2,ite_eq_left h,?_⟩
    have valid := parts.2
    cases q : scan rule i v v body <;> rw [q] at valid <;> first | contradiction | rfl
  contradiction

private theorem seq_left {right : Code} (h : (scan rule i v base (.seq code right)).isSome) :
    (scan rule i v base code).isSome := by
  rw [scan] at h
  cases eq : scan rule i v base code <;> rw [eq] at h <;> first | contradiction | rfl

private theorem path (p : ExecutionPath code xs d)
    (ok : (scan rule i v base code).isSome) :
    Fits (rule := rule) i v xs ∧ Ending (v - bump rule i xs) base d (scan rule i v base code) := by
  induction p generalizing v base with
  | block =>
    rw [scan] at ok ⊢
    split at ok
    · rename_i here
      exact ⟨fit_block here,ite_eq_left here⟩
    contradiction
  | exit =>
    refine ⟨by simp [Fits],?_⟩
    rename_i e
    cases e <;> simp [Ending,bump,net_nil,scan] at ok ⊢ <;> assumption
  | @next a xs b ys d _ _ ihl ihr =>
    obtain ⟨front,out⟩ := ihl (seq_left ok)
    change scan rule i v base a = some (some (v - bump rule i xs)) at out
    rw [scan,out] at ok ⊢
    obtain ⟨later,last⟩ := ihr (v := v - bump rule i xs) (base := base) ok
    rw [plus,← Int.sub_sub]
    exact ⟨front.append later,last⟩
  | @skip a xs d b _ ih =>
    obtain ⟨fit,last⟩ := ih (seq_left ok)
    exact ⟨fit,by cases d <;> exact last⟩
  | left _ ih =>
    rw [scan] at ok ⊢
    obtain ⟨l,_,same,_⟩ := merge_ok ok
    exact ⟨(ih l).1,(ih l).2.weaken same⟩
  | right _ ih =>
    rw [scan] at ok ⊢
    obtain ⟨_,r,_,same⟩ := merge_ok ok
    exact ⟨(ih r).1,(ih r).2.weaken same⟩
  | done =>
    obtain ⟨fit,zero,_,last,_⟩ := split_loop ok
    rw [zero,Int.sub_zero]
    exact ⟨fit,last⟩
  | stop _ ih =>
    obtain ⟨fit,zero,_,last,body⟩ := split_loop ok
    obtain ⟨h,same⟩ := ih body
    refine ⟨fit.append (by rw [zero,Int.sub_zero]; exact h),?_⟩
    rw [plus,zero,Int.zero_add]
    unfold Ending at same
    dsimp only at same
    rw [same]
    exact last
  | ret _ ih =>
    obtain ⟨fit,zero,_,_,body⟩ := split_loop ok
    exact ⟨fit.append (by rw [zero,Int.sub_zero]; exact (ih body).1),trivial⟩
  | @again d b xs test ys out exit _ _ ihBody ihLoop =>
    obtain ⟨fit,zero,valid,_,body⟩ := split_loop ok
    obtain ⟨h,step⟩ := ihBody body
    have same := same_exit valid step exit
    have guard := fit.append (ys := xs) (by rw [zero,Int.sub_zero]; exact h)
    have back : v - bump rule i (test ++ xs) = v := by rw [plus,zero,Int.zero_add,same]
    obtain ⟨tail,last⟩ := ihLoop ok
    rw [plus,← Int.sub_sub,back]
    exact ⟨guard.append (by rw [back]; exact tail),last⟩

private theorem found (path : ExecutionPath code xs d) (member : i ∈ xs.flatMap rule.names) :
    i ∈ names rule code := by
  induction path <;> simp only [names,List.flatMap_append,List.mem_append] at * <;> grind

/-- 只要求程序语法上能到达这个位置。连同最终会中断的那一步一起检查。 -/
theorem at_use {entry : Nat → Int} {op : Op} {pre post : List Op}
    (checked : check rule entry code)
    (used : ExecutionPrefix code (pre ++ op :: post)) (read : i ∈ rule.names op) :
    entry i = bump rule i pre := by
  obtain ⟨tail,d,p⟩ := used.extend
  have mem : i ∈ names rule code :=
    found p (List.mem_flatMap.mpr ⟨op,by simp,read⟩)
  have ok := List.all_eq_true.mp checked i (List.mem_eraseDups.mpr mem)
  exact (path p ok).1 pre op (post ++ tail) (by simp) read

end Accord.NameScan


namespace Accord.PortScan
open Run NameBalance SHITalgebra

variable {xs : List Op} {i : Nat} {code : Code}

/-- 下一个操作即使失败也有同一项保证。只用到语法前缀的可扩展性，
    不要求求值器有足够预算运行到出口。 -/
theorem aligned {f : Frame} {entry : Nat → Int} {op : Op} {pre post : List Op}
    (checked : check entry code) (start : ∀ i, count f i = entry i)
    (used : ExecutionPrefix code (pre ++ op :: post)) (read : i ∈ mentioned op) :
    offset f {} pre i = 0 := by
  have eq : entry i = bump i pre := NameScan.at_use (rule := rule) checked used read
  unfold offset
  rw [start,eq]
  change bump i pre - 0 - bump i pre = 0
  omega

theorem ready {f : Frame} {entry : Nat → Int} (checked : check entry code)
    (start : ∀ i, count f i = entry i) (used : ExecutionPrefix code xs) :
    NameBalance.Ready f {} xs := by
  rintro pre t args target fields slots post rfl i ⟨act,mem,n,e⟩
  apply aligned checked start used
  exact List.mem_map.mpr ⟨(i,n),List.mem_filterMap.mpr ⟨act,mem,e⟩,rfl⟩

theorem empty {f : Frame} (checked : check (fun _ => 0) code)
    (env : f.env = SHITalgebra.Owner.empty) (vacant : f.vacant = [])
    (used : ExecutionPrefix code xs) : NameBalance.Ready f {} xs :=
  ready checked (fun i => by rw [count,env,vacant]; rfl) used

end Accord.PortScan
