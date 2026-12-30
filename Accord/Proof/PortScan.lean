import Accord.Proof.NameSound

/-! 证明用的端口核对。按出现过的调用名字逐个检查整个控制流，绝不展开循环。
    这是一个充分条件，不参与前端接受判定。 -/
namespace Accord.PortScan
open Run NameBalance SHITalgebra

def mentioned : Op → List Nat
  | op@(.invoke ..) => (op.effects.filterMap requiresName).map Prod.fst
  | _ => []

def names : Code → List Nat
  | .block xs => xs.flatMap mentioned
  | .branch l r | .seq l r => names l ++ names r
  | .loop test body => test.flatMap mentioned ++ names body
  | .exit _ => []

def bump (i : Nat) (xs : List Op) := net i (xs.flatMap ports)

/-- 检查从当前差额进入基本块，每个直接调用使用该名字时的差额是否为零。 -/
def block (i : Nat) (v : Int) : List Op → Bool
  | [] => true
  | op :: rest => (!((mentioned op).contains i) || v == 0) &&
      block i (v - net i (ports op)) rest

-- none 表示核对失败。some none 表示所有路径都提前跳走，不向后传播。
abbrev Checkpoint := Option (Option Int)

def merge : Checkpoint → Checkpoint → Checkpoint
  | some none, y | y, some none => y
  | some (some x), some (some y) => if x == y then some (some x) else none
  | _, _ => none

def compatible (v : Int) : Checkpoint → Bool
  | some (some x) => x == v
  | some none => true
  | none => false

def scan (i : Nat) (v loopStart : Int) : Code → Checkpoint
  | .block xs => if block i v xs then some (some (v - bump i xs)) else none
  | .exit .returned => some none
  | .exit _ => if v == loopStart then some none else none
  | .seq left right =>
    match scan i v loopStart left with
    | some (some x) => scan i x loopStart right
    | y => y
  | .branch left right => merge (scan i v loopStart left) (scan i v loopStart right)
  | .loop test body =>
    if block i v test && bump i test == 0 && compatible v (scan i v v body) then
      some (some v)
    else none

def check (entry : Nat → Int) (p : Code) :=
  (names p).eraseDups.all fun i => (scan i (entry i) 0 p).isSome

def inputs (modes : List Passing) (cross : Bool) : Nat → Int
  | 0 => if cross then 1 else 0
  | i+1 => if modes[i]?.any Passing.heap then 1 else 0

variable {xs ys : List Op} {i : Nat} {v base : Int} {d : Option Exit} {code : Code}
    {left right : Checkpoint}

private def Fits (i : Nat) (v : Int) (xs : List Op) :=
  ∀ pre op rest, xs = pre ++ op :: rest → i ∈ mentioned op → v = bump i pre

private theorem plus (xs ys : List Op) :
    bump i (xs ++ ys) = bump i xs + bump i ys := by simp [bump,net_append]

private theorem fit_block (h : block i v xs) : Fits i v xs := by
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

private theorem Fits.append (a : Fits i v xs) (b : Fits i (v - bump i xs) ys) :
    Fits i v (xs ++ ys) := by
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
      change v - bump i pre = 0 at h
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
    (ok : (scan i v base (.loop xs body)).isSome) :
    Fits i v xs ∧ bump i xs = 0 ∧ compatible v (scan i v v body) ∧
      scan i v base (.loop xs body) = some (some v) ∧ (scan i v v body).isSome := by
  rw [scan] at ok ⊢
  split at ok
  · rename_i h
    have parts := h
    simp only [Bool.and_eq_true,beq_iff_eq] at parts
    refine ⟨fit_block parts.1.1,parts.1.2,parts.2,ite_eq_left h,?_⟩
    have valid := parts.2
    cases q : scan i v v body <;> rw [q] at valid <;> first | contradiction | rfl
  contradiction

private theorem seq_left {right : Code} (h : (scan i v base (.seq code right)).isSome) :
    (scan i v base code).isSome := by
  rw [scan] at h
  cases eq : scan i v base code <;> rw [eq] at h <;> first | contradiction | rfl

private theorem path (p : ExecutionPath code xs d)
    (ok : (scan i v base code).isSome) :
    Fits i v xs ∧ Ending (v - bump i xs) base d (scan i v base code) := by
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
    change scan i v base a = some (some (v - bump i xs)) at out
    rw [scan,out] at ok ⊢
    obtain ⟨later,last⟩ := ihr (v := v - bump i xs) (base := base) ok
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
    have back : v - bump i (test ++ xs) = v := by rw [plus,zero,Int.zero_add,same]
    obtain ⟨tail,last⟩ := ihLoop ok
    rw [plus,← Int.sub_sub,back]
    exact ⟨guard.append (by rw [back]; exact tail),last⟩

private theorem found (path : ExecutionPath code xs d) (member : i ∈ xs.flatMap mentioned) :
    i ∈ names code := by
  induction path <;> simp only [names,List.flatMap_append,List.mem_append] at * <;> grind

/-- 核对只枚举直接调用涉及的名字。中断前缀可在语法上补成一条路径，
    不需要给求值器加预算，也不要求被检查的程序会终止。 -/
theorem ready {f : Frame} {entry : Nat → Int} (checked : check entry code)
    (start : ∀ i, count f i = entry i) (used : ExecutionPrefix code xs) :
    NameBalance.Ready f {} xs := by
  obtain ⟨tail,d,p⟩ := used.extend
  intro pre t args target fields slots post atOp i hit
  let op := Op.invoke t args target fields slots
  have read : i ∈ mentioned op := by
    obtain ⟨act,mem,n,e⟩ := hit
    apply List.mem_map.mpr
    exact ⟨(i,n),List.mem_filterMap.mpr ⟨act,mem,e⟩,rfl⟩
  have mem : i ∈ names code :=
    found p (List.mem_flatMap.mpr ⟨op,by simp [atOp,op],read⟩)
  have ok := List.all_eq_true.mp checked i (List.mem_eraseDups.mpr mem)
  have eq := (path p ok).1 pre op (post ++ tail) (by simp [atOp,op]) read
  unfold offset
  rw [start,eq]
  change bump i pre - 0 - bump i pre = 0
  omega

theorem empty {f : Frame} (checked : check (fun _ => 0) code)
    (env : f.env = SHITalgebra.Owner.empty) (vacant : f.vacant = [])
    (used : ExecutionPrefix code xs) : NameBalance.Ready f {} xs :=
  ready checked (fun i => by rw [count,env,vacant]; rfl) used

end Accord.PortScan
