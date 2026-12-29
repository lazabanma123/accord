import SHITalgebra.Core.Borrow.NamedLoan

/-! 同根独占转借。每段的左值都是当前持有者。检查时进入新的词法环境，
退出后继续用父环境。执行时只有最外层建立单元，转借边界不产生赋值。 -/
namespace SHITalgebra.Reborrow
open Owner.Borrow Scalar LocalLoan NamedLoan

inductive Block where
  | chunk (body : Body)
  | seq (left right : Block)
  | loan (binder : Owner.Name) (child : Block)

-- 参考路径保留每段独立解析出的目的槽，便于检验合并目的槽是否正确。
abbrev Segments := List (Slot × Resolved)

def scan (l : Loans) (env : Owner.Env) (t : Table) (y : Owner.Name) :
    Block → Option Segments
  | .chunk body => do
    let s ← lookup l env t y
    let ops ← body.mapM (bindStep l env t)
    return [(s,ops)]
  | .seq left right => do
    let a ← scan l env t y left
    let b ← scan l env t y right
    return a ++ b
  | .loan z child => do
    let inner ← enter l env .excl y z
    scan inner env t z child

def prepare (l : Loans) (env : Owner.Env) (t : Table) (x y : Owner.Name) (body : Block) :
    Option (Slot × Segments) := do
  let inner ← enter l env .excl x y
  let s ← lookup inner env t y
  let parts ← scan inner env t y body
  return (s,parts)

def commands (parts : Segments) : List Cmd :=
  parts.flatMap fun (d,ops) => ops.map (reference d)

def actions (s : Slot) (parts : Segments) : List Act :=
  parts.flatMap fun (_,ops) => ops.map (route s)

def compile (l : Loans) (env : Owner.Env) (t : Table) (x y : Owner.Name) (body : Block) :
    Option (Slot × List Act) :=
  (prepare l env t x y body).map fun (s,parts) => (s,actions s parts)

variable {l inner : Loans} {env : Owner.Env} {t : Table} {x y z : Owner.Name}
  {s : Slot} {body : Block} {parts : Segments}

-- 逐次转借只换持有者。即使内层为空，进入也必须获得独占权限。
theorem same_slot (loan : enter l env .excl x y = some inner)
    (dst : lookup l env t x = some s) : lookup inner env t y = some s := by
  have root := (access_granted loan).1
  rw [lookup_iff,root]
  refine ⟨?_,(lookup_iff.mp dst).2⟩
  obtain ⟨_,_,_,_,rfl⟩ := enter_iff.mp loan
  simp [Loans.extend,put,Gate.allows]

-- 父名在子块中暂停，子名在父块中无绑定。后缀重新用原环境检查。
theorem lexical (loan : enter l env .excl y z = some inner)
    (dst : lookup l env t y = some s) (child rest : Block) :
    lookup inner env t y = none ∧ lookup inner env t z = some s ∧
    lookup l env t z = none ∧
    scan l env t y (.seq (.loan z child) rest) =
      (do
        let a ← scan inner env t z child
        let b ← scan l env t y rest
        return a ++ b) := by
  obtain ⟨⟨d,bound⟩,empty,fresh,_,eq⟩ := enter_iff.mp loan
  have ne : y ≠ z := by
    rintro rfl
    simp [Loans.root,fresh,empty] at bound
  refine ⟨?_,same_slot loan dst,?_,?_⟩
  · have old : inner.root y = l.root y := by
      rw [← eq]
      simp [Loans.extend,Loans.root,put,ne]
    have blocked := (exclusive_suspends loan ne old 0).1
    simp [authorize,old] at blocked
    simp [lookup,old,blocked]
  · simp [lookup,Loans.root,fresh,empty]
  · simp [scan,loan]

private theorem segments (loan : enter l env .excl x y = some inner)
    (dst : lookup inner env t y = some s) (pass : scan inner env t y body = some parts) :
    ∀ p ∈ parts, p.1 = s ∧ (∀ a ∈ p.2.map (route s), a.inputOK t s = true) ∧
      (p.2.map (route s)).map (Act.atSlot s) = p.2.map (reference p.1) := by
  induction body generalizing l inner x y parts with
  | chunk ops =>
    rw [scan,dst] at pass
    cases bound : ops.mapM (bindStep inner env t) with
    | none => simp [bound] at pass
    | some steps =>
      have checked : bindBlock l env t x y ops = some (s,steps) := by
        simp [bindBlock,loan,dst,bound]
      simp [bound] at pass
      subst parts
      intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl,(routed checked).2⟩
  | seq left right ih₁ ih₂ =>
    obtain ⟨_,a,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,b,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    intro p mem
    exact (List.mem_append.mp mem).elim (ih₁ loan dst a p) (ih₂ loan dst b p)
  | loan z child ih =>
    obtain ⟨_,sub,ran⟩ := Option.bind_eq_some_iff.mp pass
    exact ih sub (same_slot sub dst) ran

theorem uniform (pass : prepare l env t x y body = some (s,parts)) :
    t.live s = true ∧ (∀ p ∈ parts, p.1 = s) ∧
    (∀ a ∈ actions s parts, a.inputOK t s = true) ∧
    (actions s parts).map (Act.atSlot s) = commands parts := by
  obtain ⟨_,loan,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,dst,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,ran,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  have each := segments loan dst ran
  refine ⟨(lookup_iff.mp dst).2.2,fun p mem => (each p mem).1,?_,?_⟩
  · intro a mem
    obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp mem
    exact (each p hp).2.1 a ha
  · unfold actions commands
    rw [List.map_flatMap,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun p mem => (each p mem).2.2

-- 相邻片段直接传递整个当前单元，包括最近一次读数，溢出时跳过后续片段。
theorem thread_cell (outer : Slot → Nat) (before after : List Act) (c : Cell) :
    runCell outer (before ++ after) c =
      (runCell outer before c).bind (runCell outer after) := by
  induction before generalizing c with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | read | set => exact ih _
    | double | addFrom =>
      simp only [List.cons_append,runCell]
      split
      · exact ih _
      · rfl

theorem simulation {h : Heap} {v : Values} (wf : NoFuture h) (a : Agree t h v)
    (pass : prepare l env t x y body = some (s,parts)) :
    Same t (source (commands parts) h) (withCell v s (actions s parts)) := by
  obtain ⟨live,_,valid,eq⟩ := uniform pass
  rw [← eq,acts_eq valid]
  exact Scalar.simulation wf a (check_acts live valid)

theorem compiled {acts : List Act} (pass : compile l env t x y body = some (s,acts)) :
    ∃ ps, prepare l env t x y body = some (s,ps) ∧ (∀ p ∈ ps, p.1 = s) ∧
      ∀ h v, NoFuture h → Agree t h v →
        Same t (source (commands ps) h) (withCell v s acts) := by
  obtain ⟨⟨_,ps⟩,ready,eq⟩ := Option.map_eq_some_iff.mp pass
  cases eq
  exact ⟨ps,ready,(uniform ready).2.1,fun _ _ wf a => simulation wf a ready⟩

end SHITalgebra.Reborrow
