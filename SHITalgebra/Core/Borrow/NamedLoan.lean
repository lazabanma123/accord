import SHITalgebra.Core.Borrow.LocalLoan

/-! 一个独占借用块。左值固定为本次借用名，右侧的名字沿用外层借用表。
名字检查完成后，参考路径统一读槽，单元路径按槽身份挑选加数。 -/
namespace SHITalgebra.NamedLoan
open Owner.Borrow Scalar LocalLoan

inductive Step (α : Type) where
  | read
  | set (n : Fin limit)
  | add (src : α)

def lookup (l : Loans) (env : Owner.Env) (t : Table) (z : Owner.Name) : Option Slot :=
  let r := l.root z
  if (l.gate r).allows r z .shared then (env r).filter t.live else none

def bindStep (l : Loans) (env : Owner.Env) (t : Table) :
    Step Owner.Name → Option (Step Slot)
  | .read => some .read
  | .set n => some (.set n)
  | .add z => (lookup l env t z).map Step.add

abbrev Body := List (Step Owner.Name)
abbrev Resolved := List (Step Slot)

def bindBlock (l : Loans) (env : Owner.Env) (t : Table) (x y : Owner.Name)
    (body : Body) : Option (Slot × Resolved) := do
  let inner ← enter l env .excl x y
  let s ← lookup inner env t y
  let steps ← body.mapM (bindStep inner env t)
  return (s,steps)

def reference (s : Slot) : Step Slot → Cmd
  | .read => .read s
  | .set n => .write s (.lit n)
  | .add b => .write s (.add s b)

def route (s : Slot) : Step Slot → Act
  | .read => .read
  | .set n => .set n
  | .add b => if b = s then .double else .addFrom b

variable {l inner : Loans} {env : Owner.Env} {t : Table} {x y z : Owner.Name}
  {s b : Slot} {body : Body} {steps : Resolved}

theorem lookup_iff : lookup l env t z = some b ↔
    (l.gate (l.root z)).allows (l.root z) z .shared = true ∧
    env (l.root z) = some b ∧ t.live b = true := by
  unfold lookup
  dsimp only
  split <;> simp_all [Option.filter_eq_some_iff]

-- 同槽的两个名字中，只有独占持有者能读。不同槽也必须先通过各自的门。
theorem same_holder (ok : Owner.OwnOK env t) (loan : enter l env .excl x y = some inner)
    (dst : lookup inner env t y = some s) (src : lookup inner env t z = some b) :
    b = s ↔ z = y := by
  constructor
  · rintro rfl
    obtain ⟨gate,bound,_⟩ := lookup_iff.mp src
    have eq := ok.unique bound (lookup_iff.mp dst).2.1
    obtain ⟨root,writer,_⟩ := access_granted loan
    rw [eq,root] at gate
    exact (exclusive_unique writer gate).symm
  · rintro rfl
    exact Option.some.inj (src.symm.trans dst)

private theorem mapped (pass : body.mapM (bindStep inner env t) = some steps) :
    (∀ z, .add z ∈ body → ∃ b, lookup inner env t z = some b ∧ .add b ∈ steps) ∧
    (∀ b, .add b ∈ steps → t.live b = true) := by
  induction body generalizing steps with
  | nil => cases pass; simp
  | cons i rest ih =>
    rw [List.mapM_cons] at pass
    obtain ⟨j,head,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨inputs,live⟩ := ih more
    constructor
    · intro z mem
      rcases List.mem_cons.mp mem with rfl | old
      · obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp head
        exact ⟨b,h,List.mem_cons_self⟩
      · obtain ⟨b,h,hb⟩ := inputs z old
        exact ⟨b,h,List.mem_cons_of_mem _ hb⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | old
      · cases i with
        | read | set => simp [bindStep] at head
        | add z =>
          obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp head
          cases eq
          exact (lookup_iff.mp h).2.2
      · exact live b old

theorem authorized (pass : bindBlock l env t x y body = some (s,steps))
    (useName : Step.add z ∈ body) :
    ∃ inner b, enter l env .excl x y = some inner ∧ lookup inner env t y = some s ∧
      lookup inner env t z = some b ∧ Step.add b ∈ steps := by
  obtain ⟨i,entered,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,dst,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,more,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  obtain ⟨slot,src,mem⟩ := (mapped more).1 z useName
  exact ⟨i,slot,entered,dst,src,mem⟩

theorem operand (ok : Owner.OwnOK env t) (pass : bindBlock l env t x y body = some (s,steps))
    (useName : Step.add z ∈ body) :
    ∃ b, Step.add b ∈ steps ∧ t.live b = true ∧
      ((z = y ∧ b = s ∧ route s (.add b) = .double) ∨
       (z ≠ y ∧ b ≠ s ∧ route s (.add b) = .addFrom b)) := by
  obtain ⟨i,b,h,dst,src,mem⟩ := authorized pass useName
  have same := same_holder ok h dst src
  refine ⟨b,mem,(lookup_iff.mp src).2.2,?_⟩
  by_cases eq : b = s
  · exact .inl ⟨same.mp eq,eq,by simp [route,eq]⟩
  · exact .inr ⟨mt same.mpr eq,eq,by simp [route,eq]⟩

theorem suspended (loan : enter l env .excl x y = some inner)
    (same : inner.root z = l.root x) (other : z ≠ y) (mem : Step.add z ∈ body) :
    bindBlock l env t x y body = none := by
  cases pass : bindBlock l env t x y body with
  | none => rfl
  | some pair =>
    obtain ⟨s,steps⟩ := pair
    obtain ⟨i,b,h,_,src,_⟩ := authorized pass mem
    have eq := Option.some.inj (h.symm.trans loan)
    subst i
    have gate := (lookup_iff.mp src).1
    rw [same] at gate
    exact (other (exclusive_unique (access_granted loan).2.1 gate).symm).elim

theorem routed (pass : bindBlock l env t x y body = some (s,steps)) :
    t.live s = true ∧ (∀ a ∈ steps.map (route s), a.inputOK t s = true) ∧
    (steps.map (route s)).map (Act.atSlot s) = steps.map (reference s) := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,dst,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,more,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  refine ⟨(lookup_iff.mp dst).2.2,?_,?_⟩
  · intro a mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    cases i with
    | read | set => rfl
    | add b =>
      have live := (mapped more).2 b hi
      by_cases same : b = s <;> simp [route,same,Act.inputOK,live]
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    cases i with
    | read | set => rfl
    | add b => by_cases same : b = s <;> simp [route,same,reference,Act.atSlot]

theorem simulation {h : Heap} {v : Values} (wf : NoFuture h) (a : Agree t h v)
    (pass : bindBlock l env t x y body = some (s,steps)) :
    Same t (source (steps.map (reference s)) h) (withCell v s (steps.map (route s))) := by
  obtain ⟨live,valid,eq⟩ := routed pass
  rw [← eq,acts_eq valid]
  exact Scalar.simulation wf a (check_acts live valid)

end SHITalgebra.NamedLoan
