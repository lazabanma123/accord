import SHITalgebra.Core.Storage.Impact

/-! 同一入口的有限种分配计划。只合并失效槽，执行使用实际选中的出口。 -/
namespace SHITalgebra.Storage.Alternatives

open Protection (Code)
open Impact (allows analyze)

-- 每条分支从 st 独立开始。列表按成员关系表示并集，重复记录不改变判断。
def collect (st : State) : List Code → Option (List Slot)
  | [] => some []
  | c :: rest => do
    let (_,xs) ← analyze st c
    let ys ← collect st rest
    return xs ++ ys

-- 空列表仅用作递归终点。可执行的选择至少要有一个候选。
def accept (st : State) (plans : List Code) (active : List Slot) : Bool :=
  !plans.isEmpty && (collect st plans).any (fun xs => allows st xs active)

variable {st : State} {plans : List Code} {active lost : List Slot} {code : Code}

private theorem cons_iff :
    collect st (code :: plans) = some lost ↔
      ∃ out xs ys, analyze st code = some (out,xs) ∧ collect st plans = some ys ∧
        lost = xs ++ ys := by
  simp [collect,Option.bind_eq_some_iff]
  grind

private theorem both {xs ys : List Slot} :
    allows st (xs ++ ys) active = true ↔
      allows st xs active = true ∧ allows st ys active = true := by
  simp only [Impact.allows_iff,List.mem_append,not_or]
  grind

private theorem collect_iff (cover : Covers st) (valid : Valid st) :
    (∃ xs, collect st plans = some xs ∧ allows st xs active = true) ↔
      (∀ s ∈ active, st.table.live s = true) ∧
      ∀ c ∈ plans, ∃ out, Protection.check active st c = some out := by
  induction plans with
  | nil => simp [collect,Impact.allows_iff]
  | cons c rest ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_,col,pass⟩
      obtain ⟨out,xs,ys,plan,tail,rfl⟩ := cons_iff.mp col
      obtain ⟨left,right⟩ := both.mp pass
      obtain ⟨alive,all⟩ := ih.mp ⟨ys,tail,right⟩
      exact ⟨alive,⟨out,(Impact.accepts cover valid plan).mpr left⟩,all⟩
    · rintro ⟨alive,⟨out,ok⟩,all⟩
      obtain ⟨xs,plan,left⟩ := (Impact.check_iff cover valid).mp ok
      obtain ⟨ys,tail,right⟩ := ih.mpr ⟨alive,all⟩
      exact ⟨xs ++ ys,cons_iff.mpr ⟨out,xs,ys,plan,tail,rfl⟩,both.mpr ⟨left,right⟩⟩

theorem accept_iff (cover : Covers st) (valid : Valid st) :
    accept st plans active = true ↔ plans ≠ [] ∧
      ∀ c ∈ plans, ∃ out, Protection.check active st c = some out := by
  have eq : accept st plans active = true ↔ plans ≠ [] ∧
      ∃ xs, collect st plans = some xs ∧ allows st xs active = true := by
    cases h : collect st plans <;> simp [accept,h]
  rw [eq,collect_iff cover valid]
  constructor
  · exact fun ⟨ne,_,all⟩ => ⟨ne,all⟩
  · rintro ⟨ne,all⟩
    obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨out,pass⟩ := all c mem
    obtain ⟨_,_,ok⟩ := (Impact.check_iff cover valid).mp pass
    exact ⟨ne,fun s hs => (Impact.allows_iff.mp ok s hs).1,all⟩


-- 清单中的每个入口活槽都有一条实际列出的冲突分支。
theorem conflict_iff {s : Slot} (cover : Covers st) (valid : Valid st)
    (summary : collect st plans = some lost) (live : st.table.live s = true) :
    s ∈ lost ↔ ∃ c ∈ plans, Protection.check [s] st c = none := by
  induction plans generalizing lost with
  | nil => cases summary; simp
  | cons c rest ih =>
    obtain ⟨out,xs,ys,plan,tail,rfl⟩ := cons_iff.mp summary
    rw [List.mem_append,Impact.conflict_iff cover valid plan live,ih tail]
    simp [List.mem_cons]

-- 实际走到的候选使用自己的出口。只要候选覆盖了选择，就能逐前缀使用原借用。
theorem every_prefix {part : List Proposal} (cover : Covers st) (valid : Valid st)
    (pass : accept st plans active = true) (chosen : code ∈ plans)
    (pre : part <+: Protection.erase code) :
    ∃ mid, run st part = some mid ∧ Valid mid ∧ Impact.Held active st.block mid := by
  obtain ⟨out,ok⟩ := ((accept_iff cover valid).mp pass).2 code chosen
  exact Protection.all_prefix cover valid ok pre

-- 调用方必须证明所有满足前置条件的执行都会选中候选之一。
theorem preserves {original : Slot → Block} {pre : State → Prop}
    {candidates : State → List Code} {choose : State → Code}
    (covered : ∀ a, pre a → choose a ∈ candidates a) :
    Contract.Preserves (fun a => run a (Protection.erase (choose a)))
      (Impact.Held active original)
      (fun a => Covers a ∧ Valid a ∧ pre a ∧ accept a (candidates a) active = true)
      (fun a => Covers a ∧ Valid a) := by
  rintro a ⟨cover,valid,req,pass⟩ held
  obtain ⟨b,ok⟩ := ((accept_iff cover valid).mp pass).2 (choose a) (covered a req)
  obtain ⟨xs,plan,allow⟩ := (Impact.check_iff cover valid).mp ok
  exact Impact.preserves (code := choose a) a ⟨cover,valid,b,xs,plan,allow⟩ held

-- lower 是已经证明的可用容量下界。need 包含调用方计入的对齐开销。
def capacityPlans (lower need : Nat) (stay move : Code) : List Code :=
  if need ≤ lower then [stay] else [stay,move]

def select (remaining need : Nat) (stay move : Code) : Code :=
  if need ≤ remaining then stay else move

theorem capacity_covers {lower remaining need : Nat} {stay move : Code}
    (bound : lower ≤ remaining) :
    select remaining need stay move ∈ capacityPlans lower need stay move := by
  unfold select capacityPlans
  split <;> split <;> first | omega | simp


-- 若已知的容量信息只有下界，每个保留的候选都能由一个满足下界的值选中。
theorem capacity_witness {lower need : Nat} {stay move : Code}
    (mem : code ∈ capacityPlans lower need stay move) :
    ∃ remaining, lower ≤ remaining ∧ select remaining need stay move = code := by
  unfold capacityPlans at mem
  split at mem
  · rename_i fits
    simp only [List.mem_singleton] at mem
    exact ⟨lower,Nat.le_refl _,by simp [select,mem,fits]⟩
  · rename_i short
    simp at mem
    rcases mem with rfl | rfl
    · exact ⟨need,by omega,by simp [select]⟩
    · exact ⟨lower,Nat.le_refl _,by simp [select,short]⟩

theorem capacity_iff {lower need : Nat} {stay move : Code}
    (cover : Covers st) (valid : Valid st) :
    accept st (capacityPlans lower need stay move) active = true ↔
      ∀ remaining, lower ≤ remaining →
        ∃ out, Protection.check active st (select remaining need stay move) = some out := by
  rw [accept_iff cover valid]
  constructor
  · exact fun ⟨_,all⟩ _ bound => all _ (capacity_covers bound)
  · intro safe
    refine ⟨by unfold capacityPlans; split <;> simp,?_⟩
    intro c mem
    obtain ⟨remaining,bound,rfl⟩ := capacity_witness mem
    exact safe remaining bound

end SHITalgebra.Storage.Alternatives
