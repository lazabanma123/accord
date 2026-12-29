import SHITalgebra.Core.Storage.Protection
import SHITalgebra.Core.Owner.Preserves

/-! 对给定的入口存储和父操作计划，先算出途中失效的槽，再与外部借用比对。
计划内新开的保护范围仍在各自入口检查。 -/
namespace SHITalgebra.Storage.Impact

open Protection (Code)

def allows (st : State) (lost active : List Slot) : Bool :=
  active.all fun s => st.table.live s && !lost.contains s

-- 每条原子操作比较前后的活槽。即使后续重建同槽，也保留这次失效记录。
def analyze (st : State) : Code → Option (State × List Slot)
  | .skip => some (st,[])
  | .act p => do
    let out ← Protection.check [] st (.act p)
    return (out, st.slots.filter fun s => !out.table.live s)
  | .seq a b => do
    let (mid,xs) ← analyze st a
    let (out,ys) ← analyze mid b
    return (out,xs ++ ys)
  | .scope s body => do
    let (out,lost) ← analyze st body
    if allows st lost [s] then some (out,lost) else none

variable {st out : State} {code : Code} {active lost : List Slot}

theorem allows_iff : allows st lost active = true ↔
    ∀ s ∈ active, st.table.live s = true ∧ s ∉ lost := by
  simp [allows,List.all_eq_true]

private theorem single {p : Proposal} (cover : Covers st) :
    Protection.check active st (.act p) = some out ↔
      ∃ xs, analyze st (.act p) = some (out,xs) ∧ allows st xs active = true := by
  rw [Protection.act_iff]
  unfold Covers at cover
  simp [analyze,Option.bind_eq_some_iff,Protection.act_iff,allows_iff]
  grind

private theorem next_ok (cover : Covers st) (valid : Valid st)
    (pass : Protection.check active st code = some out) : Covers out ∧ Valid out ∧
      ∀ s ∈ active, out.table.live s = true := by
  obtain ⟨inv,safe,_⟩ := run_sound cover valid (Protection.replay pass)
  exact ⟨inv,safe,fun s mem => (Pinned.replay ((Protection.check_iff.mp pass).2 s mem)).2.2⟩


private theorem seq_iff {a b : Code} :
    analyze st (.seq a b) = some (out,lost) ↔
      ∃ mid xs ys, analyze st a = some (mid,xs) ∧ analyze mid b = some (out,ys) ∧
        lost = xs ++ ys := by
  simp [analyze,Option.bind_eq_some_iff]
  grind

private theorem scope_iff {s : Slot} :
    analyze st (.scope s code) = some (out,lost) ↔
      analyze st code = some (out,lost) ∧ allows st lost [s] = true := by
  cases h : analyze st code with
  | none => simp [analyze,h]
  | some pair =>
    obtain ⟨mid,xs⟩ := pair
    cases test : allows st xs [s] <;> simp [analyze,h,test] <;> grind

-- 不需要预先知道外部保护了哪些槽。对同一个入口，可用同一份结果回答任意保护集合。
theorem check_iff (cover : Covers st) (valid : Valid st) :
    Protection.check active st code = some out ↔
      ∃ xs, analyze st code = some (out,xs) ∧ allows st xs active = true := by
  induction code generalizing st out active with
  | skip =>
    simp [Protection.check,analyze,allows,List.all_eq_true,and_comm]
    grind
  | act p => exact single cover
  | scope s body ih =>
    rw [Protection.check,ih cover valid]
    simp only [scope_iff,allows,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      and_assoc]
  | seq a b ia ib =>
    rw [Protection.check,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨mid,left,right⟩
      obtain ⟨inv,safe,_⟩ := next_ok cover valid left
      obtain ⟨xs,first,hx⟩ := (ia cover valid).mp left
      obtain ⟨ys,second,hy⟩ := (ib inv safe).mp right
      refine ⟨xs ++ ys,seq_iff.mpr ⟨mid,xs,ys,first,second,rfl⟩,allows_iff.mpr ?_⟩
      intro s mem
      obtain ⟨live,nx⟩ := allows_iff.mp hx s mem
      have ny := (allows_iff.mp hy s mem).2
      exact ⟨live,by simp [nx,ny]⟩
    · rintro ⟨_,pass,permitted⟩
      obtain ⟨mid,xs,ys,first,second,rfl⟩ := seq_iff.mp pass
      have allow := allows_iff.mp permitted
      have left := (ia (active := active) cover valid).mpr ⟨xs,first,allows_iff.mpr
        (fun s mem => ⟨(allow s mem).1,fun h => (allow s mem).2 (List.mem_append_left _ h)⟩)⟩
      obtain ⟨inv,safe,live⟩ := next_ok cover valid left
      exact ⟨mid,left,(ib inv safe).mpr ⟨ys,second,allows_iff.mpr
        (fun s mem => ⟨live s mem,fun h => (allow s mem).2 (List.mem_append_right _ h)⟩)⟩⟩


theorem accepts (cover : Covers st) (valid : Valid st)
    (plan : analyze st code = some (out,lost)) :
    Protection.check active st code = some out ↔ allows st lost active = true := by
  rw [check_iff cover valid]
  simp [plan]

-- 对每个入口活槽，清单精确刻画原检查器拒绝的单槽保护。
theorem conflict_iff {s : Slot} (cover : Covers st) (valid : Valid st)
    (plan : analyze st code = some (out,lost)) (live : st.table.live s = true) :
    s ∈ lost ↔ Protection.check [s] st code = none := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp [Option.mem_def,check_iff cover valid,plan,allows,live]

def Held (active : List Slot) (original : Slot → Block) (st : State) : Prop :=
  ∀ s ∈ active, st.table.live s = true ∧ st.block s = original s ∧
    (original s).valid st.memory

theorem every_prefix {part : List Proposal} (cover : Covers st) (valid : Valid st)
    (plan : analyze st code = some (out,lost)) (ok : allows st lost active = true)
    (pre : part <+: Protection.erase code) :
    ∃ mid, run st part = some mid ∧ Valid mid ∧ Held active st.block mid :=
  Protection.all_prefix cover valid ((accepts cover valid plan).mpr ok) pre

-- 执行只重放计划，不携带影响清单。对后续步骤沿用最初的块描述。
theorem preserves {original : Slot → Block} :
    Contract.Preserves (fun st => run st (Protection.erase code)) (Held active original)
      (fun st => Covers st ∧ Valid st ∧ ∃ out xs,
        analyze st code = some (out,xs) ∧ allows st xs active = true)
      (fun st => Covers st ∧ Valid st) := by
  rintro a ⟨cover,valid,b,xs,plan,ok⟩ held
  obtain ⟨mid,ran,safe,kept⟩ := every_prefix cover valid plan ok (List.prefix_refl _)
  refine ⟨mid,ran,⟨(run_sound cover valid ran).1,safe⟩,?_⟩
  intro s mem
  rw [← (held s mem).2.1]
  exact kept s mem

end SHITalgebra.Storage.Impact
