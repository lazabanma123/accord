import SHITalgebra.Derived.Algebra.Reuse
import SHITalgebra.Core.E.DepFlow
import SHITalgebra.Derived.Algebra.Obligations

/-! 动态依赖的释放投影。按 Flow.Balanced 比较状态，忽略列表顺序与重复。 -/
namespace SHITalgebra.E.Dep.Renew.Reversal
open Owner
open Flow (Balanced)

variable {s t u v : Cursor} {x : Name} {c d : Slot}

-- 只读当前表。汇合后可能同时承担多个父槽的义务。
structure Tag where
  slot : Slot
  parents : Set Slot
  provider : Bool

def tag (s : Cursor) (c : Slot) : Tag :=
  ⟨c,{p | (c,p) ∈ s.links},s.allocators.contains c⟩

theorem tag_eq : tag s c = tag t d ↔ c = d ∧
    (∀ p, (c,p) ∈ s.links ↔ (d,p) ∈ t.links) ∧
    (c ∈ s.allocators ↔ d ∈ t.allocators) := by
  unfold tag
  rw [Tag.mk.injEq,Set.ext_iff,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  rfl

theorem bound (pass : step s (.free x) = some u) : ∃ c, s.frame.env x = some c := by
  have ran := Frame.advance_iff.mp (stepped pass).1
  cases h : s.frame.env x with
  | some c => exact ⟨c,rfl⟩
  | none => simp [Cmd.instr,evalWith,lower,resolve,h] at ran

theorem cut (ok : OK s) (owns : s.frame.env x = some c)
    (pass : step s (.free x) = some u) :
    u.frame.env = put s.frame.env x none ∧
    (∀ a p, (a,p) ∈ u.links ↔ (a,p) ∈ s.links ∧ a ≠ c) ∧
    (∀ a, a ∈ u.allocators ↔ a ∈ s.allocators ∧ a ≠ c) := by
  obtain ⟨advance,_,book,recStep,links,allocs⟩ := stepped pass
  cases recStep
  have ran := Frame.advance_iff.mp advance
  have live := (s.frame.owns.cover c).mpr ⟨x,owns⟩
  simp [Cmd.instr,evalWith,lower,resolve,execute,Table.step,Table.lookup,owns,live] at ran
  have kept (a : Slot) (was : s.frame.table.live a = true) :
      u.frame.table.live a = true ↔ a ≠ c := by
    rw [← ran.2]
    by_cases eq : a = c <;> simp [Table.applyAt,put,eq,was]
  refine ⟨ran.1.symm,fun a p => ?_,fun a => ?_⟩
  · rw [links,Join.retain,List.mem_filter]
    exact and_congr_right fun e => kept a (ok.current e)
  · rw [allocs,List.mem_filter]
    exact and_congr_right fun e => kept a (ok.providers a e)

-- 同一名字的两次成功释放，入口平衡当且仅当出口平衡且被删的那一行相同。
theorem split_iff (left : OK s) (right : OK t)
    (sx : s.frame.env x = some c) (tx : t.frame.env x = some d)
    (one : step s (.free x) = some u) (two : step t (.free x) = some v) :
    Balanced s t ↔ Balanced u v ∧ tag s c = tag t d := by
  obtain ⟨sn,se,sa⟩ := cut left sx one
  obtain ⟨tn,te,ta⟩ := cut right tx two
  rw [tag_eq]
  constructor
  · rintro ⟨frame,edges,providers⟩
    rw [frame] at sx sn
    have eq := Option.some.inj (sx.symm.trans tx)
    subst d
    refine ⟨⟨Frame.same_frame (sn.trans tn.symm) (by simp),?_,?_⟩,
      rfl,fun p => edges (c,p),providers c⟩
    · rintro ⟨a,p⟩
      rw [se,te,edges]
    · intro a
      rw [sa,ta,providers]
  · rintro ⟨⟨frame,edges,providers⟩,rfl,row,kind⟩
    refine ⟨Frame.same_frame ?_ (by simp),?_,?_⟩
    · funext y
      by_cases eq : y = x
      · rw [eq,sx,tx]
      · rw [frame] at sn
        simpa [put,eq] using congrFun (sn.symm.trans tn) y
    · rintro ⟨a,p⟩
      by_cases eq : a = c
      · exact eq.symm ▸ row p
      · simpa [se,te,eq] using edges (a,p)
    · intro a
      by_cases eq : a = c
      · exact eq.symm ▸ kind
      · simpa [sa,ta,eq] using providers a

-- 有候选创建且能执行时，比较局部标注就能判定是否恢复，无需再比整张入口表。
theorem replay_iff {i : Cmd} {n : Nat} (ok : OK s) (sx : s.frame.env x = some c)
    (pass : step s (.free x) = some u) (create : i.instr = .create x d n)
    (again : step u i = some t) :
    Balanced s t ↔ tag s c = tag t d := by
  have back := create_free (stepped pass).2.1 create again
  have ran := Frame.advance_iff.mp (stepped again).1
  rw [create] at ran
  have tx : t.frame.env x = some d := by
    cases h : u.frame.env x <;> cases live : u.frame.table.live d <;>
      simp [evalWith,lower,resolve,execute,Table.step,h,live] at ran
    rw [← ran.1]
    simp [put]
  rw [split_iff ok (stepped again).2.1 sx tx pass back]
  exact and_iff_right ⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem tag_join (s t : Cursor) (c : Slot) :
    tag (Flow.join s t) c = ⟨c,(tag s c).parents ∪ (tag t c).parents,
      (tag s c).provider && (tag t c).provider⟩ := by
  unfold tag
  rw [Tag.mk.injEq]
  refine ⟨rfl,Set.ext fun p => Flow.links_iff,?_⟩
  rw [Bool.eq_iff_iff,Bool.and_eq_true,List.contains_iff_mem,Flow.providers_iff,
    List.contains_iff_mem,List.contains_iff_mem]

-- 单次原语创建无法恢复带两个不同候选父槽的汇合摘要。
theorem no_single_create {i : Cmd} {n : Nat} {a b : Slot}
    (ok : OK u) (create : i.instr = .create x c n) (again : step u i = some t)
    (left : (c,a) ∈ s.links) (right : (c,b) ∈ s.links) (ne : a ≠ b) :
    ¬ Balanced s t := by
  intro same
  have ea := (same.2.1 _).mp left
  have eb := (same.2.1 _).mp right
  cases i with
  | free => contradiction
  | event e =>
    cases e <;> simp [Cmd.instr,Creation.Event.instr] at create
    · obtain ⟨rfl,rfl,rfl⟩ := create
      exact root ok again a ea
    · obtain ⟨rfl,rfl,rfl⟩ := create
      obtain ⟨_,_,_,_,_,unique⟩ := allocated ok again
      exact ne (((unique a).mp ea).trans ((unique b).mp eb).symm)

end SHITalgebra.E.Dep.Renew.Reversal
