import SHITalgebra.Core.E.DepRenew
import SHITalgebra.Derived.L1.L1

/-! 动态依赖中的槽位复用。只比较检查结果，保留真实的创建和释放事件。 -/
namespace SHITalgebra.E.Dep.Renew
open Owner
open Creation (Event History)

variable {s u : Cursor} {x : Name} {c : Slot} {n : Nat} {i : Cmd}

-- 不限制此前如何取得或移交资源。用未占用该槽的对照入口比较任意后缀。
theorem after_free {base : Cursor} (ok : OK s) (bound : s.frame.env x = some c)
    (pass : step s (.free x) = some u)
    (names : put s.frame.env x none = base.frame.env)
    (edges : s.links.filter (fun e => e.1 != c) = base.links)
    (providers : s.allocators.filter (· != c) = base.allocators) (tail : List Cmd) :
    run u tail = run base tail := by
  obtain ⟨advance,_,book,recStep,links,allocs⟩ := stepped pass
  cases recStep
  have ran := Frame.advance_iff.mp advance
  have live := (s.frame.owns.cover c).mpr ⟨x,bound⟩
  simp [Cmd.instr,evalWith,lower,resolve,execute,Table.step,Table.lookup,bound,live] at ran
  have frame : u.frame = base.frame := Frame.same_frame (ran.1.symm.trans names) (by simp)
  have kept (p : Slot) (was : s.frame.table.live p = true) :
      u.frame.table.live p = (p != c) := by
    rw [← ran.2]
    by_cases eq : p = c <;> simp [Table.applyAt,put,eq,was]
  have same : u = base := by
    apply (Cursor.mk.injEq ..).mpr
    refine ⟨frame,links.trans (Eq.trans ?_ edges),allocs.trans (Eq.trans ?_ providers)⟩
    · exact List.filter_congr fun _ mem => kept _ (ok.current mem)
    · exact List.filter_congr fun p mem => kept _ (ok.providers p mem)
  rw [same]

private theorem added {b : History} (create : i.instr = .create x c n)
    (recStep : record s i = some b) :
    ∃ kind parent, b = s.book.add c kind parent := by
  cases i with
  | free => contradiction
  | event e =>
    cases e <;> simp [Cmd.instr,Event.instr] at create
    · obtain ⟨rfl,rfl,rfl⟩ := create
      cases recStep; exact ⟨_,none,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := create
      obtain ⟨p,_,more⟩ := Option.bind_eq_some_iff.mp recStep
      split at more
      · cases more; exact ⟨_,some p,rfl⟩
      · contradiction

-- 即使新资源本身是分配器或另有父槽，立即清理后也精确恢复入口。
theorem create_free (ok : OK s) (create : i.instr = .create x c n)
    (pass : step s i = some u) : step u (.free x) = some s := by
  obtain ⟨advance,_,b,recStep,edges,providers⟩ := stepped pass
  rw [create] at advance
  obtain ⟨dead,live⟩ := fresh advance
  have name := ((s.frame.owns.create_iff x c n).mp
    (Option.isSome_iff_exists.mpr ⟨_,Frame.advance_iff.mp advance⟩)).1
  obtain ⟨g,first,_,changed,back⟩ := L1.scope_steps name dead n
  cases Option.some.inj (first.symm.trans advance)
  obtain ⟨kind,parent,rfl⟩ := added create recStep
  have keep (p : Slot) (h : s.frame.table.live p = true) : u.frame.table.live p = true := by
    rw [changed]
    simp [put,h]
  have old : Join.retain s.links u.frame.table = s.links :=
    List.filter_eq_self.mpr fun ⟨_,_⟩ mem => keep _ (ok.current mem)
  have oldA : s.allocators.filter u.frame.table.live = s.allocators :=
    List.filter_eq_self.mpr fun p mem => keep p (ok.providers p mem)
  have restore : s.links.filter (fun e => s.frame.table.live e.1) = s.links :=
    List.filter_eq_self.mpr fun ⟨_,_⟩ mem => ok.current mem
  have restoreA : s.allocators.filter s.frame.table.live = s.allocators :=
    List.filter_eq_self.mpr ok.providers
  unfold Join.retain at old
  have links : u.links.filter (fun e => s.frame.table.live e.1) = s.links := by
    rw [edges]
    cases parent <;> simp [History.add,Cursor.book,Join.retain,live,dead,old,restore]
  have allocs : u.allocators.filter s.frame.table.live = s.allocators := by
    rw [providers]
    cases kind <;> simp [History.add,Cursor.book,live,dead,oldA,restoreA]
  have valid : Bundle.valid u.links s.frame.table = true := by
    apply (Bundle.valid_iff ..).mpr
    intro a p mem alive
    apply ok.valid _ alive
    rw [← links]
    exact List.mem_filter.mpr ⟨mem,alive⟩
  simp [guard,step,record,Cmd.instr,back,Cursor.book,valid,History.retain,links,allocs]

theorem reuse (ok : OK s) (create : i.instr = .create x c n)
    (pass : step s i = some u) (tail : List Cmd) :
    run s (i :: .free x :: tail) = run s tail := by
  simp [run,pass,create_free ok create pass]

-- 同名同槽、同一分配器重建，连完整的检查状态都相同，实例却已经中断。
theorem rebuilt (ok : OK s) (create : i.instr = .create x c n)
    (pass : step s i = some u) :
    run u [.free x,i] = run u [] ∧ Stays u c [] ∧ ¬ Stays u c [.free x,i] := by
  have back := create_free ok create pass
  have first := (stepped pass).1
  rw [create] at first
  have dead := (fresh first).1
  simp [run,Stays,back,pass,dead]

end SHITalgebra.E.Dep.Renew
