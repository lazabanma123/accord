import SHITalgebra.Core.Control.Join

/-! while 的条件可以访问资源。先执行条件，再在判断点把
“执行块体并重新求值条件”与“空路径退出”汇合。 -/
namespace SHITalgebra.Owner

-- n 是实际走过的真分支数。最后一次求值走假分支。展开只用于描述执行。
def unroll (test body : List Instr) : Nat → List Instr
  | 0 => test
  | n + 1 => test ++ (body ++ unroll test body n)

namespace Frame

variable {aliases : List Alias} {f g m : Frame aliases} {test body tail : List Instr}

def loop? (f : Frame aliases) (round : List Instr) : Option (Frame aliases) :=
  f.join? fun b => some (if b then round else [])

def checkWhile (f : Frame aliases) (test body : List Instr) : Option (Frame aliases) :=
  (f.advance test).bind fun head => head.loop? (body ++ test)

-- 空路径把公共出口固定为本轮入口。
theorem loop_iff : f.loop? body = some g ↔ f.advance body = some f ∧ g = f := by
  rw [loop?, join_iff]
  constructor
  · intro both
    have idle : f.advance [] = some g := advance_iff.mpr (both false)
    have eq : g = f := Option.some.inj (idle.symm.trans (advance_iff.mpr rfl))
    subst g
    exact ⟨advance_iff.mpr (both true), rfl⟩
  · rintro ⟨step, rfl⟩ b
    cases b
    · rfl
    · exact advance_iff.mp step

theorem checkWhile_iff : f.checkWhile test body = some g ↔
    f.advance test = some g ∧ g.advance (body ++ test) = some g := by
  unfold checkWhile
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨head, first, joined⟩
    obtain ⟨again, rfl⟩ := loop_iff.mp joined
    exact ⟨first, again⟩
  · rintro ⟨first, again⟩
    exact ⟨g, first, loop_iff.mpr ⟨again, rfl⟩⟩

private theorem after_iff {a b : List Instr} (first : f.advance a = some m) :
    f.advance (a ++ b) = some g ↔ m.advance b = some g := by
  rw [advance_iff, eval_append, advance_iff.mp first, advance_iff]
  rfl

-- 精确刻画严格回边条件。所有有限展开都通过检查且出口相同。
theorem unroll_iff : f.checkWhile test body = some g ↔
    ∀ n, f.advance (unroll test body n) = some g := by
  rw [checkWhile_iff]
  constructor
  · rintro ⟨first, again⟩
    have cycles (n : Nat) : g.advance (body ++ unroll test body n) = some g := by
      induction n with
      | zero => exact again
      | succ n ih =>
        rw [unroll, ← List.append_assoc, after_iff again]
        exact ih
    intro n
    cases n with
    | zero => exact first
    | succ n => exact (after_iff first).mpr (cycles n)
  · intro all
    have first : f.advance test = some g := all 0
    exact ⟨first, (after_iff first).mp (all 1)⟩

-- 只检查一次后缀，不要求每轮恢复载荷或具体世代。
theorem while_then_sound {h : Heap} (wf : NoFuture h) (entry : project h = f.table)
    (accepted : (f.checkWhile test body).bind (fun mid => mid.advance tail) = some g)
    (n : Nat) :
    ∃ k, evalWith Heap.step f.env h (unroll test body n ++ tail) = some (g.env, k) ∧
      project k = g.table ∧ NoFuture k := by
  obtain ⟨_, loop, after⟩ := Option.bind_eq_some_iff.mp accepted
  have typed := advance_iff.mp ((after_iff (unroll_iff.mp loop n)).mpr after)
  rw [← entry] at typed
  exact (sound wf (entry.symm ▸ f.owns) typed).2

-- 直线循环与带跳转的路径都可在任意指令边界截取前缀。
theorem prefix_sound {h : Heap} {part code : List Instr}
    (wf : NoFuture h) (entry : project h = f.table)
    (full : evalWith Table.step f.env f.table code = some (g.env, g.table)) (pre : part <+: code) :
    ∃ e k, evalWith Heap.step f.env h part = some (e, k) ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨rest, split⟩ := pre
  rw [← split, eval_append, ← entry] at full
  obtain ⟨⟨e, t⟩, first, _⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨owns, k, ran, proj, safe⟩ := sound wf (entry.symm ▸ f.owns) first
  exact ⟨e, k, ran, proj.symm ▸ owns, safe⟩

-- 也覆盖停在条件或块体中间的有限前缀。无须假定循环最终会退出。
theorem while_prefix_sound {h : Heap} {n : Nat} {part : List Instr}
    (wf : NoFuture h) (entry : project h = f.table)
    (accepted : f.checkWhile test body = some g) (pre : part <+: unroll test body n) :
    ∃ e k, evalWith Heap.step f.env h part = some (e, k) ∧ OwnOK e (project k) ∧ NoFuture k :=
  prefix_sound wf entry (advance_iff.mp (unroll_iff.mp accepted n)) pre

end Frame
end SHITalgebra.Owner
