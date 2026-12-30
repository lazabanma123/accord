import Accord.Interpreter.Runtime

/-! 对照执行器的实际后序清理步骤。这里只数封装在根下的对象，根由原有 F 清理。 -/
namespace Accord.Run.Stored

def objects : List Stored → Nat
  | [] => 0
  | .owned _ children :: rest => objects children + 1 + objects rest
  | .value _ :: rest | .vacant :: rest => objects rest

def due : Work → Nat
  | [] => 0
  | (xs,d) :: ws => objects xs + (if d = 0 then 0 else 1) + due ws

-- 一步或者只在树中移动，或者刚好完成一个非根对象的 F。
theorem step_balance (w : Work) :
    due w = due (step w).2 + (if (step w).1 = 0 then 0 else 1) := by
  cases w with
  | nil => rfl
  | cons head tail =>
    rcases head with ⟨items,d⟩
    cases items with
    | nil => cases d <;> simp [due,step,objects,Nat.add_comm]
    | cons item rest =>
      cases item <;> simp [due,step,objects] <;> omega

-- 累计退还的额度与剩余义务之和不变。工作表为空时，所有子对象的额度恰好退完。
inductive Walk : Work → Nat → Work → Prop where
  | start (w) : Walk w 0 w
  | next {start w n} : Walk start n w →
      Walk start (n + if (step w).1 = 0 then 0 else 1) (step w).2

theorem conserved {w w' n} (h : Walk w n w') : n + due w' = due w := by
  induction h with
  | start => simp
  | @next w _ _ ih =>
    have := step_balance w
    omega

theorem completed {xs n} (h : Walk [(xs,0)] n []) : n = objects xs := by
  simpa [due] using conserved h

end Accord.Run.Stored

namespace Accord.Run
namespace Stored

/-- 当前执行器的工作表清空时恰好归还 due 份配额。预算不足先中断，
    不会在证明中提前计入尚未完成的释放。事件内容不参与余额比较。 -/
theorem drain_exact (label : String) (todo : Work) (f : Frame) :
    ∃ log, drain label todo f =
      if due todo ≤ f.exec.fuel then
        .ok {f with
          exec.fuel := f.exec.fuel - due todo
          exec.remaining := f.exec.remaining.map (· + due todo)
          exec.events := log}
      else .error "LIMIT: 超出解释步数" := by
  induction todo, f using drain.induct label with
  | case1 w f done =>
    simp only [List.isEmpty_iff] at done
    subst w
    exact ⟨f.exec.events, by simp [drain,due]; rfl⟩
  | case2 w f nonempty depth zero ih =>
    have same := step_balance w
    simp only [beq_iff_eq,depth] at zero
    simp only [zero,↓reduceIte,Nat.add_zero] at same
    rw [drain,ite_eq_right nonempty,same]
    simpa only [zero,beq_self_eq_true,↓reduceIte] using ih
  | case3 w f nonempty depth nonzero ih =>
    have more := step_balance w
    simp only [beq_iff_eq,depth] at nonzero
    simp only [nonzero,↓reduceIte] at more
    rw [drain,ite_eq_right nonempty,more]
    simp only [beq_iff_eq,nonzero,↓reduceIte]
    by_cases out : f.exec.fuel = 0
    · exact ⟨none,by simp [tick,out]; rfl⟩
    let g := {f with exec.fuel := f.exec.fuel - 1}
    have ticked : tick f = .ok g := by simp [tick,out,g]; rfl
    obtain ⟨log,eq⟩ := ih g
    refine ⟨log,?_⟩
    rw [ticked]
    rw [show ∀ k : Frame → Check Frame, (Except.ok g >>= k) = k g by intro; rfl,eq]
    simp only [g,Option.map_map,Function.comp_def,
      show ∀ n, n + 1 + due (step w).2 = n + (due (step w).2 + 1) by intro; omega,
      show f.exec.fuel - 1 - due (step w).2 = f.exec.fuel - (due (step w).2 + 1) by omega,
      show (due (step w).2 ≤ f.exec.fuel - 1) = (due (step w).2 + 1 ≤ f.exec.fuel) by
        apply propext; omega]

end Stored

/-- 实际释放子树的返回值保留根槽，除去该根的子树，按子对象个数退回配额。
    无关联子树时，n 为零；根槽本身仍须由 memory 释放。 -/
theorem releaseChildren_exact (f : Frame) (id : Nat) (label : String) :
    let parts := (f.env id).bind fun slot => f.trees[slot]?
    let n := Stored.objects (parts.getD #[]).toList
    let trees := match f.env id, parts with
      | some slot, some _ => f.trees.erase slot
      | _, _ => f.trees
    ∃ log, releaseChildren f id label =
      if n ≤ f.exec.fuel then
        .ok {f with
          trees
          exec.fuel := f.exec.fuel - n
          exec.remaining := f.exec.remaining.map (· + n), exec.events := log}
      else .error "LIMIT: 超出解释步数" := by
  cases slot : f.env id with
  | none =>
    exact ⟨f.exec.events, by simp [releaseChildren,slot,Stored.objects]; rfl⟩
  | some s =>
    cases parts : f.trees[s]? with
    | none =>
      exact ⟨f.exec.events, by simp [releaseChildren,slot,parts,Stored.objects]; rfl⟩
    | some xs =>
      simpa [releaseChildren,slot,parts,Stored.due] using
        Stored.drain_exact label [(xs.toList,0)] {f with trees := f.trees.erase s}

end Accord.Run
