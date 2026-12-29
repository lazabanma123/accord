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
