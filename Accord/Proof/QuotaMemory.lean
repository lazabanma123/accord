import Accord.Proof.QuotaBase

/-! 成功的整槽操作在一个位置加减一份额度，默认堆除外。 -/
namespace Accord.Run.Quota
open SHITalgebra
variable {f g : Frame} {x y s v : Nat}

def Permitted : Owner.Instr → Prop
  | .move i j => i ≠ 0 ∧ j ≠ 0
  | _ => True

private theorem changeOne (data : ∀ i, i ≠ s → g.heap.data i = f.heap.data i)
    (trees : g.trees = f.trees) {n} (lt : s < n) :
    sum (unitCost f) n + (g.heap.data s).isSome.toNat =
      sum (unitCost g) n + (f.heap.data s).isSome.toNat := by
  have eq := sum_change (u := unitCost f) (v := unitCost g) (s := s) (fun i ne => by
    rw [unitCost,unitCost,data i ne,trees]) lt
  rw [unitCost,unitCost,trees] at eq
  omega

theorem Balance.install (empty : f.heap.data s = none) (slot : g.heap.data = put f.heap.data s (some v))
    (fresh : f.env x = none) (name : g.env = put f.env x (some s))
    (trees : g.trees = f.trees)
    (paid : if x = 0 then g.exec.remaining = f.exec.remaining else
      f.exec.remaining ≠ some 0 ∧ g.exec.remaining = f.exec.remaining.map (· - 1)) :
    Balance f g := by
  refine ⟨s+1,fun n big => ?_⟩
  have count := changeOne (s := s) (fun i ne => by simp [slot,put,ne]) trees (n := n) big
  rw [empty,slot] at count
  simp only [put,↓reduceIte,Option.isSome_some,Option.isSome_none,Bool.toNat_true,Bool.toNat_false] at count
  by_cases zero : x = 0
  · subst x
    simp only [↓reduceIte] at paid
    rw [total,total,paid,name,fresh]
    cases f.exec.remaining <;> simp [put] <;> omega
  simp only [zero,↓reduceIte] at paid
  rw [total,total,paid.2,name]
  have no := paid.1
  cases eq : f.exec.remaining <;> simp [put,Ne.symm zero,eq] at no ⊢ <;> omega

theorem Balance.retire (old : f.heap.data s = some v) (slot : g.heap.data = put f.heap.data s none)
    (source : f.env x = some s) (name : g.env = put f.env x none)
    (trees : g.trees = f.trees)
    (paid : if x = 0 then g.exec.remaining = f.exec.remaining else
      g.exec.remaining = f.exec.remaining.map (· + 1)) :
    Balance f g := by
  refine ⟨s+1,fun n big => ?_⟩
  have count := changeOne (s := s) (fun i ne => by simp [slot,put,ne]) trees (n := n) big
  rw [old,slot] at count
  simp only [put,↓reduceIte,Option.isSome_some,Option.isSome_none,Bool.toNat_true,Bool.toNat_false] at count
  by_cases zero : x = 0
  · subst x
    simp only [↓reduceIte] at paid
    rw [total,total,paid,name,source]
    cases f.exec.remaining <;> simp [put] <;> omega
  simp only [zero,↓reduceIte] at paid
  rw [total,total,paid,name]
  cases f.exec.remaining <;> simp [put,Ne.symm zero] <;> omega

theorem Balance.update {w} (old : f.heap.data s = some v)
    (slot : g.heap.data = put f.heap.data s (some w)) (name : g.env = f.env)
    (trees : g.trees = f.trees) (money : g.exec.remaining = f.exec.remaining) : Balance f g := by
  refine .of_sum (by rw [name]) money ⟨s+1,fun n big => ?_⟩
  have count := changeOne (s := s) (fun i ne => by simp [slot,put,ne]) trees (n := n) big
  rw [old,slot] at count
  simpa [put] using count

end Accord.Run.Quota
