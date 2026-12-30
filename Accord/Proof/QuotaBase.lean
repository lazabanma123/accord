import Accord.Proof.TreeCleanup

/-! 解释器可选的分配额度。活槽和收在槽下的所有子对象各占一份；
    默认堆本身不计。比较充分大的有限前缀，允许两个帧使用不同的槽号和宽度。
    所有计数都只用于证明，不进入执行器。 -/
namespace Accord.Run.Quota
open SHITalgebra

def sum (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum u n + u n

def unitCost (f : Frame) (i : Nat) : Nat :=
  (f.heap.data i).isSome.toNat + Stored.objects (f.trees[i]?.getD #[]).toList

def total (f : Frame) (n : Nat) : Option Int :=
  f.exec.remaining.map fun r => (r : Int) + sum (unitCost f) n - (f.env 0).isSome.toNat

def Balance (f g : Frame) : Prop := ∃ cut, ∀ n ≥ cut, total f n = total g n

variable {f g h : Frame} {s n : Nat} {u v : Nat → Nat}

theorem sum_change (elsewhere : ∀ i, i ≠ s → u i = v i) (lt : s < n) :
    sum u n + v s = sum v n + u s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases atEnd : n = s
    · subst n
      have before : ∀ i ≤ s, sum u i = sum v i := by
        intro i
        induction i with
        | zero => intro; rfl
        | succ i step =>
          intro small
          rw [sum,sum,step (by omega),elsewhere i (by omega)]
      rw [before s (by omega)]
      omega
    rw [elsewhere n atEnd]
    have := ih (by omega)
    omega

theorem Balance.refl (f : Frame) : Balance f f := ⟨0,fun _ _ => rfl⟩

theorem Balance.symm (h : Balance f g) : Balance g f := by
  obtain ⟨k,eq⟩ := h
  exact ⟨k,fun i ge => (eq i ge).symm⟩

theorem Balance.trans (l : Balance f g) (r : Balance g h) : Balance f h := by
  obtain ⟨a,le⟩ := l
  obtain ⟨b,ri⟩ := r
  exact ⟨max a b,fun i ge => (le i (by omega)).trans (ri i (by omega))⟩

theorem Balance.of_sum (base : g.env 0 = f.env 0) (money : g.exec.remaining = f.exec.remaining)
    (equal : ∃ k, ∀ n ≥ k, sum (unitCost f) n = sum (unitCost g) n) :
    Balance f g := by
  obtain ⟨k,eq⟩ := equal
  exact ⟨k,fun n big => by rw [total,total,base,money,eq n big]⟩

theorem Balance.same (base : g.env 0 = f.env 0) (data : g.heap.data = f.heap.data)
    (trees : g.trees = f.trees) (money : g.exec.remaining = f.exec.remaining) :
    Balance f g := by
  have eq : unitCost f = unitCost g := by funext i; rw [unitCost,unitCost,data,trees]
  exact .of_sum base money ⟨0,fun _ _ => by rw [eq]⟩

theorem Balance.empty (bal : Balance f g)
    (a : f.env 0 = none) (b : ∀ i, f.heap.data i = none) (c : f.trees.isEmpty)
    (x : g.env 0 = none) (y : ∀ i, g.heap.data i = none) (z : g.trees.isEmpty) :
    g.exec.remaining = f.exec.remaining := by
  have zero {t : Frame} (env : t.env 0 = none) (data : ∀ i, t.heap.data i = none)
      (trees : t.trees.isEmpty) (n) : total t n = t.exec.remaining.map Nat.cast := by
    have off : ∀ i, unitCost t i = 0 := by
      intro i
      have un := Std.HashMap.isEmpty_iff_forall_not_mem.mp trees i
      simp [unitCost,data,Std.HashMap.getElem?_eq_none un,Stored.objects]
    have s0 : sum (unitCost t) n = 0 := by
      induction n with
      | zero => rfl
      | succ n prev => rw [sum,off,prev]
    cases h : t.exec.remaining <;> simp [total,s0,env,h]
  obtain ⟨k,eq⟩ := bal
  have e := eq k (by omega)
  rw [zero a b c,zero x y z] at e
  cases ef : f.exec.remaining <;> cases eg : g.exec.remaining <;>
    simp [ef,eg] at e ⊢ <;> omega

end Accord.Run.Quota
