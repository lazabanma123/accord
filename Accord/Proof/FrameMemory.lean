import Accord.Proof.FrameState
import Accord.Proof.TreeCleanup

/-! 解释器的实际槽和腾空记录。创建使用指令给出的实际槽（可以已重新选过），
    只有释放活对象时才推进世代，未激活列只转移其名字。 -/
namespace Accord.Run
open SHITalgebra Physical

namespace Tracked
variable {a f g : Frame}

private theorem ok_bind {α β} (x : α) (k : α → Check β) : (Except.ok x >>= k) = k x := rfl

private theorem logged {test : Prop} [Decidable test] (h : Tracked a f)
    (pass : pure (f := Check) (if test then compact f else f) = Except.ok g) : Tracked a g := by
  cases pass
  split
  · exact h.snapshot
  · exact h

theorem install (h : Tracked a f) {x s n : Nat}
    (env : g.env = put f.env x (some s)) (data : g.heap.data = put f.heap.data s (some n))
    (width : g.width = max f.width (max x s + 1))
    (epoch : g.heap.epoch = f.heap.epoch) (slots : g.released = f.released)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) : Tracked a g := by
  refine ⟨⟨?_,?_,?_⟩,h.toRecords.same epoch slots,host.trans h.runtime⟩ <;>
    intro i hi <;> rw [width] at hi
  · simp [env,put,show i ≠ x by omega,h.names i (by omega)]
  · simp [data,put,show i ≠ s by omega,h.data i (by omega)]
  · exact epoch ▸ h.epochs i (by omega)

theorem retireSlot (h : Tracked a f) {x s : Nat}
    (live : (f.heap.data s).isSome)
    (env : g.env = put f.env x none) (data : g.heap.data = put f.heap.data s none)
    (width : g.width = f.width) (epoch : g.heap.epoch = put f.heap.epoch s (f.heap.epoch s+1))
    (slots : g.released = f.released.insert s)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) : Tracked a g := by
  have lt : s < f.width := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [h.data s bad] at live
    contradiction
  refine ⟨⟨?_,?_,?_⟩,h.toRecords.retire epoch slots,host.trans h.runtime⟩ <;>
    intro i hi <;> rw [width] at hi
  · by_cases same : i = x <;> simp [env,put,same,h.names i hi]
  · simp [data,put,show i ≠ s by omega,h.data i hi]
  · simp [epoch,put,show i ≠ s by omega,h.epochs i hi]

theorem memory {i label} (h : Tracked a f) (ok : Run.memory f i label = .ok g) :
    Tracked a g := by
  cases i with
  | create x s n =>
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,vac,↓reduceIte] at ok; contradiction
    cases stk : popInt f with
    | error => simp only [Run.memory,vac,stk] at ok; contradiction
    | ok pair =>
      obtain ⟨n',r⟩ := pair
      have same := popInt_shape stk
      rw [same] at stk
      simp only [Run.memory,vac,Bool.false_eq_true,↓reduceIte,stk,ok_bind,pure_bind] at ok
      repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
      all_goals
        rename_i ev
        cases binding : f.env x <;> cases empty : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,binding,execute,Heap.step,empty] at ev
        obtain ⟨rfl,rfl⟩ := ev
        exact h.install (x := x) (s := s) (n := encode n') rfl rfl rfl rfl rfl rfl
  | read x =>
    simp only [Run.memory,pure_bind] at ok
    repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases source : f.env x with
      | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,source] at ev
      | some s =>
        cases val : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,source,execute,Heap.step,Heap.lookup,
            val,Heap.applyAt] at ev
        obtain ⟨rfl,rfl⟩ := ev
        exact ⟨⟨h.names,h.data,h.epochs⟩,h.toRecords.same rfl rfl,h.runtime⟩
  | free x =>
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,vac,↓reduceIte] at ok
      cases ok
      exact h.same rfl rfl rfl rfl rfl
    simp only [Run.memory,vac,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
    split at ok
    all_goals try
      obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
      clear ok
      have ok := rest
    all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases source : f.env x with
      | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,source] at ev
      | some s =>
        cases val : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,source,execute,Heap.step,Heap.lookup,
            val,Heap.applyAt] at ev
        obtain ⟨rfl,rfl⟩ := ev
        exact h.retireSlot (x := x) (s := s) (by simp [val]) rfl rfl rfl rfl
          (by simp) rfl
  | move x y =>
    by_cases dest : f.vacant.contains y = true
    · simp only [Run.memory,dest,↓reduceIte] at ok; contradiction
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,dest,vac,Bool.false_eq_true,↓reduceIte] at ok
      split at ok
      · contradiction
      cases ok
      exact h.same rfl rfl rfl rfl rfl
    simp only [Run.memory,dest,vac,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
    split at ok
    all_goals try
      obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
      clear ok
      have ok := rest
    all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases src : f.env x <;> cases dst : f.env y <;>
        simp [Owner.evalWith,Owner.lower,Owner.resolve,src,dst,execute] at ev
      obtain ⟨rfl,rfl⟩ := ev
      have small : x < f.width := by
        apply Nat.lt_of_not_ge
        intro bad
        rw [h.names x bad] at src
        contradiction
      refine ⟨⟨?_,fun i hi => h.data i (Nat.le_trans (Nat.le_max_left _ _) hi),
        fun i hi => h.epochs i (Nat.le_trans (Nat.le_max_left _ _) hi)⟩,
        h.toRecords.same rfl rfl,h.runtime⟩
      intro i hi
      change max f.width (y+1) ≤ i at hi
      simp [Owner.transfer,Owner.swap,Nat.ne_of_gt (Nat.lt_of_lt_of_le small (Nat.le_trans (Nat.le_max_left _ _) hi)),
        show i ≠ y by omega,h.names i (by omega)]
  | write x value =>
    cases stk : popInt f with
    | error =>
      simp only [Run.memory,pure_bind,stk] at ok
      split at ok
      · obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
        repeat' first | contradiction | split at rest
      · contradiction
    | ok pair =>
      obtain ⟨n,r⟩ := pair
      rw [popInt_shape stk] at stk
      simp only [Run.memory,stk,ok_bind,pure_bind] at ok
      split at ok
      all_goals try
        obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
        clear ok
        have ok := rest
      all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
      all_goals
        rename_i ev
        cases src : f.env x with
        | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,src] at ev
        | some s =>
          cases val : f.heap.data s <;>
            simp [Owner.evalWith,Owner.lower,Owner.resolve,src,execute,Heap.step,Heap.lookup,
              val,Heap.applyAt] at ev
          obtain ⟨rfl,rfl⟩ := ev
          refine ⟨⟨h.names,?_,h.epochs⟩,h.toRecords.same rfl rfl,h.runtime⟩
          intro i hi
          change f.width ≤ i at hi
          have ne : i ≠ s := by
            rintro rfl
            rw [h.data i hi] at val
            contradiction
          simp [put,ne,h.data i hi]

theorem children {id label} (h : Tracked a f) (ok : releaseChildren f id label = .ok g) :
    Tracked a g := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  rw [eq] at ok
  split at ok
  · cases ok; exact h.same rfl rfl rfl rfl rfl
  · contradiction

theorem duplicate {src x fromLabel label} (h : Tracked a f)
    (ok : Run.duplicate f src x fromLabel label = .ok g) : Tracked a g := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok; exact h.same rfl rfl rfl rfl rfl
  obtain ⟨_,read,create⟩ := bind_ok ok
  exact (h.memory read).memory create

end Tracked
end Accord.Run
