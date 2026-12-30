import Accord.Proof.ReturnBasis
import Accord.Proof.ReturnLoops

/-! 两个归还循环共用物理接管和逻辑名字的对应。 -/
namespace Accord.Run.Entry.Transfer
open ExitPorts SHITalgebra

variable {a b out : Frame} {args xs : ArgsList} {dest todo handed : List Nat}
    {output target : Option Nat} {u : Args} {v : Cols} {x i : Nat}

def Collected (a : Frame) (args xs : ArgsList) (handed : List Nat) :=
  ∀ s, Return.Handed a args s ↔ s ∈ handed ∨ Return.Handed a xs s

theorem Collected.more {m : Passing} (h : Collected a args ((m,x)::xs) handed) :
    Collected a args xs
      (if m.heap && m.exclusive then (a.env x).toList ++ handed else handed) := by
  intro s
  rw [h]
  simp [Return.Handed,List.mem_cons,or_and_right,exists_or]
  split <;> (try simp only [List.mem_append,Option.mem_toList]) <;> grind

theorem Collected.done (h : Collected a args [] handed) (s : Nat) :
    s ∈ handed ↔ Return.Handed a args s := by
  rw [h]
  simp [Return.Handed]

structure AtArgs (a b : Frame) (args : ArgsList) (output : Option Nat)
    (dest : List Nat) (xs : ArgsList) (j : Nat) (u : Args) : Prop where
  pending : Pending b (Waiting xs j b output) u.2.1 u.2.2.2.1
  places : Places a b args u.1 xs (Waiting xs j b output) dest
  collected : Collected a args xs u.2.2.1

structure AtCols (a b : Frame) (args : ArgsList) (output target : Option Nat)
    (ys zs : ReturnCheck.Fields) (v : Cols) : Prop where
  pending : Pending b (ResultPorts.owners ys ++ output.toList) v.2.1 v.2.2.1
  places : Places a b args v.1 [] (ResultPorts.owners ys ++ output.toList)
    (ResultPorts.owners zs ++ target.toList)
  fresh : (ResultPorts.owners zs ++ target.toList).Nodup

end Accord.Run.Entry.Transfer
