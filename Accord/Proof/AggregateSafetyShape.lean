import Accord.Proof.AggregateSafetyCells
import Accord.IR.StoredShape

/-! 存储形状是解释器帧的证明性质。每组兄弟的保护区从末尾计数，
    可容纳前面必活的列数随记录类型而变化。子树各自重新计数。 -/
namespace Accord.Run.StoredShape
open BufferProof AggregateSafety

def Protected (b : Option Nat) (after : Nat) : Prop := 0 < width b (after+1)

inductive Family (b : Option Nat) : List Stored → Prop where
  | nil : Family b []
  | scalar (tail : Family b xs) : Family b (.value v :: xs)
  | vacant (outside : ¬ Protected b xs.length) (tail : Family b xs) :
      Family b (.vacant :: xs)
  | object (children : Family b kids) (tail : Family b xs) :
      Family b (.owned n kids :: xs)

def Trees (b : Option Nat) (f : Frame) := ∀ s, Family b (content f s)

def Inputs (b : Option Nat) (f : Frame) (fields : List (Nat × Ty)) :=
  ∀ i ∈ ResultPorts.owners (fields.take (width b fields.length)), i ∉ f.vacant

def Outputs (b : Option Nat) (f g : Frame) (fields : List (Nat × Ty)) :=
  g.vacant ⊆ f.vacant ++ ResultPorts.owners (fields.drop (width b fields.length))

variable {b : Option Nat} {f g : Frame}

theorem Trees.of_eq (old : Trees b f) (eq : g.trees = f.trees) : Trees b g := by
  intro s
  simpa only [content,eq] using old s

theorem Trees.erase (old : Trees b f) (s : Nat) :
    Trees b {f with trees := f.trees.erase s} := by
  intro i
  by_cases eq : i = s
  · simp [content,eq]; exact .nil
  · simpa [content,Std.HashMap.getElem?_erase,Ne.symm eq] using old i

theorem Trees.insert (old : Trees b f) (s : Nat) (ps : Array Stored)
    (ok : Family b ps.toList) : Trees b {f with trees := f.trees.insert s ps} := by
  intro i
  by_cases eq : i = s
  · simpa [content,eq] using ok
  · simpa [content,Std.HashMap.getElem?_insert,Ne.symm eq] using old i

end Accord.Run.StoredShape
