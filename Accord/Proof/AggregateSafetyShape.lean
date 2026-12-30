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

/-- 出现空列时，当前记录的标签区域首列必须给出约定的标量。
    约束递归施加到子记录，不把尾部当作一条新记录。 -/
inductive Tagged (b : Option Nat) (n : Int) : List Stored → Prop where
  | mk (head : Stored.vacant ∈ xs → (tagRegion b xs).head? = some (.value (.scalar n)))
      (sub : ∀ j ys, Stored.owned j ys ∈ xs → Tagged b n ys) : Tagged b n xs

theorem Tagged.empty {b n} : Tagged b n [] := ⟨by simp,by simp⟩

def Shape (b : Option Nat) (xs : List Stored) : Option Int → Prop
  | none => Family b xs
  | some n => Family b xs ∧ Tagged b n xs

theorem Shape.empty {b tag} : Shape b [] tag := by
  cases tag
  · exact Family.nil
  exact ⟨Family.nil,Tagged.empty⟩

def Trees (b : Option Nat) (f : Frame) (tag : Option Int := none) :=
  ∀ s, Shape b (content f s) tag

def Inputs (b : Option Nat) (f : Frame) (fields : List (Nat × Ty)) :=
  ∀ i ∈ ResultPorts.owners (fields.take (width b fields.length)), i ∉ f.vacant

def Outputs (b : Option Nat) (f g : Frame) (fields : List (Nat × Ty)) :=
  g.vacant ⊆ f.vacant ++ ResultPorts.owners (fields.drop (width b fields.length))

variable {tag : Option Int} {b : Option Nat} {f g : Frame}

theorem Trees.of_eq (old : Trees b f tag) (eq : g.trees = f.trees) : Trees b g tag := by
  intro s
  simpa only [content,eq] using old s

theorem Trees.erase (old : Trees b f tag) (s : Nat) :
    Trees b {f with trees := f.trees.erase s} tag := by
  intro i
  by_cases eq : i = s
  · simp [content,eq]; exact .empty
  · simpa [content,Std.HashMap.getElem?_erase,Ne.symm eq] using old i

theorem Trees.insert (old : Trees b f tag) (s : Nat) (ps : Array Stored)
    (ok : Shape b ps.toList tag) : Trees b {f with trees := f.trees.insert s ps} tag := by
  intro i
  by_cases eq : i = s
  · simpa [content,eq] using ok
  · simpa [content,Std.HashMap.getElem?_insert,Ne.symm eq] using old i

end Accord.Run.StoredShape
