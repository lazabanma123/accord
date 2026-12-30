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

/-- 若记录中有空列，最后的空列之后还存在至少一列普通值。
    只弹出所有权对象时不可能越过这列。 -/
inductive Barrier : List Stored → Prop where
  | nil : Barrier []
  | value (xs : List Stored) (v : Value) : Barrier (xs ++ [.value v])
  | object (ok : Barrier xs) (j kids) : Barrier (xs ++ [.owned j kids])

theorem Barrier.pop {xs : List Stored} {part : Stored} (h : Barrier (xs ++ [part])) (own : ∀ val, part ≠ .value val) :
    part ≠ .vacant ∧ Barrier xs := by
  generalize e : xs ++ [part] = zs at h
  cases h with
  | nil => simp at e
  | value pre v =>
    have eq := congrArg List.reverse e
    simp at eq
    exact False.elim (own v eq.1)
  | object ok j kids =>
    have eq := congrArg List.reverse e
    simp at eq
    rw [eq.1,eq.2]
    exact ⟨by simp,ok⟩

theorem Barrier.snoc {xs : List Stored} {v : Stored} (h : Barrier xs) (ne : v ≠ .vacant) :
    Barrier (xs ++ [v]) := by
  cases v with
  | value v => exact .value _ _
  | vacant => contradiction
  | owned j kids => exact .object h j kids

def Rule.valid (b : Option Nat) (xs : List Stored) : Rule → Prop
  | .marker n => (tagRegion b xs).head? = some (.value (.scalar n))
  | .barrier => Barrier xs

/-- 只在出现空列时要求记录满足所选规则。递归施加到子记录，
    不把尾部当作一条新记录。 -/
inductive Tagged (b : Option Nat) (n : Rule) : List Stored → Prop where
  | mk (head : Stored.vacant ∈ xs → Rule.valid b xs n)
      (sub : ∀ j ys, Stored.owned j ys ∈ xs → Tagged b n ys) : Tagged b n xs

theorem Tagged.empty {b n} : Tagged b n [] := ⟨by simp,by simp⟩

def Shape (b : Option Nat) (xs : List Stored) : Option Rule → Prop
  | none => Family b xs
  | some n => Family b xs ∧ Tagged b n xs

theorem Shape.empty {b tag} : Shape b [] tag := by
  cases tag
  · exact Family.nil
  exact ⟨Family.nil,Tagged.empty⟩

def Trees (b : Option Nat) (f : Frame) (tag : Option Rule := none) :=
  ∀ s, Shape b (content f s) tag

def Inputs (b : Option Nat) (f : Frame) (fields : List (Nat × Ty)) :=
  ∀ i ∈ ResultPorts.owners (fields.take (width b fields.length)), i ∉ f.vacant

def Outputs (b : Option Nat) (f g : Frame) (fields : List (Nat × Ty)) :=
  g.vacant ⊆ f.vacant ++ ResultPorts.owners (fields.drop (width b fields.length))

variable {tag : Option Rule} {b : Option Nat} {f g : Frame}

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
