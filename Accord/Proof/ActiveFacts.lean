import Accord.IR.ActiveCalls
import Accord.Proof.InputSteps

/-! 每个可能的空列和它所在返回行的整数事实一起保存。只要真实帧仍由一行解释，
    就可以用该行排除矛盾的分支，无须假定枚举类型、标签编号或字段的排列。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry FrameInputs

def Knows (f : Frame) (xs : Facts) :=
  ∀ ⦃k n⦄, (k,n) ∈ xs → f.vars[k]? = some (.scalar n)

def Correct (f : Frame) (k : Nat) (t : Ty) (v : Cell) :=
  (t.resource → k ∈ f.vacant → v.2) ∧
  (¬t.resource → ∀ ⦃n⦄, v.1 = some n → f.vars[k]? = some (.scalar n))

inductive Aligned (f : Frame) : Fields → List Cell → Prop where
  | nil : Aligned f [] []
  | cons : Correct f k t v → Aligned f fields cells → Aligned f ((k,t)::fields) (v::cells)

def Encodes (f : Frame) : Row → Prop
  | none => True
  | some cells => Aligned f (f.bundle.getD []) cells

def Exports (f : Frame) (rows : List Row) :=
  ∃ row ∈ rows, Encodes f row

theorem Exports.unknown {f : Frame} : Exports f [none] := ⟨none,.head _,trivial⟩

def OnStack (f : Frame) : Mark → Prop
  | .clear => True
  | .literal n => ∃ vs, f.stack = .scalar n :: vs
  | .read x => ∃ v vs, f.vars[x]? = some v ∧ f.stack = v :: vs
  | .compare x n => ∃ v vs, f.vars[x]? = some v ∧ f.stack = .scalar n :: v :: vs
  | .decision x n => ∃ a vs, f.vars[x]? = some (.scalar a) ∧
      f.stack = .scalar (if a == n then 1 else 0) :: vs

def Reads (f : Frame) (xs : List Source) :=
  ∀ ⦃i : Nat⦄ ⦃v : Source⦄, xs[i]? = some v → f.stack[i]? = match v with
    | .inl k => f.vars[k]?
    | .inr n => some (.scalar n)

structure Fits (s : State) (f : Frame) : Prop where
  certain : Knows f s.facts
  cases : ∃ c ∈ s.cases, Knows f c.facts ∧ f.vacant ⊆ s.holes ++ c.holes
  stack : OnStack f s.top
  exportRow : Exports f s.exports
  reads : Reads f s.pushed

variable {s : State} {a f g : Frame} {op : Op} {xs : Facts}
    {written old : List Nat} {row : Row} {k : Nat} {t : Ty} {fields : Fields}

theorem Fits.possible (h : Fits s f) : f.vacant ⊆ s.possible := by
  obtain ⟨c,mem,_,sub⟩ := h.cases
  intro i hi
  unfold State.possible
  rcases List.mem_append.mp (sub hi) with yes|yes
  · exact List.mem_append_left _ yes
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,yes⟩)

theorem blank (sub : f.vacant ⊆ old) : Fits {holes := old} f := by
  exact ⟨by simp [Knows],⟨{},by simp,by simp [Knows],by simpa using sub⟩,trivial,.unknown,by simp [Reads]⟩

theorem Knows.keep (h : Knows f xs) (ch : Changes f g written old) :
    Knows g (Active.keep written xs) := by
  intro i n mem
  simp [Active.keep] at mem
  exact (ch.stable mem.2).trans (h mem.1)

theorem encode {c : Case} (known : Knows f (s.facts ++ c.facts))
    (sub : f.vacant ⊆ s.holes ++ c.holes) (xs : Fields) :
    Aligned f xs (xs.map fun (k,t) => cell s c k t) := by
  induction xs with
  | nil => exact .nil
  | cons pair _ ih =>
    obtain ⟨x,u⟩ := pair
    refine .cons ⟨fun own v => ?_,fun plain n found => ?_⟩ ih
    · simpa [cell,own] using sub v
    simp only [cell,plain] at found
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact known (by rw [eq]; simp)

theorem Aligned.restrict {cells} (h : Aligned f fields cells)
    (vars : ∀ k : Nat, g.vars[k]? = f.vars[k]?) (holes : g.vacant ⊆ f.vacant) :
    Aligned g fields cells := by
  induction h with
  | nil => exact .nil
  | @cons k _ _ _ _ valid _ ih =>
    exact .cons ⟨fun own v => valid.1 own (holes v),
      fun plain _ hit => (vars k).trans (valid.2 plain hit)⟩ ih

theorem Encodes.restrict (h : Encodes f row)
    (vars : ∀ k : Nat, g.vars[k]? = f.vars[k]?) (holes : g.vacant ⊆ f.vacant) (names : g.bundle = f.bundle) :
    Encodes g row := by
  cases row
  · trivial
  rw [Encodes,names]
  exact Aligned.restrict h vars holes

theorem Exports.restrict {rows} (h : Exports f rows)
    (vars : ∀ k : Nat, g.vars[k]? = f.vars[k]?) (holes : g.vacant ⊆ f.vacant)
    (names : g.bundle = f.bundle) : Exports g rows := by
  obtain ⟨row,mem,ok⟩ := h
  exact ⟨row,mem,ok.restrict vars holes names⟩

theorem Fits.clock (h : Fits s f) (ok : tick f = .ok g) : Fits s g := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  obtain ⟨c,mem,known,sub⟩ := h.cases
  refine ⟨h.certain,⟨c,mem,known,sub⟩,?_,Exports.restrict h.exportRow (fun _ => rfl) (by exact List.Subset.refl _) rfl,h.reads⟩
  have top := h.stack
  cases x : s.top <;> rw [x] at top <;> exact top

end Accord.Active
