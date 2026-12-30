import Accord.Proof.ActiveInvariant

/-! 过程摘要记录实参空列和返回行。循环的约束直接由读写位置导出。
    候选表的生成策略不参与这些结论。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

structure Good (table : Table) (name : String) (r : Report) : Prop where
  sent : r.calls ⊆ table.entries
  rows : r.results ⊆ table.results name
  packed : r.packed

def Valid (table : Table) (ps : Array Procedure) :=
  ∀ p ∈ ps, validate table p

def Starts (table : Table) (s : State) (f : Frame) : Code → Prop
  | c@(.loop ..) => Bound table (stable table s c) f
  | _ => Bound table s f

def Arrives (table : Table) (name : String)
    (r : Report) (f : Frame) : Option Exit → Prop
  | none => Bound table r.post f
  | some .returned => (Offered table name f ∧ f.vacant ⊆ r.exits) ∧ StoredShape.Trees table.bound f
  | some _ => StoredShape.Trees table.bound f

variable {table : Table} {s u : State} {a f g : Frame} {test ops : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {r t : Report} {p : Procedure} {body c : Code} {out : Option Exit}

theorem from_check (pass : check ps) : Valid (infer ps) ps :=
  Array.all_eq_true_iff_forall_mem.mp pass

theorem provisions (ok : Valid table ps) (member : p ∈ ps) :
    ((∀ i ∈ (report table p).exits, p.output ≠ some i) ∨
      (Activation.checked p ∧ ∀ i ∈ Activation.demand p, i ∉ table.inputs p.name)) ∧
    Good table p.name (report table p) := by
  have h := ok p member
  simp only [validate,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨stored,live⟩,_⟩,sent⟩,rows⟩ := h
  refine ⟨?_,?_,?_,stored⟩
  · rcases Bool.or_eq_true_iff.mp live with clear|need
    · left
      intro i mem out
      simp [out,mem] at clear
    obtain ⟨proof,absent⟩ := Bool.and_eq_true_iff.mp need
    exact .inr ⟨proof,by simpa using absent⟩
  · exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp sent i m)
  exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp rows i m)

theorem accounted (ok : Valid table ps) (member : p ∈ ps)
    (bound : g.vacant ⊆ (report table p).exits) :
    Returned table p.name p.modes.length g := by
  have h := ok p member
  simp only [validate,Bool.and_eq_true] at h
  intro i m le
  have seen := List.all_eq_true.mp h.1.1.2 i (bound m)
  simpa [Nat.not_lt_of_ge le] using seen

theorem Bound.choose {side} (h : Bound table s f) (pop : popCond f = .ok (side,g)) :
    Bound table (Active.choose s side) g := ⟨h.1.choose pop,h.2.test pop⟩

theorem Bound.starts (h : Bound table s f) (c : Code) : Starts table s f c := by
  cases c <;> try exact h
  exact ⟨h.1.stabilize _,h.2⟩

theorem Starts.clock (h : Starts table s f c) (clk : tick f = .ok g) : Starts table s g c := by
  cases c <;> exact Bound.clock h clk

theorem separated (h : Good table name (combine r t s)) :
    Good table name r ∧ Good table name t := by
  obtain ⟨sent,rows,pack⟩ := h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pack
  exact ⟨⟨fun _ m => sent (List.mem_append_left _ m),fun _ m => rows (List.mem_append_left _ m),left⟩,
    ⟨fun _ m => sent (List.mem_append_right _ m),fun _ m => rows (List.mem_append_right _ m),right⟩⟩

theorem loop_checks (h : Good table name (scan table s (.loop test body))) :
    let round := Active.stable table s (.loop test body)
    ((block table round test).calls ⊆ table.entries ∧ (block table round test).packed) ∧ Good table name (scan table round body) := by
  rw [scan] at h
  obtain ⟨sent,rows,pack⟩ := h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pack
  exact ⟨⟨fun _ m => sent (List.mem_append_left _ m),left⟩,fun _ m => sent (List.mem_append_right _ m),rows,right⟩

theorem merged (h : Arrives table name r f out ∨ Arrives table name t f out) :
    Arrives table name (combine r t (join r.post t.post)) f out := by
  cases out
  · have trees : StoredShape.Trees table.bound f := h.elim (fun a => a.2) (fun b => b.2)
    refine ⟨⟨by simp [combine,join,Knows],?_,trivial,.unknown,by simp [combine,join,Reads]⟩,trees⟩
    rcases h with x|y
    · obtain ⟨c,mem,know,sub⟩ := Fits.cases x.1
      refine ⟨c,by simp [combine,join,mem],know,?_⟩
      intro i hit
      have m := sub hit
      simp only [combine,join,List.mem_append,List.mem_eraseDups] at m ⊢
      grind
    obtain ⟨c,mem,know,sub⟩ := Fits.cases y.1
    refine ⟨c,by simp [combine,join,mem],know,?_⟩
    intro i hit
    have m := sub hit
    simp only [combine,join,List.mem_append,List.mem_eraseDups] at m ⊢
    grind
  case some e =>
    cases e <;> try exact h.elim id id
    rcases h with ⟨⟨row,mem⟩,t⟩|⟨⟨row,mem⟩,t⟩
    · exact ⟨⟨row,fun _ m => List.mem_append_left _ (mem m)⟩,t⟩
    exact ⟨⟨row,fun _ m => List.mem_append_right _ (mem m)⟩,t⟩

theorem then_last (h : Arrives table name t f out) :
    Arrives table name (combine r t t.post) f out := by
  cases out
  · exact h
  case some e =>
    cases e <;> try exact h
    exact ⟨⟨h.1.1,fun _ m => List.mem_append_right _ (h.1.2 m)⟩,h.2⟩

theorem then_first {e : Exit} (h : Arrives table name r f (some e)) :
    Arrives table name (combine r t t.post) f (some e) := by
  cases e <;> try exact h
  exact ⟨⟨h.1.1,fun _ m => List.mem_append_left _ (h.1.2 m)⟩,h.2⟩

end Accord.Active
