import Accord.Proof.ActiveSend

/-! 过程摘要分为三项，各出口可回到循环约定、实参空列已上报、每种返回行已上报。
    候选表的生成策略不参与这些结论。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

structure Good (table : Table) (name : String) (r : Report) : Prop where
  closed : r.closed
  sent : r.calls ⊆ table.entries
  rows : r.results ⊆ table.results name

def Valid (table : Table) (ps : Array Procedure) :=
  ∀ p ∈ ps, validate table p

def Starts (s : State) (f : Frame) : Code → Prop
  | .loop test body => f.vacant ⊆ bound s test body
  | _ => Fits s f

def Arrives (table : Table) (name : String) (limit : List Nat)
    (r : Report) (f : Frame) : Option Exit → Prop
  | none => Fits r.post f
  | some .returned => Offered table name f ∧ f.vacant ⊆ r.exits
  | some _ => f.vacant ⊆ limit

variable {table : Table} {s u : State} {a f g : Frame} {test ops : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {r t : Report} {p : Procedure} {body c : Code} {limit : List Nat} {out : Option Exit}

theorem from_check (pass : check ps) : Valid (infer ps) ps :=
  Array.all_eq_true_iff_forall_mem.mp pass

theorem provisions (ok : Valid table ps) (member : p ∈ ps) :
    ((∀ i ∈ (report table p).exits, p.output ≠ some i) ∨
      (Activation.checked p ∧ ∀ i ∈ Activation.demand p, i ∉ table.inputs p.name)) ∧
    Good table p.name (report table p) := by
  have h := ok p member
  simp only [validate,Bool.and_eq_true] at h
  obtain ⟨⟨⟨live,closed⟩,sent⟩,rows⟩ := h
  refine ⟨?_,closed,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp live with clear|need
    · left
      intro i mem out
      simp [out,mem] at clear
    obtain ⟨proof,absent⟩ := Bool.and_eq_true_iff.mp need
    exact .inr ⟨proof,by simpa using absent⟩
  · exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp sent i m)
  exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp rows i m)

theorem Fits.starts (h : Fits s f) (c : Code) : Starts s f c := by
  cases c <;> try exact h
  exact fun _ mem => List.mem_eraseDups.mpr (List.mem_append_left _ (h.possible mem))

theorem Starts.clock (h : Starts s f c) (clk : tick f = .ok g) : Starts s g c := by
  cases c <;> try exact Fits.clock h clk
  unfold tick at clk
  split at clk
  · contradiction
  cases clk
  exact h

theorem separated (h : Good table name (combine r t s)) :
    Good table name r ∧ Good table name t := by
  obtain ⟨closed,sent,rows⟩ := h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp closed
  exact ⟨⟨x,fun _ m => sent (List.mem_append_left _ m),fun _ m => rows (List.mem_append_left _ m)⟩,
    ⟨y,fun _ m => sent (List.mem_append_right _ m),fun _ m => rows (List.mem_append_right _ m)⟩⟩

theorem loop_checks (h : Good table name (scan table limit s (.loop test body))) :
    let xs := bound s test body
    let first := block table {holes := xs} test
    let last := scan table xs {holes := xs} body
    first.calls ⊆ table.entries ∧ within first.post xs ∧ Good table name last ∧ within last.post xs := by
  rw [scan] at h
  obtain ⟨closed,sent,rows⟩ := h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp closed
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨fun _ m => sent (List.mem_append_left _ m),y,
    ⟨x,fun _ m => sent (List.mem_append_right _ m),rows⟩,b⟩

theorem Fits.within (h : Fits s f) (m : Active.within s limit) : f.vacant ⊆ limit :=
  fun i v => List.contains_iff_mem.mp (List.all_eq_true.mp m i (h.possible v))

theorem jump (h : Arrives table name limit r f out)
    (back : out = none ∨ out = some .again) (m : within r.post limit) : f.vacant ⊆ limit := by
  rcases back with rfl|rfl
  · exact Fits.within h m
  exact h

theorem merged (h : Arrives table name limit r f out ∨ Arrives table name limit t f out) :
    Arrives table name limit (combine r t (join r.post t.post)) f out := by
  cases out
  · apply blank
    intro i v
    rcases h with x|y
    · exact List.mem_eraseDups.mpr (List.mem_append_left _ (Fits.possible x v))
    exact List.mem_eraseDups.mpr (List.mem_append_right _ (Fits.possible y v))
  case some e =>
    cases e <;> try exact h.elim id id
    rcases h with ⟨row,mem⟩|⟨row,mem⟩
    · exact ⟨row,fun _ m => List.mem_append_left _ (mem m)⟩
    exact ⟨row,fun _ m => List.mem_append_right _ (mem m)⟩

theorem then_last (h : Arrives table name limit t f out) :
    Arrives table name limit (combine r t t.post) f out := by
  cases out
  · exact h
  case some e =>
    cases e <;> try exact h
    exact ⟨h.1,fun _ m => List.mem_append_right _ (h.2 m)⟩

theorem then_first {e : Exit} (h : Arrives table name limit r f (some e)) :
    Arrives table name limit (combine r t t.post) f (some e) := by
  cases e <;> try exact h
  exact ⟨h.1,fun _ m => List.mem_append_left _ (h.2 m)⟩

end Accord.Active
