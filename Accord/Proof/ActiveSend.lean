import Accord.Proof.ActiveRelay
import Accord.Proof.ActiveScalars
import Accord.Proof.ActiveSource

/-! 只给调用约定中实际传递的资源列建立输入条件。
    普通参数、未用的局部编号和无关空列不阻塞调用。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry Acceptance

def Covers (table : Table) (name : String) (args : List Input.Arg) (f : Frame) :=
  ∀ ⦃a b cross⦄, enter f args cross = .ok (a,b) →
    ∀ label, Fits (table.start name) (stamp b label)

def Allowed (table : Table) (f : Frame) : Op → Prop
  | .invoke t args .. => Covers table t.text args f
  | _ => True

def Offered (table : Table) (name : String) (f : Frame) :=
  ∃ row ∈ table.results name, Encodes f row

def Offers (table : Table) (ps : Array Procedure) (d : Nat) (sub : ChildProof) :=
  ∀ ⦃p f g⦄, sub p f → Fits (table.start p.name) f → f.stack = [] →
    executeCode ps (d+1) p.code f = .ok g →
      Offered table p.name g ∧ Returned table p.name p.modes.length g

variable {table : Table} {s : State} {f g root : Frame} {op : Op} {ps : Array Procedure}
    {d : Nat} {sub : ChildProof} {args : List Input.Arg} {name : String} {p : Procedure}

theorem empty_start (vacant : f.vacant = []) : Fits (table.start name) f := by
  refine ⟨by simp [Table.start,Knows],⟨{},.head _,by simp [Knows],?_⟩,trivial,.unknown,by simp [Table.start,Reads]⟩
  rw [vacant]
  exact List.nil_subset _

theorem Covers.hole {a b cross j m x} (cover : Covers table name args f)
    (entry : enter f args cross = .ok (a,b)) (hit : args[j]? = some (m,x))
    (heap : m.heap) (gap : x ∈ f.vacant) : j+1 ∈ table.inputs name := by
  have h := (enter_mixed entry).2.binding j _ hit
  simp [Input.Bound,heap,gap] at h
  have mem : j+1 ∈ b.vacant := h.2
  exact (cover entry "").possible mem

private theorem sent {j m x holes} (hit : args[j]? = some (m,x))
    (heap : m.heap) (gap : x ∈ holes) (base : Nat) :
    j+base ∈ sends holes base args := by
  induction args generalizing j base with
  | nil => simp at hit
  | cons hd tail ih =>
    obtain ⟨k,y⟩ := hd
    cases j with
    | zero =>
      simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      simp [sends,heap,gap]
    | succ j =>
      have past := ih (j := j) (by simpa using hit) (base+1)
      rw [show j+1+base = j+(base+1) by omega,sends]
      split <;> simp [past]

theorem allowed (h : Fits s f) (pass : calls s op ⊆ table.entries) : Allowed table f op := by
  cases op <;> try trivial
  case invoke t args _ _ _ =>
    intro a b cross entry label
    obtain ⟨c,mem,known,holes⟩ := h.cases
    have sentHere : b.vacant ⊆ (sentCase s args c).holes := by
      intro i v
      obtain ⟨j,m,x,rfl,hit,heap,gap⟩ := Activation.input_hole (enter_mixed entry).2 v
      exact sent hit heap (holes gap) 1
    by_cases empty : (sentCase s args c).holes = []
    · apply empty_start
      rw [empty] at sentHere
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ m => List.not_mem_nil (sentHere m)
    have got : (t.text,sentCase s args c) ∈ table.entries :=
      pass (List.mem_filterMap.mpr ⟨c,mem,by simp [empty]⟩)
    have both : Knows f (s.facts ++ c.facts) := by
      intro i n hit
      exact (List.mem_append.mp hit).elim (fun m => h.certain m) (fun m => known m)
    refine ⟨by simp [Table.start,Knows],
      ⟨sentCase s args c,.tail _ (List.mem_filterMap.mpr ⟨_,got,by simp⟩),?_,?_⟩,
      trivial,.unknown,by simp [Table.start,Reads]⟩
    · exact enter_values (b := b) both h.reads entry
    exact sentHere

theorem transition (ih : Offers table ps d sub) (h : Fits s f)
    (pass : calls s op ⊆ table.entries) (bound : Tracked root f)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) :
    Fits (advance table s op) g := by
  have regularStep := regular_step h bound route ok
  have grant := allowed h pass
  have changes := (completed bound route ok).changes
  cases op <;> try exact regularStep
  case invoke t args target fields slots =>
    rw [advance]
    cases route with
    | basic no => contradiction
    | refused _ reject => unfold step at ok; rw [reject] at ok; contradiction
    | @invoke _ _ _ _ _ q caller child pick _ modes entry _ call proof handoff =>
      have same := Array.find?_some pick
      have id : q.name = t.text := beq_iff_eq.mp same
      have permit : Covers table q.name args f := id.symm ▸ (show Covers table t.text args f from grant)
      unfold step at ok
      rw [call] at ok
      obtain ⟨done,ran,res⟩ := bind_ok ok
      obtain ⟨⟨row,used,describes⟩,back⟩ := ih proof (permit entry _)
        (Access.enter_shape (b := child) entry).2.2 ran
      obtain ⟨landed,leaveOk,rfl,_⟩ := handoff done g ran res
      rw [← modes,List.length_map,id] at back
      rw [id] at used
      split
      · rename_i empty
        have noCols : ResultPorts.owners (fields.getD []) = [] := List.isEmpty_iff.mp empty
        have holes := (received (row := none) leaveOk back trivial).2
        rw [(enter_mixed entry).1] at holes
        simp only [receive,noCols,List.append_nil] at holes
        obtain ⟨c,member,known,old⟩ := h.cases
        refine ⟨regularStep.certain,?_,regularStep.stack,regularStep.exportRow,regularStep.reads⟩
        refine ⟨_,List.mem_map.mpr ⟨c,member,rfl⟩,known.keep changes,?_⟩
        intro i mem
        have inOut := holes mem
        simp only [List.mem_append] at inOut ⊢
        exact inOut.elim (fun m => .inl (.inl m))
          (fun m => (List.mem_append.mp (old m)).imp Or.inr Or.inr)
      obtain ⟨facts,holes⟩ := received leaveOk back describes
      rw [(enter_mixed entry).1] at holes
      refine ⟨by simp [Knows],
        ⟨receive (fields.getD []) row,List.mem_map.mpr ⟨_,used,rfl⟩,facts,?_⟩,trivial,.unknown,by simp [Reads]⟩
      intro i mem
      rcases List.mem_append.mp (holes mem) with before|after
      · exact List.mem_append_left _ (List.mem_append.mpr
          ((List.mem_append.mp before).imp_right (fun old => h.possible old)))
      exact List.mem_append_right _ after

end Accord.Active
