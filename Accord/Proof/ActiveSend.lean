import Accord.Proof.ActiveRelay
import Accord.Proof.ActiveSource

/-! 只给调用约定中实际传递的资源列建立输入条件。
    普通参数、未用的局部编号和无关空列不阻塞调用。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry Acceptance

def Covers (table : Table) (name : String) (args : List Input.Arg) (f : Frame) :=
  ∀ ⦃j m x⦄, args[j]? = some (m,x) → m.heap → x ∈ f.vacant → j+1 ∈ table.inputs name

def Allowed (table : Table) (f : Frame) : Op → Prop
  | .invoke t args .. => Covers table t.text args f
  | _ => True

def Offered (table : Table) (name : String) (f : Frame) :=
  ∃ row ∈ table.results name, Encodes f row

def Offers (table : Table) (ps : Array Procedure) (d : Nat) (sub : ChildProof) :=
  ∀ ⦃p f g⦄, sub p f → f.vacant ⊆ table.inputs p.name → f.stack = [] →
    executeCode ps (d+1) p.code f = .ok g → Offered table p.name g

variable {table : Table} {s : State} {f g root : Frame} {op : Op} {ps : Array Procedure}
    {d : Nat} {sub : ChildProof} {args : List Input.Arg} {name : String} {p : Procedure}

theorem Covers.start {cross} (ok : Covers table p.name args f) (entry : MixedInputs f g args cross) :
    g.vacant ⊆ table.inputs p.name := by
  intro i v
  obtain ⟨j,m,x,rfl,h,heap,gap⟩ := Activation.input_hole entry v
  exact ok h heap gap

private theorem sent {j m x holes} (hit : args[j]? = some (m,x))
    (heap : m.heap) (gap : x ∈ holes) (base : Nat) :
    (name,j+base) ∈ sends name holes base args := by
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

theorem allowed (h : Fits s f) (pass : calls s.possible op ⊆ table.holes) : Allowed table f op := by
  cases op <;> try trivial
  case invoke t args _ _ _ =>
    intro j m x hit heap gap
    have request : (t.text,j+1) ∈ table.holes :=
      pass (sent hit heap (h.possible gap) 1)
    exact List.mem_filterMap.mpr ⟨_,request,by simp⟩

theorem transition (ih : Offers table ps d sub) (h : Fits s f)
    (pass : calls s.possible op ⊆ table.holes) (bound : Tracked root f)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) :
    Fits (advance table s op) g := by
  have regularStep := regular_step h bound route ok
  have grant := allowed h pass
  cases op <;> try exact regularStep rfl
  case invoke t args target fields slots =>
    cases route with
    | basic no => contradiction
    | refused _ reject => unfold step at ok; rw [reject] at ok; contradiction
    | @invoke _ _ _ _ _ q caller child pick _ _ entry mix call proof handoff =>
      have same := Array.find?_some pick
      have id : q.name = t.text := beq_iff_eq.mp same
      have permit : Covers table q.name args f := id.symm ▸ (show Covers table t.text args f from grant)
      unfold step at ok
      rw [call] at ok
      obtain ⟨done,ran,res⟩ := bind_ok ok
      obtain ⟨row,used,describes⟩ := ih proof (permit.start (g := child) mix)
        (Access.enter_shape (b := child) entry).2.2 ran
      obtain ⟨landed,leaveOk,rfl,_⟩ := handoff done g ran res
      obtain ⟨facts,holes⟩ := received leaveOk describes
      rw [(enter_mixed entry).1] at holes
      rw [id] at used
      refine ⟨by simp [advance,Knows],
        ⟨receive (fields.getD []) row,List.mem_map.mpr ⟨_,used,rfl⟩,facts,?_⟩,trivial,trivial⟩
      intro i mem
      rcases List.mem_append.mp (holes mem) with before|after
      · exact List.mem_append_left _ (List.mem_append.mpr
          ((List.mem_append.mp before).imp_right (fun old => h.possible old)))
      exact List.mem_append_right _ after

end Accord.Active
