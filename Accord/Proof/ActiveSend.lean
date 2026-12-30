import Accord.Proof.ActiveIncoming
import Accord.Proof.ActiveSource

/-! 只给调用约定中实际传递的资源列建立输入条件。
    普通参数、未用的局部编号和无关空列不阻塞调用。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry Acceptance

theorem Fits.stamped {s : State} {f : Frame} (fit : Fits s f) (label : String) :
    Fits s (stamp f label) := by
  obtain ⟨c,hit,ok,holes⟩ := fit.cases
  refine ⟨fit.certain,⟨c,hit,ok,holes⟩,?_,
    Exports.restrict fit.exportRow (fun _ => rfl) (List.Subset.refl _) rfl,fit.reads⟩
  have top := fit.stack
  cases x : s.top <;> rw [x] at top <;> exact top

def Covers (table : Table) (name : String) (args : List Input.Arg) (f : Frame) :=
  ∀ ⦃a b cross⦄, enter f args cross = .ok (a,b) →
    ∀ label, Bound table (table.start name) (stamp b label)

def Allowed (table : Table) (f : Frame) : Op → Prop
  | .invoke t args .. => Covers table t.text args f
  | _ => True

def Offered (table : Table) (name : String) (f : Frame) :=
  ∃ row ∈ table.results name, Encodes f row

def Offers (table : Table) (ps : Array Procedure) (d : Nat) (sub : ChildProof) :=
  ∀ ⦃p f g⦄, sub p f → Bound table (table.start p.name) f → f.stack = [] →
    executeCode ps (d+1) p.code f = .ok g →
      (Offered table p.name g ∧ Returned table p.name p.modes.length g) ∧ StoredShape.Trees table.bound g table.rule ∧
        Reply table p g

variable {table : Table} {s : State} {f g root : Frame} {op : Op} {ps : Array Procedure}
    {d : Nat} {sub : ChildProof} {args : List Input.Arg} {name : String} {p : Procedure}

theorem Bound.admitted (fit : Bound table (table.start name) f) : table.accepts name := by
  obtain ⟨c,m,_⟩ := fit.1.cases
  apply Classical.byContradiction
  intro bad
  simp [Table.start,bad] at m

theorem empty_start (same : table.accepts name) (vacant : f.vacant = []) : Fits (table.start name) f := by
  refine ⟨by simp [Table.start,Knows],⟨{},by simp [Table.start,same,Table.initial],by simp [Knows],?_⟩,trivial,.unknown,by simp [Table.start,Reads]⟩
  rw [vacant]
  exact List.nil_subset _

theorem Covers.hole {a b cross j m x} (cover : Covers table name args f)
    (entry : enter f args cross = .ok (a,b)) (hit : args[j]? = some (m,x))
    (heap : m.heap) (gap : x ∈ f.vacant) : j+1 ∈ table.inputs name := by
  have h := (enter_mixed entry).2.binding j _ hit
  simp [Input.Bound,heap,gap] at h
  have mem : j+1 ∈ b.vacant := h.2
  have fit := cover entry ""
  simpa [Table.start,State.possible,fit.admitted,Table.inputs] using fit.1.possible mem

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

theorem allowed (h : Fits s f) (trees : StoredShape.Trees table.bound f table.rule)
    (stored : packs table s op) (pass : calls s op ⊆ table.entries) : Allowed table f op := by
  cases op <;> try trivial
  case invoke t args _ _ _ =>
    have same : table.accepts t.text := (Bool.and_eq_true_iff.mp stored).1
    intro a b cross entry label
    refine ⟨?_,trees.direct entry label⟩
    obtain ⟨c,mem,known,holes⟩ := h.cases
    have sentHere : b.vacant ⊆ (sentCase s args c).holes := by
      intro i v
      obtain ⟨j,m,x,rfl,hit,heap,gap⟩ := Activation.input_hole (enter_mixed entry).2 v
      exact sent hit heap (holes gap) 1
    by_cases empty : (sentCase s args c).holes = []
    · apply empty_start same
      rw [empty] at sentHere
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ m => List.not_mem_nil (sentHere m)
    have got : (t.text,sentCase s args c) ∈ table.entries :=
      pass (List.mem_filterMap.mpr ⟨c,mem,by simp [empty]⟩)
    have both : Knows f (s.facts ++ c.facts) := by
      intro i n hit
      exact (List.mem_append.mp hit).elim (fun m => h.certain m) (fun m => known m)
    refine ⟨by simp [Table.start,Knows],
      ⟨sentCase s args c,by
        simp only [Table.start,same,↓reduceIte]
        exact .tail _ (List.mem_filterMap.mpr ⟨_,got,by simp⟩),?_,?_⟩,
      trivial,.unknown,by simp [Table.start,Reads]⟩
    · exact enter_values (b := b) both h.reads entry
    exact sentHere

/-- 一串真实指令保持每个对其占位来源封闭的集合。用实际路径组合，
    因此 continue、break 与条件求值不需要单独猜测循环次数。 -/
def Flow (table : Table) (xs : List Op) (f g : Frame) :=
  ∀ u : List Nat, f.vacant ⊆ u → xs.flatMap (issued table u) ⊆ u → g.vacant ⊆ u

theorem Flow.idle (same : g.vacant = f.vacant) : Flow table [] f g := by
  exact fun _ h _ => same ▸ h

theorem Flow.clock (clk : tick f = .ok g) : Flow table [] f g := by
  unfold tick at clk
  split at clk <;> cases clk
  exact .idle rfl

theorem Flow.test {b} (pop : popCond f = .ok (b,g)) : Flow table [] f g := by
  unfold popCond at pop
  obtain ⟨⟨_,_⟩,ok,eq⟩ := bind_ok pop
  cases eq
  exact .idle (by rw [popInt_shape ok])

theorem Flow.append {xs ys : List Op} {m : Frame} (a : Flow table xs f m)
    (b : Flow table ys m g) : Flow table (xs ++ ys) f g := by
  intro u start closed
  rw [List.flatMap_append] at closed
  exact b _ (a _ start (fun _ h => closed (List.mem_append_left _ h)))
    (fun _ h => closed (List.mem_append_right _ h))

theorem issued_mono {xs ys : List Nat} (op : Op) (more : xs ⊆ ys) :
    issued table xs op ⊆ issued table ys op := by
  cases op <;> simp only [issued] <;> first | exact List.Subset.refl _ | exact added_mono _ more

private theorem ordinary_flow
    (same : ∀ u, issued table u op = Activation.added u op)
    (ch : Changes f g (FrameInputs.touched op) (Activation.added f.vacant op)) :
    Flow table [op] f g := by
  intro u start closed i gap
  rcases ch.vacant gap with old|new
  · exact start old
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,same] at closed
  exact closed (added_mono op start new)

private theorem extract_flow
    (same : ∀ u, issued table u op = extracted table op)
    (out : g.vacant ⊆ f.vacant ++ extracted table op) :
    Flow table [op] f g := by
  intro u start closed i gap
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,same] at closed
  exact (List.mem_append.mp (out gap)).elim (fun m => start m) (fun m => closed m)

def Unbound (f : Frame) : Op → Prop
  | .invoke _ args _ fields _ => ∀ x, freshColumns args (fields.getD []) x → x ∉ f.vacant
  | _ => True

theorem transition (empty : Unbound f op) (unique : Unique f op) (post : Returns ps d sub) (ih : Offers table ps d sub) (input : Bound table s f) (packed : packs table s op)
    (pass : calls s op ⊆ table.entries) (bound : Tracked root f)
    (route : Route ps d sub f op) (ok : step ps d f op = .ok g) :
    Bound table (advance table s op) g ∧ Flow table [op] f g := by
  have part := stored_step input packed bound route ok
  have h := input.1
  have regularStep := regular_step h bound post route ok
  have grant := allowed h input.2 packed pass
  have changes := (completed bound route ok).changes
  cases op <;> try exact ⟨⟨regularStep,part⟩,ordinary_flow (fun _ => rfl) changes⟩
  case mem i label =>
    refine ⟨⟨?_,part⟩,ordinary_flow (fun _ => rfl) changes⟩
    cases i <;> try exact regularStep
    · rw [advance]
      split
      · exact regularStep
      exact regularStep.drop_name (move_out unique (by assumption) bound ok)
    exact regularStep.drop_name (free_out unique bound ok)
  case openCell =>
    exact ⟨⟨open_fits h changes part.2.1 part.2.2,part.1⟩,
      extract_flow (fun _ => rfl) part.2.1⟩
  case elements =>
    exact ⟨⟨fit_extract h regularStep changes part.2 (fun _ => rfl),part.1⟩,
      extract_flow (fun _ => rfl) part.2⟩
  case invoke t args target fields slots =>
    have clean := h.forget (owns := freshColumns args (fields.getD [])) empty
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
      obtain ⟨⟨⟨row,used,describes⟩,back⟩,trees,reply⟩ := ih proof (permit entry _)
        (Access.enter_shape (b := child) entry).2.2 ran
      obtain ⟨landed,leaveOk,rfl,shared⟩ := handoff done g ran res
      have sameTrees := congrArg Frame.trees (enter_mixed entry).1
      have original := input.2.of_eq sameTrees
      have final := original.returned trees shared
      rw [← modes,List.length_map,id] at back
      rw [id] at used
      have allCols := (received (row := none) leaveOk back trivial).2
      rw [(enter_mixed entry).1] at allCols
      constructor
      case right =>
        intro u start closed i mem
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,issued] at closed
        rcases List.mem_append.mp (allCols mem) with first|last
        · exact (List.mem_append.mp first).elim
            (fun m => closed (List.mem_append_left _ m)) (fun m => start m)
        exact closed (List.mem_append_right _ last)
      refine ⟨?_,final.of_eq rfl⟩
      split
      · exact Fits.stamped (refreshed_fits (g := landed) (op := .invoke t args target fields slots) clean (enter_mixed entry).1
          ⟨changes.stable,changes.vacant⟩ leaveOk unique.bound reply id modes used describes) _
      split
      · rename_i empty
        have noCols : ResultPorts.owners (fields.getD []) = [] := List.isEmpty_iff.mp empty
        have holes := allCols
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
      exact incoming_fits clean changes (List.mem_map.mpr ⟨_,used,rfl⟩) facts holes

-- 控制流只用到当前已到达位置的单步性质。
def SafeStep (table : Table) (ps : Array Procedure) (d : Nat) (f : Frame) (op : Op) :=
  ∀ ⦃s root g⦄, Bound table s f → packs table s op → calls s op ⊆ table.entries →
    Tracked root f → step ps d f op = .ok g →
    Bound table (advance table s op) g ∧ Flow table [op] f g

def Guard (table : Table) (ps : Array Procedure) (d : Nat) (c : Code) (f : Frame) :=
  ∀ ⦃op g⦄, Before ps d c f op g → SafeStep table ps d g op

end Accord.Active
