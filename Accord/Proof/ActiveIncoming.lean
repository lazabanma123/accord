import Accord.Proof.ActiveUpdate
import Accord.Proof.ActiveStored

/-! 联合参数写回和复合结果。实际执行同时给出两条记录。
    即使候选较多而放弃行与行的关联，也只会放宽上界。 -/
namespace Accord.Active
open Run Run.Entry FrameInputs Acceptance

variable {a b f g : Frame} {table : Table} {p : Procedure} {op : Op}
    {args : List Input.Arg} {s : State}

private theorem Fits.filtered (h : Fits s f) (owns : Nat → Bool) {holes}
    (eq : holes = f.vacant.filter fun x => !(owns x)) :
    Fits (without s owns) {f with vacant := holes} := by
  obtain ⟨c,m,known,old⟩ := h.cases
  subst holes
  refine ⟨h.certain,⟨_,List.mem_map.mpr ⟨c,m,rfl⟩,known,?_⟩,?_,
    Exports.restrict h.exportRow (fun _ => rfl) (fun _ h => (List.mem_filter.mp h).1) rfl,h.reads⟩
  · intro i hit
    obtain ⟨mem,pred⟩ := List.mem_filter.mp hit
    exact List.mem_append.mpr ((List.mem_append.mp (old mem)).imp
      (fun m => List.mem_filter.mpr ⟨m,pred⟩) (fun m => List.mem_filter.mpr ⟨m,pred⟩))
  have top := h.stack
  simp only [without]
  cases x : s.top <;> rw [x] at top <;> exact top

theorem Fits.forget {owns : Nat → Bool} (h : Fits s f)
    (gone : ∀ x, owns x → x ∉ f.vacant) : Fits (without s owns) f := by
  have eq : f.vacant = f.vacant.filter fun i => !(owns i) := by
    symm
    exact List.filter_eq_self.mpr fun i mem => by
      simp [show ¬owns i = true from fun e => gone i e mem]
  exact h.filtered owns eq

theorem Fits.drop_name {x} (h : Fits s f) (gone : x ∉ f.vacant) :
    Fits (without s (· == x)) f := by
  apply h.forget
  intro i eq
  rwa [beq_iff_eq.mp eq]

theorem incoming_fits {vacant : List Nat} {back : List Nat} {fresh : List Case} {c : Case}
    (h : Fits s f) (ch : Changes f g (FrameInputs.touched op) vacant)
    (member : c ∈ fresh) (facts : Knows g c.facts)
    (holes : g.vacant ⊆ back ++ f.vacant ++ c.holes) : Fits (incoming s op fresh back) g := by
  unfold incoming
  split
  · obtain ⟨a,inA,known,old⟩ := h.cases
    refine ⟨h.certain.keep ch, ⟨_,List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨a,inA,List.mem_map.mpr ⟨c,member,rfl⟩⟩),?_,?_⟩,trivial,.unknown,by simp [Reads]⟩
    · intro i n hit
      exact (List.mem_append.mp hit).elim (fun m => known.keep ch m) (fun m => facts m)
    intro i mem
    rcases List.mem_append.mp (holes mem) with left|right
    · rcases List.mem_append.mp left with x|x
      · exact List.mem_append_left _ (List.mem_append_left _ x)
      rcases List.mem_append.mp (old x) with v|v
      · exact List.mem_append_left _ (List.mem_append_right _ v)
      exact List.mem_append_right _ (List.mem_append_left _ v)
    exact List.mem_append_right _ (List.mem_append_right _ right)
  refine ⟨by simp [Knows],⟨c,member,facts,?_⟩,trivial,.unknown,by simp [Reads]⟩
  intro i mem
  exact List.mem_append.mpr ((List.mem_append.mp (holes mem)).imp_left fun before =>
    List.mem_append.mpr ((List.mem_append.mp before).imp_right (fun old => h.possible old)))

theorem open_fits {box fs slots} (h : Fits s f)
    (ch : Changes f g (touched (.openCell box fs slots)) (Activation.added f.vacant (.openCell box fs slots)))
    (gaps : g.vacant ⊆ f.vacant ++ extracted table (.openCell box fs slots))
    (view : ∀ n, table.tag = some n → StoredShape.TagOutput table.bound n f g fs) :
    Fits (advance table s (.openCell box fs slots)) g := by
  rw [advance]
  let holes := extracted table (.openCell box fs slots)
  have coarse := fun {choice} (mem : Case.mk holes [] ∈ openRows choice fs holes table.bound) =>
    incoming_fits (back := []) h ch mem (by simp [Knows]) (by simpa [holes] using gaps)
  cases tag : table.tag with
  | none => exact coarse (by simp [openRows])
  | some n =>
    cases pick : StoredShape.tagRegion table.bound fs with
    | nil => exact coarse (by simp [openRows,pick])
    | cons field rest =>
      obtain ⟨x,ty⟩ := field
      by_cases clash : x ∈ rest.map Prod.fst
      · exact coarse (by simp [openRows,pick,clash])
      by_cases no : g.vacant ⊆ f.vacant
      · exact incoming_fits (c := {}) h ch (by simp [openRows,pick,clash]) (by simp [Knows])
          (by simpa using no)
      obtain ⟨i,hit,absent⟩ : ∃ i ∈ g.vacant, i ∉ f.vacant := by
        apply Classical.byContradiction
        exact fun bad => no (fun i hit => Classical.byContradiction fun missing => bad ⟨i,hit,missing⟩)
      have found := view n tag pick clash i hit absent
      refine incoming_fits (c := ⟨holes,[(x,n)]⟩) h ch ?_ ?_ ?_
      · simp [openRows,pick,clash,holes]
      · intro a b mem
        simp at mem
        obtain ⟨rfl,rfl⟩ := mem
        exact found
      · simpa using gaps

private theorem incoming_row {row : Row} {fs : Fields} {out : List (Nat × Ty)} {t : Token}
    (moved : Relayed b a f out fs) (matchOut : out = b.bundle.getD [])
    (used : row ∈ table.results t.text) (claim : Encodes b row) :
    ∃ part ∈ (if (ResultPorts.owners fs).isEmpty then [{}] else (table.results t.text).map (receive fs)),
      Knows f part.facts ∧ f.vacant ⊆ a.vacant ++ part.holes := by
  subst out
  split
  · rename_i eq
    have proof := any_row moved
    rw [List.isEmpty_iff.mp eq] at proof
    exact ⟨{},.head _,by simp [Knows],proof⟩
  refine ⟨_,List.mem_map.mpr ⟨row,used,rfl⟩,?_⟩
  cases row with
  | none => exact ⟨by simp [Knows,receive],any_row moved⟩
  | some _ => exact rename_ready moved claim

theorem refreshed_fits {row : Row} {target output : Option Nat} {fields : Option Fields} {t : Token}
    (h : Fits s f) (same : a = {f with stack := a.stack})
    (changes : Changes f g (touched op) (Activation.added f.vacant op))
    (leaveOk : leave a b args output target fields = .ok g)
    (bound : ∀ x, (.owned,x) ∈ args → f.vacant.count x ≤ 1)
    (back : Reply table p b) (name : p.name = t.text) (modes : args.map Prod.fst = p.modes)
    (used : row ∈ table.results t.text) (describes : Encodes b row) :
    Fits (refreshed table s op t args (fields.getD [])) g := by
  obtain ⟨_,_,_,_,start,last,path,moved,later,vars,vac⟩ := leave_effects leaveOk
  obtain ⟨c,member,known,cover⟩ := back
  rw [name] at member
  have st : a.vacant = f.vacant := by rw [same]
  have columnsOk (i x : Nat) (pos : args[i]? = some (.owned,x)) : p.modes[i]? = some .owned := by
    rw [← modes,List.getElem?_map,pos]
    rfl
  obtain ⟨updates,subset⟩ := adjusted path (st.symm ▸ bound) known
    (fun i x pos => cover i (columnsOk i x pos)) later
  obtain ⟨saved,save,vals,extra⟩ := incoming_row (t := t) moved rfl used describes
  rw [st] at subset
  have adjustedMem : updateFields c.holes c.facts (columns (fields.getD [])) 1 args ∈
      replyCases table t args (fields.getD []) :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,member,rfl⟩)
  have input := h.filtered (touchedOwner args) rfl
  refine incoming_fits (op := op) (vacant := g.vacant) input
    ⟨fun _ m => changes.stable m,fun _ m => .inr m⟩
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨_,adjustedMem,List.mem_map.mpr ⟨_,save,rfl⟩⟩)) ?_ ?_
  · intro i n mem
    rw [vars]
    exact (List.mem_append.mp mem).elim (fun m => updates m) (fun m => vals m)
  intro i hit
  rw [vac] at hit
  rcases List.mem_append.mp (extra hit) with before|after
  · rcases List.mem_append.mp (subset before) with old|back
    · exact List.mem_append_left _ (List.mem_append_right _ old)
    exact List.mem_append_right _ (List.mem_append_left _ back)
  exact List.mem_append_right _ (List.mem_append_right _ after)

open NameBalance

def Unique (f : Frame) (op : Op) :=
  ∀ i ∈ PortScan.mentioned op, count f i ≤ 1

theorem Unique.bound {t target fields slots}
    (h : Unique f (.invoke t args target fields slots)) :
    ∀ x, (.owned,x) ∈ args → f.vacant.count x ≤ 1 := by
  intro x hit
  have mem : x ∈ PortScan.mentioned (.invoke t args target fields slots) := by
    simp only [PortScan.mentioned,Op.effects]
    exact List.mem_map.mpr ⟨(x,1),List.mem_filterMap.mpr ⟨.write x 0,
      List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hit,rfl⟩),rfl⟩,rfl⟩
  have one := h x mem
  unfold count NameBalance.mark at one
  split at one <;> omega

private theorem empty_of_count {x} (h : count g x ≤ 0) : x ∉ g.vacant := by
  intro bad
  have := List.count_pos_iff.mpr bad
  unfold count NameBalance.mark at h
  split at h <;> omega

theorem move_out {ps d x y label}
    (h : Unique f (.mem (.move x y) label)) (ne : ¬(x == y) = true)
    (start : Tracked a f) (ok : step ps d f (.mem (.move x y) label) = .ok g) :
    x ∉ g.vacant := by
  have one := h x (by simp [PortScan.mentioned,Op.effects,PortScan.operands])
  have balance := (start.local_exact (run := executeCode ps (d+1)) rfl ok).2 trivial x
  apply empty_of_count
  have neq : x ≠ y := fun e => ne (beq_iff_eq.mpr e)
  simp [resident,Op.effects,net,change,unit,neq] at balance
  omega

theorem free_out {ps d x label}
    (h : Unique f (.mem (.free x) label)) (start : Tracked a f)
    (ok : step ps d f (.mem (.free x) label) = .ok g) :
    x ∉ g.vacant := by
  have one := h x (by simp [PortScan.mentioned,Op.effects,PortScan.operands])
  have balance := (start.local_exact (run := executeCode ps (d+1)) rfl ok).2 trivial x
  apply empty_of_count
  simp [resident,Op.effects,net,change,unit] at balance
  omega

end Accord.Active
