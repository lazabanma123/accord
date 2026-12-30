import Accord.Proof.TaskSafetyLocal
import Accord.Proof.TaskSafetySites

/-! 真实调用点的转交。未交出的任务和输入仅在被调帧享有只读保护，
    有权等待的实参必须由调用位置和第一列的实际绑定共同确定。 -/
namespace Accord.TaskSafety
open Run Run.Physical Run.Access Lower Acceptance

variable {P : Outside} {ms : List Passing} {s : State} {e : Link} {table : Table}
    {t : Token} {args : Args} {target : Option Nat} {fields : Fields} {slots : List Nat}
    {a b f : Frame} {q : Procedure} {k x : Nat} {d : Option Nat}

theorem mem_taken : x ∈ taken args ↔ (Passing.taken,x) ∈ args := by
  unfold taken
  constructor
  · intro h
    obtain ⟨⟨m,i⟩,hit,eq⟩ := List.mem_filterMap.mp h
    cases m <;> try contradiction
    cases eq; assumption
  exact fun hit => List.mem_filterMap.mpr ⟨_,hit,rfl⟩

def Saved (P : Outside) (ms : List Passing) (s : State)
    (table : Table) (f : Frame) (n : String) (args : Args) : Outside where
  old k d := (P.old k d ∧ Protected ms f k ∧ Shields ms f d) ∨
    ∃ e ∈ s, Visible P ms f k d e ∧ e.handle ∉ consume table n args
  borrowed d := ∃ k e, e ∈ s ∧ Visible P ms f k d e ∧ e.handle ∈ consume table n args

theorem received (h : x ∈ receivers args target fields) : Receiver args target fields x := by
  simp [receivers,ResultPorts.targets,ResultPorts.owners] at h
  rcases h with ⟨m,y,hit,eq⟩|hit|⟨i,ty,hit,eq⟩
  · exact .inl ⟨m,y,hit,eq⟩
  · exact .inr (.inl hit)
  · obtain ⟨live,rfl⟩ := eq
    exact .inr (.inr ⟨ty,hit,live⟩)

theorem named (h : Receiver args target fields x) : x ∈ receivers args target fields := by
  rcases h with ⟨m,hit,heap,ex⟩|hit|⟨ty,hit,live⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨(m,x),hit,by simp [heap,ex]⟩)
  · exact List.mem_append_right _ (List.mem_append_left _ (by simp [hit]))
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨(x,ty),hit,by simp [live]⟩))

theorem mention (h : x ∈ receivers args target fields)
    (fit : (Op.invoke t args target fields slots).exactHandoff) :
    x ∈ PortScan.mentioned (.invoke t args target fields slots) := by
  rcases List.mem_append.mp h with hit|hit
  · obtain ⟨⟨m,y⟩,used,eq⟩ := List.mem_filterMap.mp hit
    simp at eq
    obtain ⟨⟨heap,ex⟩,rfl⟩ := eq
    exact exclusive_mentioned used heap ex
  exact target_mentioned hit fit

theorem constraints (ok : e.permits table (.invoke t args target fields slots)) :
    e.loan.all (fun x => x != 0 && !(receivers args target fields).contains x) ∧
    (e.handle ∉ consume table t.text args →
      ¬Receiver args target fields e.handle ∧
      e.handle ∉ Activation.added [] (.invoke t args target fields slots)) := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨one,fun ne => ?_⟩
  rcases Bool.or_eq_true_iff.mp two with bad|both
  · exact (ne (List.contains_iff_mem.mp bad)).elim
  simp at both
  exact ⟨fun h => both.1 (named h),both.2⟩

private theorem protected_old (ok : Permit ms args target fields)
    (entry : enter f args (Cross q args fields) = .ok (a,b)) (yes : Cross q args fields)
    (old : Protected ms f k) : Protected (args.map Prod.fst) b k := by
  refine (hidden (enter_mixed entry).2 yes old.live (ok.unhanded old) ?_).1
  exact old.ne Access.zero ((enter_shape entry).1 yes)

private theorem protected_name (ok : Permit ms args target fields)
    (entry : enter f args (Cross q args fields) = .ok (a,b)) (yes : Cross q args fields)
    (valid : Access.Valid ms f) (name : f.env x = some k) (nz : x ≠ 0)
    (notOut : ¬Receiver args target fields x) : Protected (args.map Prod.fst) b k := by
  refine (hidden (enter_mixed entry).2 yes (valid.live name) ?_ ?_).1
  · rintro ⟨m,y,hit,heap,ex,atY⟩
    have eq := valid.unique ((ok.arg hit).2 ex) atY name
    subst y; exact notOut (.inl ⟨m,hit,heap,ex⟩)
  · intro eq
    subst k
    exact nz (valid.unique Access.zero ((enter_shape entry).1 yes) name).symm

theorem send (pass : permits table s (.invoke t args target fields slots))
    (input : Fits P ms s f) (valid : Access.Valid ms f) (ok : Permit ms args target fields)
    (counted : ∀ i ∈ PortScan.mentioned (.invoke t args target fields slots), NameBalance.count f i ≤ 1)
    (id : q.name = t.text) (modes : args.map Prod.fst = q.modes)
    (entry : enter f args (Cross q args fields) = .ok (a,b)) (label : String) :
    Fits (Saved P ms s table f t.text args) q.modes (table.entry q.name q.modes) (stamp b label) := by
  rw [id,← modes]
  refine Fits.same (f := b) ?_ rfl rfl rfl rfl
  have mix := (enter_mixed entry).2
  intro k d mem
  rw [mix.pending] at mem
  split at mem
  case isFalse => contradiction
  rename_i yes
  rcases input mem with old|⟨e,hit,v⟩
  · exact .inl ⟨.inl old,protected_old ok entry yes old.2.1,
      fun _ u => protected_old ok entry yes (old.2.2 u)⟩
  obtain ⟨src,held⟩ := constraints (permit_each pass hit)
  have guard : Shields (args.map Prod.fst) b d := by
    intro slot eq
    have refers := v.source
    cases tag : e.loan with
    | none => simp [tag,Loan.Refers,eq] at refers
    | hidden =>
      rw [tag] at refers
      exact protected_old ok entry yes (refers eq)
    | input x =>
      simp [tag,Loan.all] at src
      rw [tag] at refers
      exact protected_name ok entry yes valid (refers eq) src.1 (fun h => src.2 (named h))
  by_cases moved : e.handle ∈ consume table t.text args
  · have take : (.taken,e.handle) ∈ args ∧ table.consumers.contains t.text := by
      unfold consume at moved
      split at moved
      · exact ⟨mem_taken.mp moved,by assumption⟩
      contradiction
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp take.1
    have active := notVacant v.name (counted _ (exclusive_mentioned take.1 rfl rfl))
    have bound := mix.binding i _ here
    simp [Input.Bound,Passing.heap,active,v.name] at bound
    refine .inr ⟨⟨i+1,.hidden,true⟩,?_,Nat.succ_ne_zero i,bound.1,fun _ => bound.2,guard,fun _ => ⟨k,e,hit,v,moved⟩⟩
    rw [Table.entry,ite_eq_left take.2]
    apply List.mem_filterMap.mpr
    refine ⟨i,List.mem_range.mpr (by rw [List.length_map]; exact List.getElem?_eq_some_iff.mp here |>.choose),?_⟩
    simp [List.getElem?_map,here]
  exact .inl ⟨.inr ⟨e,hit,v,moved⟩,
    protected_name ok entry yes valid v.name v.positive (held moved).1,guard⟩

end Accord.TaskSafety
