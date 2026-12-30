import Accord.Proof.ExitCounts

/-! 从子帧的名字重数构造 leave 的循环不变量。每个待交接名有且仅有
    一个去处，活槽登记在 ports 中，非活跃的列消耗一个占位。 -/
namespace Accord.Run.Entry
open ExitPorts NameBalance

variable {b : Frame} {args : List Input.Arg} {output : Option Nat} {cross : Bool}
    {ports todo inactive : List Nat} {i : Nat}

private theorem just_one (distinct : todo.Nodup) (mem : i ∈ todo) : todo.count i = 1 := by
  induction todo with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [List.count_eq_zero_of_not_mem notin]
    have ne : x ≠ i := fun eq => notin (eq.symm ▸ tail)
    rw [List.count_cons,ih rest tail,ite_eq_right (mt eq_of_beq ne)]

def Waiting (args : List Input.Arg) (i : Nat) (b : Frame) (output : Option Nat) :=
  parameters returned (i+1) (args.map Prod.fst) ++
    (ResultPorts.owners (b.bundle.getD []) ++ output.toList)

structure Pending (b : Frame) (todo ports inactive : List Nat) : Prop where
  unique : todo.Nodup
  site : ∀ ⦃i⦄, i ∈ todo →
    ((b.env i).isSome ∧ i ∉ inactive) ∨ (b.env i = none ∧ inactive.count i = 1)
  visible : ∀ ⦃i⦄, (b.env i).isSome → i ∈ ports ∨ i ∈ todo
  vacant : ∀ ⦃i⦄, i ∈ inactive → i ∈ b.vacant ∧ (i = 0 ∨ i ∈ todo)

theorem pending (names : Exact args output cross b)
    (nonzero : 0 ∉ claims args output b) :
    Pending b (Waiting args 0 b output) [0] b.vacant := by
  have perm : (claims args output b).Perm (Waiting args 0 b output) := by
    rw [claims,Waiting,List.append_assoc]
    exact List.perm_append_comm.append_left _
  have missing (j : Nat) (ne : j ≠ 0) (absent : j ∉ Waiting args 0 b output) :
      b.env j = none ∧ j ∉ b.vacant := by
    apply count_zero
    rw [names.counts,perm.count_eq]
    simp [root,ne,List.count_eq_zero_of_not_mem absent]
  refine ⟨perm.nodup_iff.mp names.distinct,?_,?_,?_⟩
  · intro j here
    have mem := perm.mem_iff.mpr here
    have ne : j ≠ 0 := by rintro rfl; contradiction
    apply count_one
    rw [names.counts,just_one names.distinct mem]
    simp [root,ne]
  · intro j yes
    by_cases ne : j = 0
    · exact .inl (by simp [ne])
    exact .inr (Classical.byContradiction fun miss => by
      rw [(missing j ne miss).1] at yes; contradiction)
  intro j here
  refine ⟨here,?_⟩
  by_cases ne : j = 0
  · exact .inl ne
  exact .inr <| Classical.byContradiction fun miss => (missing j ne miss).2 here

theorem Pending.real (p : Pending b (i::todo) ports inactive) (act : i ∉ inactive) :
    (b.env i).isSome ∧ Pending b todo (i::ports) inactive := by
  have a := (p.site (List.mem_cons_self ..)).resolve_right fun h => by
    rw [List.count_eq_zero_of_not_mem act] at h; exact Nat.zero_ne_one h.2
  refine ⟨a.1,(List.nodup_cons.mp p.unique).2,fun _ h => p.site (.tail _ h),?_,?_⟩
  · intro j live
    rcases p.visible live with done|h
    · exact .inl (.tail _ done)
    rcases List.mem_cons.mp h with rfl|rest
    · exact .inl (.head _)
    exact .inr rest
  intro j h
  obtain ⟨init,z⟩ := p.vacant h
  refine ⟨init,z.imp_right ?_⟩
  exact fun mem => (List.mem_cons.mp mem).resolve_left fun eq => act (eq ▸ h)

theorem Pending.empty (p : Pending b (i::todo) ports inactive) (vac : i ∈ inactive) :
    b.env i = none ∧ Pending b todo ports (inactive.erase i) := by
  obtain ⟨none,one⟩ := (p.site (List.mem_cons_self ..)).resolve_left fun h => h.2 vac
  obtain ⟨notin,distinct⟩ := List.nodup_cons.mp p.unique
  refine ⟨none,distinct,?_,?_,?_⟩
  · intro j here
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [List.mem_erase_of_ne ne,List.count_erase_of_ne ne]
    exact p.site (.tail _ here)
  · intro j live
    exact (p.visible live).imp_right fun mem =>
      (List.mem_cons.mp mem).resolve_left (by rintro rfl; rw [none] at live; contradiction)
  intro j here
  have ne : j ≠ i := by
    rintro rfl
    have pos := List.count_pos_iff.mpr here
    rw [List.count_erase_self,one] at pos; contradiction
  obtain ⟨old,u⟩ := p.vacant ((List.mem_erase_of_ne ne).mp here)
  exact ⟨old,u.imp_right (fun mem => (List.mem_cons.mp mem).resolve_left ne)⟩

theorem ready_exit {code : CheckedProcedures} {n d : Nat} {p : Procedure} {f caller child : Frame}
    {label : String} (modes : args.map Prod.fst = p.modes)
    (enterOk : enter f args cross = .ok (caller,child))
    (proof : Access.Verified code n d p (stamp child label))
    (ran : executeCode code.items d p.code (stamp child label) = .ok b) :
    Exact args p.output cross b ∧ Pending b (Waiting args 0 b p.output) [0] b.vacant ∧
      0 ∉ claims args p.output b := by
  have h := exact_exit (code.exits _ proof.member) modes enterOk proof ran
  suffices nz : 0 ∉ claims args p.output b from ⟨h,pending h nz,nz⟩
  rw [claims,List.mem_append,List.mem_append]
  rintro ((pos|out)|col)
  · exact below (k := 1) (by decide) pos
  · have grant := ((Bool.and_eq_true _ _).mp (code.access _ proof.member)).1
    cases target : p.output with
    | none => simp [target] at out
    | some j =>
      simp [target] at out
      subst j
      simp [target,Lower.canExport] at grant
  · obtain ⟨⟨j,ty⟩,atJ,e⟩ := List.mem_filterMap.mp col
    dsimp only at e
    split at e
    · rename_i yes
      cases e
      have permit := (proof.entry.2.2 ran).valid.outputs atJ yes
      simp [Lower.canExport] at permit
    contradiction

end Accord.Run.Entry
