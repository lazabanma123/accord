import Accord.Proof.ReturnStages
import Accord.Proof.ExitLocal
import Accord.Proof.ControlFlow
import Accord.Proof.ReturnGuard

/-! 在真正的 leave 上证明两个交接循环都能通过。保留后续中断的
    具体位置及见证，避免把相同的错误文本当成同一次失败。 -/
namespace Accord.Run.Entry
open Transfer NameBalance ExitPorts

variable {a b : Frame} {args : List Input.Arg} {output target : Option Nat}
    {layout : Option ReturnCheck.Fields} {err : String}

/-- 交接循环、独立清理和返回控制均已排除。只剩单结果的不活跃标记。 -/
inductive Obstacle (b : Frame) (output : Option Nat) : String → Prop
  | inactive (i : Nat) (present : i ∈ b.vacant) (whereAt : output = some i) :
      Obstacle b output "MATCH: 被调者遗留非活跃位置"

private theorem at_bind {α β : Type} {x : Check α} {k : α → Check β} (P : α → Prop)
    (bad : (x >>= k) = .error err) (good : ∃ y, x = .ok y ∧ P y) :
    ∃ y, P y ∧ k y = .error err := by
  obtain ⟨y,e,hy⟩ := good
  rw [e] at bad
  exact ⟨_,hy,bad⟩

private theorem has_original (ok : Status a b args output target layout)
    {m x} (atX : (m,x) ∈ args) (heap : m.heap) :
    ((a.env x).isNone && !a.vacant.contains x) = false := by
  rcases count_one (ok.original atX heap) with h|h
  · obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp h.1
    simp [hit]
  have mem := List.count_pos_iff.mp (show 0 < a.vacant.count x by rw [h.2]; decide)
  simp [mem]

theorem progress (ok : Status a b args output target layout)
    (cert : Basis a b args (destinations target layout))
    (base : (layout.isSome || output.isSome || args.any (·.1.heap)) = true → b.env 0 = some 0)
    (keep : (layout.isSome || output.isSome || args.any (·.1.heap)) = true →
      Intact a b args ∧ Accounted a b args)
    (plain : (layout.isSome || output.isSome || args.any (·.1.heap)) = false → EmptyStore b)
    (exited : b.exit = some .returned ∧ ReturnControl.Returned b)
    (zero : 0 ∉ b.vacant)
    (init : Pending b (Waiting args 0 b output) [0] b.vacant)
    (bad : leave a b args output target layout = .error err) :
    Obstacle b output err := by
  simp only [leave,ok.types,↓reduceIte] at bad
  let first := AtArgs a b args output (destinations target layout)
  obtain ⟨u,wait,fields⟩ := at_bind (first [] args.length)
    bad (assign first (args := args) (start := 0) (by simp) rfl rfl
      ⟨init,cert.start init rfl,by intro s; simp⟩ (by
      intro m x ys v j tail next hit suffix current
      clear bad
      dsimp only
      rw [next]
      dsimp only
      obtain ⟨pending,placed,sent⟩ := current
      have more := sent.more
      have orig := has_original ok (List.mem_of_getElem? hit)
      cases m
      case value => exact ⟨_,rfl,rfl,pending,placed.scalar (by decide) rfl rfl,more⟩
      case update =>
        obtain ⟨_,cell⟩ := ok.update hit
        simp (config := {ground := true}) only [Passing.heap,cell,
          Bool.false_eq_true,↓reduceIte]
        exact ⟨_,rfl,rfl,pending,placed.scalar (by decide) rfl rfl,more⟩
      all_goals
        simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
          orig rfl,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      case taken => exact ⟨_,rfl,rfl,pending,placed.taken rfl rfl,more⟩
      all_goals
        change Pending b ((j+1)::Waiting ys (j+1) b output) v.2.1 v.2.2.2.1 at pending
        have distinct := (List.nodup_cons.mp pending.unique).1
        split
        · rename_i absent
          obtain ⟨name,after⟩ := pending.empty (List.contains_iff_mem.mp absent)
          try rw [←ok.shared hit,name]
          refine ⟨_,rfl,rfl,after,?_,more⟩
          refine placed.argument cert.sources rfl distinct ?_ (by exact Nat.le_refl _) ?_
          · rw [name]
          intro s _ cell
          rw [name] at cell
          contradiction
        · rename_i live
          obtain ⟨active,after⟩ := pending.real (mt List.contains_iff_mem.mpr live)
          obtain ⟨slot,name⟩ := Option.isSome_iff_exists.mp active
          rw [name]
          try rw [←ok.shared hit,name]; simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          refine ⟨_,rfl,rfl,after,?_,more⟩
          refine placed.argument cert.sources rfl distinct ?_ (by exact Nat.le_max_left _ _) ?_
          · rw [name]
          intro s due cell
          exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _),
            cert.step cell due hit suffix rfl⟩))
  clear bad
  have same : ResultPorts.sameTypes (b.bundle.getD []) (layout.getD []) := by
    have types := ok.types
    revert types
    cases b.bundle <;> cases layout <;> first | exact id | intro; contradiction | intro; rfl
  let second := AtCols a b args output target
  obtain ⟨v,last,back⟩ := at_bind (second [] []) fields
    (deliver second (b := b) (fun _ mem => mem) same
      ⟨wait.pending,wait.places,cert.recv.distinct⟩ (by
      intro src ty ys w dst tail next hit current
      clear fields
      dsimp only
      rw [next]
      dsimp only
      obtain ⟨pending,placed,fresh⟩ := current
      split
      · rename_i resource
        simp only [ResultPorts.owners,List.filterMap_cons,resource,↓reduceIte,
          List.cons_append] at pending placed fresh
        have unique := (List.nodup_cons.mp pending.unique).1
        obtain ⟨unseen,rest⟩ := List.nodup_cons.mp fresh
        split
        · rename_i empty
          obtain ⟨none,after⟩ := pending.empty (List.contains_iff_mem.mp empty)
          exact ⟨_,rfl,rfl,after,placed.field cert.sources unique unseen
            (Nat.le_refl _) (.inl ⟨rfl,none⟩),rest⟩
        · rename_i live
          obtain ⟨active,after⟩ := pending.real (mt List.contains_iff_mem.mpr live)
          obtain ⟨_,name⟩ := Option.isSome_iff_exists.mp active
          rw [name]
          refine ⟨_,rfl,rfl,after,?_,rest⟩
          apply placed.field cert.sources unique unseen (Nat.le_max_left _ _)
          exact .inr ⟨by rw [name],Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
      · rename_i plain
        simp only [ResultPorts.owners,List.filterMap_cons,plain] at pending placed fresh
        obtain ⟨_,val⟩ := ok.scalar hit plain
        rw [val]
        exact ⟨_,rfl,rfl,pending,placed.same (Nat.le_refl _) (fun _ _ => Iff.rfl),fresh⟩))
  clear fields
  obtain ⟨last,positions,new⟩ := last
  simp only [ResultPorts.owners,List.filterMap_nil,List.nil_append] at last positions new
  split at back
  case isFalse stale =>
    cases back
    cases eq : v.2.2.1 with
    | nil => rw [eq] at stale; contradiction
    | cons i xs =>
      have mem := last.vacant (i := i) (by rw [eq]; simp)
      have nz : i ≠ 0 := by rintro rfl; exact zero mem.1
      exact .inactive _ mem.1 (by simpa using (mem.2.resolve_left nz))
  rename_i empty
  obtain ⟨ret,stack,has⟩ := exited
  obtain ⟨val,value⟩ := Option.isSome_iff_exists.mp has
  split at back
  · rename_i alone
    rw [finish_empty (plain (by simpa using alone)) ret value stack] at back
    contradiction
  rename_i shared
  have crosses : (layout.isSome || output.isSome || args.any (·.1.heap)) = true := by
    cases h : layout.isSome || output.isSome || args.any (·.1.heap)
    · rw [h] at shared; contradiction
    rfl
  have clean := base crosses
  simp only [ret,stack,clean,value,List.isEmpty_nil,beq_self_eq_true,
    show (some Exit.returned == some .returned) = true from rfl,Bool.and_true,↓reduceIte] at back
  have account {out : Frame} {ps : List Nat} (all : Visible b ps)
      (failed : resume a b out ps u.2.2.1 = .error err) (ready : Places a b args out [] [] []) :
      Obstacle b output err :=
    by
      obtain ⟨intact,complete⟩ := keep crosses
      obtain ⟨_,ok⟩ := settle cert.sources.valid intact complete ready wait.collected.done all
      rw [ok] at failed
      contradiction
  cases out : output with
  | none =>
    rw [out] at last back account
    have all : Visible b v.2.1 := fun _ live =>
      (last.visible live).resolve_right (by simp)
    dsimp only at back
    have absent : target = none := Option.isNone_iff_eq_none.mp (by
      have flag := ok.target
      rw [out] at flag
      cases target <;> first | rfl | contradiction)
    rw [out,absent] at positions
    split at back <;> refine account all back ?_
    all_goals exact positions.same (by exact Nat.le_refl _) (fun _ _ => Iff.rfl)
  | some x =>
    have flag := ok.target
    rw [out] at flag last back account
    obtain ⟨dst,hit⟩ := Option.isSome_iff_exists.mp flag
    have act : x ∉ v.2.2.1 := by simp [List.isEmpty_iff.mp empty]
    change Pending b [x] _ _ at last
    obtain ⟨real,after⟩ := last.real act
    obtain ⟨slot,found⟩ := Option.isSome_iff_exists.mp real
    have all : Visible b (x::v.2.1) := fun _ live =>
      (after.visible live).resolve_right (by simp)
    simp only [hit,found] at back
    rw [out,hit] at positions
    refine account all back ?_
    refine positions.field cert.sources (by simp) (by simp) (by exact Nat.le_max_left _ _) ?_
    exact .inr ⟨by rw [found],Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩

theorem transfer {code : CheckedProcedures} {n d : Nat} {q : Procedure} {f child : Frame}
    {label : String} (modes : args.map Prod.fst = q.modes)
    (entered : enter f args (Cross q args layout) = .ok (a,child))
    (proof : Access.Verified code n d q (stamp child label))
    (ran : executeCode code.items d q.code (stamp child label) = .ok b)
    (ok : Status a b args q.output target layout)
    {ms : List Passing} (valid : Access.Valid ms f) (permit : Access.Permit ms args target layout)
    (recv : Receivers args (destinations target layout))
    (service : Cross q args layout → Preserved a b)
    (bad : back q a args target layout b = .error err) :
    Exact args q.output (Cross q args layout) b ∧ Obstacle b q.output err := by
  obtain ⟨names,wait,noZero⟩ := ready_exit modes entered proof ran
  have rest := (enter_mixed entered).1
  have parent : Access.Valid ms a := by
    rw [rest]; exact ⟨valid.live,valid.unique,valid.outputs⟩
  have final := (proof.entry.2.2 ran).valid
  rw [←modes] at final
  have start : Cross q args layout → a.env 0 = some 0 := by
    rw [rest]; exact (Access.enter_shape entered).1
  have base := fun yes => (service yes).name
  have tracked : Tracked (stamp child label) (stamp child label) := by
    have origin := proof.entry.1
    cases n <;> rw [Origin.Verified] at origin
    · contradiction
    exact origin.2.1
  have exited := ReturnControl.end_state (bundle := code) proof.member tracked
    (Access.enter_shape entered).2.2 ran
  have cert := basis parent permit recv ok final start base names noZero
  refine ⟨names,progress ok cert base (fun yes => ⟨intact modes entered yes proof ran (service yes),
    accounted entered yes proof ran ok.original⟩)
    (isolated entered proof ran ok.types names) exited (root_present names noZero base) wait ?_⟩
  unfold back at bad
  cases e : leave a b args q.output target layout <;> rw [e] at bad
  · cases bad; rfl
  contradiction

end Accord.Run.Entry
