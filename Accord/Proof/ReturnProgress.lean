import Accord.Proof.ReturnLoops
import Accord.Proof.ReturnRoot
import Accord.Proof.ReturnLedger

/-! 在真正的 leave 上证明两个交接循环都能通过。保留后续中断的
    具体位置及见证，避免把相同的错误文本当成同一次失败。 -/
namespace Accord.Run.Entry
open Transfer NameBalance ExitPorts

variable {a b : Frame} {args : List Input.Arg} {output target : Option Nat}
    {layout : Option ReturnCheck.Fields} {err : String}

/-- 两个交接循环之后尚需核对的条件。 -/
inductive Obstacle (a b : Frame) (output : Option Nat) : String → Prop
  | inactive (i : Nat) (present : i ∈ b.vacant) (whereAt : output = some i) :
      Obstacle a b output "MATCH: 被调者遗留非活跃位置"
  | localExit {e} (failed : finish b = .error e) : Obstacle a b output e
  | boundary (bad : ¬ (b.exit == some .returned && b.stack.isEmpty) = true) :
      Obstacle a b output "RESOURCE: 调用出口未清理"
  | value (bad : b.result = none) : Obstacle a b output "内部错误：缺少函数结果"
  | ledger {e} (out : Frame) (ports handed : List Nat) (all : Visible b ports)
      (failed : resume a b out ports handed = .error e)
      (witness : Dispute a b out handed e) : Obstacle a b output e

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
    (base : (layout.isSome || output.isSome || args.any (·.1.heap)) = true → b.env 0 = some 0)
    (zero : 0 ∉ b.vacant)
    (init : Pending b (Waiting args 0 b output) [0] b.vacant)
    (bad : leave a b args output target layout = .error err) :
    Obstacle a b output err := by
  simp only [leave,ok.types,↓reduceIte] at bad
  obtain ⟨u,wait,fields⟩ := at_bind (fun v : Args =>
    Pending b (ResultPorts.owners (b.bundle.getD []) ++ output.toList) v.2.1 v.2.2.2.1)
    bad (assign (args := args) (start := 0) (by simp) rfl rfl init (by
      intro m x ys v j tail next hit current
      clear bad
      dsimp only
      rw [next]
      dsimp only
      have orig := has_original ok (List.mem_of_getElem? hit)
      cases m
      case value => exact ⟨_,rfl,rfl,current⟩
      case update =>
        obtain ⟨_,cell⟩ := ok.update hit
        simp (config := {ground := true}) only [Passing.heap,cell,
          Bool.false_eq_true,↓reduceIte]
        exact ⟨_,rfl,rfl,current⟩
      all_goals
        simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
          orig rfl,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      case taken => exact ⟨_,rfl,rfl,current⟩
      all_goals
        change Pending b ((j+1)::Waiting ys (j+1) b output) v.2.1 v.2.2.2.1 at current
        split
        · rename_i absent
          obtain ⟨name,after⟩ := current.empty (List.contains_iff_mem.mp absent)
          try rw [←ok.shared hit,name]
          exact ⟨_,rfl,rfl,after⟩
        · rename_i live
          obtain ⟨active,after⟩ := current.real (mt List.contains_iff_mem.mpr live)
          obtain ⟨slot,name⟩ := Option.isSome_iff_exists.mp active
          rw [name]
          try rw [←ok.shared hit,name]; simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          exact ⟨_,rfl,rfl,after⟩))
  clear bad
  have same : ResultPorts.sameTypes (b.bundle.getD []) (layout.getD []) := by
    have types := ok.types
    revert types
    cases b.bundle <;> cases layout <;> first | exact id | intro; contradiction | intro; rfl
  obtain ⟨v,last,back⟩ := at_bind
    (fun v : Cols => Pending b output.toList v.2.1 v.2.2.1) fields
    (deliver (fun _ mem => mem) same wait (by
      intro src ty ys w dst tail next hit current
      clear fields
      dsimp only
      rw [next]
      dsimp only
      split
      · rename_i resource
        have head : ResultPorts.owners ((src,ty)::ys) = src::ResultPorts.owners ys := by
          simp [ResultPorts.owners,resource]
        rw [head,List.cons_append] at current
        split
        · rename_i empty
          exact ⟨_,rfl,rfl,(current.empty (List.contains_iff_mem.mp empty)).2⟩
        · rename_i live
          obtain ⟨active,after⟩ := current.real (mt List.contains_iff_mem.mpr live)
          obtain ⟨_,name⟩ := Option.isSome_iff_exists.mp active
          rw [name]
          exact ⟨_,rfl,rfl,after⟩
      · rename_i plain
        have head : ResultPorts.owners ((src,ty)::ys) = ResultPorts.owners ys := by
          simp [ResultPorts.owners,plain]
        rw [head] at current
        obtain ⟨_,val⟩ := ok.scalar hit plain
        rw [val]
        exact ⟨_,rfl,rfl,current⟩))
  clear fields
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
  split at back
  · cases e : finish b with
    | error other => rw [e] at back; cases back; exact .localExit e
    | ok x => rw [e] at back; contradiction
  rename_i shared
  have clean := base (by
    cases h : layout.isSome || output.isSome || args.any (·.1.heap)
    · rw [h] at shared; contradiction
    rfl)
  simp only [clean,beq_self_eq_true,Bool.and_true] at back
  split at back
  case isFalse h => cases back; exact .boundary h
  split at back
  case h_2 bad =>
    cases back
    exact .value (by cases e : b.result with
      | none => rfl
      | some x => exact False.elim (bad x e))
  cases out : output with
  | none =>
    rw [out] at last back
    have all : Visible b v.2.1 := fun _ live =>
      (last.visible live).resolve_right (by simp)
    dsimp only at back
    split at back <;> exact .ledger _ _ _ all back (dispute all back)
  | some x =>
    have flag := ok.target
    rw [out] at flag last back
    obtain ⟨dst,hit⟩ := Option.isSome_iff_exists.mp flag
    have act : x ∉ v.2.2.1 := by simp [List.isEmpty_iff.mp empty]
    change Pending b [x] _ _ at last
    obtain ⟨real,after⟩ := last.real act
    obtain ⟨slot,found⟩ := Option.isSome_iff_exists.mp real
    have all : Visible b (x::v.2.1) := fun _ live =>
      (after.visible live).resolve_right (by simp)
    simp only [hit,found] at back
    exact .ledger _ _ _ all back (dispute all back)

theorem transfer {code : CheckedProcedures} {n d : Nat} {q : Procedure} {f child : Frame}
    {label : String} (modes : args.map Prod.fst = q.modes)
    (entered : enter f args (Cross q args layout) = .ok (a,child))
    (proof : Access.Verified code n d q (stamp child label))
    (ran : executeCode code.items d q.code (stamp child label) = .ok b)
    (ok : Status a b args q.output target layout)
    (base : Cross q args layout → b.env 0 = some 0)
    (bad : back q a args target layout b = .error err) :
    Exact args q.output (Cross q args layout) b ∧ Obstacle a b q.output err := by
  obtain ⟨names,wait,noZero⟩ := ready_exit modes entered proof ran
  refine ⟨names,progress ok base (root_present names noZero base) wait ?_⟩
  unfold back at bad
  cases e : leave a b args q.output target layout <;> rw [e] at bad
  · cases bad; rfl
  contradiction

end Accord.Run.Entry
