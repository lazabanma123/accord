import Accord.Proof.AccessCells
import Accord.Proof.CallRoute

/-! 入口权限从实际调用的参数表、绑定结果和独占冲突检查获得。
    两个共享形参可以指向同一个物理对象。 -/
namespace Accord.Run.Access
open Physical Lower

variable {ms : List Passing} {a b f : Frame} {args : List Input.Arg} {cross : Bool}
    {target : Option Nat} {outputs : Option (List (Nat × Ty))} {p : Procedure}

structure Permit (ms : List Passing) (args : List Input.Arg) (target : Option Nat)
    (outputs : Option (List (Nat × Ty))) : Prop where
  arg : ∀ ⦃m x⦄, (m,x) ∈ args → (m.heap → x ≠ 0) ∧ (m.exclusive → canWrite ms x)
  result : ∀ ⦃x⦄, target = some x → canWrite ms x
  field : ∀ ⦃x ty⦄, (x,ty) ∈ outputs.getD [] → ty.resource → canWrite ms x

theorem permit {t slots} (ok : respects ms [] (.invoke t args target outputs slots)) :
    Permit ms args target outputs := by
  simp only [respects,ResultPorts.targets,List.all_append,Bool.and_eq_true,List.contains_nil,
    Bool.not_false,Bool.and_true] at ok
  refine ⟨?_,?_,fun _ _ => writableField ok.2.2⟩
  · intro m x hit
    have a := List.all_eq_true.mp ok.1 _ hit
    simp at a
    grind
  · intro x hit
    exact List.all_eq_true.mp ok.2.1 _ (by simp [hit])

theorem Permit.unhanded {s} (ok : Permit ms args target outputs) (q : Protected ms f s) :
    ¬ Return.Handed f args s := by
  rintro ⟨m,x,mem,_,ex,atX⟩
  exact q.ne ((ok.arg mem).2 ex) atX rfl

theorem enter_shape (ok : enter f args cross = .ok (a,b)) :
    (cross → f.env 0 = some 0) ∧ b.bundle = none ∧ b.stack = [] := by
  unfold enter at ok
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := bind_ok ok
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨r,fold,eq⟩ := bind_ok more
    cases eq
    refine ⟨by intro; first | contradiction | exact eq_of_beq (by assumption),?_⟩
    refine fold_ok (fun z : List Value × Frame × List Input.Site × Std.Legacy.Range =>
      z.2.1.bundle = none ∧ z.2.1.stack = []) ⟨rfl,rfl⟩ fold ?_
    rintro ⟨mode,id⟩ _ p hp t hit
    clear ok more fold
    dsimp only at hit
    repeat' first | contradiction | split at hit
    all_goals cases hit; exact hp

theorem source {i s : Nat} (h : MixedInputs f b args cross) (name : b.env (i+1) = some s) :
    ∃ m x, args[i]? = some (m,x) ∧ m.heap ∧ f.env x = some s := by
  cases hit : args[i]? with
  | none =>
    have out := (h.outside (i+1) (Nat.lt_succ_of_le (List.getElem?_eq_none_iff.mp hit))).1
    rw [out] at name; contradiction
  | some arg =>
    obtain ⟨m,x⟩ := arg
    have v := h.binding _ _ hit
    unfold Input.Bound at v
    split at v
    · rename_i heap
      split at v
      · rw [v.1] at name; contradiction
      obtain ⟨u,orig,atI,_⟩ := v
      rw [atI] at name
      cases name
      exact ⟨m,x,rfl,heap,orig⟩
    · rw [v.1] at name; contradiction

theorem param {i m x} (hit : args[i]? = some (m,x)) :
    canWrite (args.map Prod.fst) (i+1) = true ↔ m ≠ .shared :=
  formal (by rw [List.getElem?_map,hit]; rfl)

theorem entered (h : Valid ms f) (ok : Permit ms args target outputs)
    (entry : enter f args (Cross p args outputs) = .ok (a,b)) :
    Valid (args.map Prod.fst) b := by
  have mix := (enter_mixed entry).2
  obtain ⟨root,empty,_⟩ := enter_shape entry
  have positive {i s} (atI : b.env (i+1) = some s) :
      Cross p args outputs ∧ (f.heap.data s).isSome ∧ s ≠ 0 := by
    obtain ⟨m,x,hit,heap,atX⟩ := source mix atI
    have mem := List.mem_of_getElem? hit
    have any : args.any (·.1.heap) := List.any_eq_true.mpr ⟨(m,x),mem,heap⟩
    have cross : Cross p args outputs := by simp [Cross,any]
    refine ⟨cross,h.live atX,?_⟩
    rintro rfl
    exact (ok.arg mem).1 heap (h.unique zero (root cross) atX).symm
  have base {s} (at0 : b.env 0 = some s) : Cross p args outputs ∧ s = 0 := by
    rw [mix.root] at at0
    split at at0
    · cases at0; exact ⟨by assumption,rfl⟩
    · contradiction
  refine ⟨?_,?_,by rw [empty]; simp [Fields]⟩
  · intro i s live
    rw [mix.heap]
    cases i with
    | zero =>
      obtain ⟨cross,rfl⟩ := base live
      rw [ite_eq_left cross]; exact h.live (root cross)
    | succ i =>
      obtain ⟨cross,data,_⟩ := positive live
      rw [ite_eq_left cross]; exact data
  · intro i j s writable one two
    cases i <;> cases j
    · rfl
    · exact ((positive two).2.2 (base one).2).elim
    · exact ((positive one).2.2 (base two).2).elim
    rename_i i j
    obtain ⟨m,x,left,_⟩ := source mix one
    obtain ⟨n,y,right,_⟩ := source mix two
    have ne := (param left).mp writable
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact (ne (mix.alias lt left right one two).1).elim
    · rw [eq]
    · exact (ne (mix.alias gt right left two one).2).elim

/-- 调用者没有交出的旧对象，子帧无权写入。保留的默认堆另由第零列守卫。 -/
theorem hidden {s} (mix : MixedInputs f b args cross) (yes : cross)
    (live : (f.heap.data s).isSome) (old : ¬ Return.Handed f args s) (nonzero : s ≠ 0) :
    Protected (args.map Prod.fst) b s ∧ SameCell f b s := by
  have heap : b.heap = f.heap := by rw [mix.heap,ite_eq_left yes]
  refine ⟨⟨by rw [heap]; exact live,?_⟩,
    by constructor <;> first | rw [heap] | rw [mix.trees,ite_eq_left yes]⟩
  intro i name
  cases i with
  | zero =>
    rw [mix.root,ite_eq_left yes] at name
    exact (nonzero (Option.some.inj name).symm).elim
  | succ i =>
    obtain ⟨m,x,hit,hp,atX⟩ := source mix name
    have uniq : ¬ m.exclusive := fun ex => old ⟨m,x,List.mem_of_getElem? hit,hp,ex,atX⟩
    have read : m = .shared := by cases m <;> first | rfl | contradiction
    exact Bool.eq_false_iff.mpr (fun w => (param hit).mp w read)

theorem root_present (entry : enter f args cross = .ok (a,b)) (yes : cross) :
    f.env 0 = some 0 := (enter_shape entry).1 yes

end Accord.Run.Access
