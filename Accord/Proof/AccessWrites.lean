import Accord.Proof.AccessEntry
import Accord.Proof.TypeEquality

/-! 检查实际 leave 的每次写回。调用者增加的名字只能来自
    可交出的列。共享实参写回同一槽，不产生新的所有者。 -/
namespace Accord.Run.Access
open Physical Lower SHITalgebra

variable {may : Nat → Prop} {a b f g : Frame} {args : List Input.Arg}
    {target output : Option Nat} {outputs : Option (List (Nat × Ty))} {x s : Nat}

/-- 在两个不同的帧之间追踪返回的物理来源。 -/
def Export (args : List Input.Arg) (b : Frame) (s : Nat) : Prop :=
  ∃ i, canExport (args.map Prod.fst) i ∧ b.env i = some s

/-- 只有独占堆形参、直接结果或资源结果列可以改变资源绑定。
    普通值的 update 只写 vars，不能为写回资源名字提供理由。 -/
def Receiver (args : List Input.Arg) (target : Option Nat)
    (outputs : Option (List (Nat × Ty))) (x : Nat) : Prop :=
  (∃ m, (m,x) ∈ args ∧ m.heap ∧ m.exclusive) ∨ target = some x ∨
    ∃ ty, (x,ty) ∈ outputs.getD [] ∧ ty.resource

theorem Permit.write {ms} (w : Permit ms args target outputs)
    (dest : Receiver args target outputs x) : canWrite ms x := by
  rcases dest with ⟨m,mem,_,ex⟩ | hit | ⟨ty,mem,hp⟩
  · exact (w.arg mem).2 ex
  · exact w.result hit
  · exact w.field mem hp

structure Writes (may : Nat → Prop) (a b : Frame) (args : List Input.Arg) (g : Frame) : Prop where
  bound : ∀ i, g.width ≤ i → g.env i = none
  bundle : g.bundle = a.bundle
  binding : ∀ ⦃x⦄, ¬ may x → g.env x = a.env x
  origin : ∀ ⦃x s⦄, g.env x = some s → a.env x = some s ∨ Export args b s

namespace Writes

theorem same (h : Writes may a b args f) (env : g.env = f.env) (bundle : g.bundle = f.bundle)
    (wide : f.width ≤ g.width) : Writes may a b args g := by
  refine ⟨fun i hi => ?_,bundle.trans h.bundle,?_,?_⟩
  · rw [env]; exact h.bound i (Nat.le_trans wide hi)
  · rw [env]; exact h.binding
  · rw [env]; exact h.origin

theorem set {v : Option Nat} (h : Writes may a b args f)
    (change : v = a.env x ∨ (may x ∧ ∀ s, v = some s → Export args b s))
    (env : g.env = put f.env x v) (bundle : g.bundle = f.bundle)
    (wide : f.width ≤ g.width) (limit : v.isSome → x < g.width) :
    Writes may a b args g := by
  refine ⟨?_,bundle.trans h.bundle,?_,?_⟩
  · intro i hi
    rw [env]
    by_cases eq : i = x
    · subst i
      have : v = none := by cases v <;> first | rfl | exact False.elim ((Nat.not_lt.mpr hi) (limit rfl))
      simp [put,this]
    · simp [put,eq,h.bound i (Nat.le_trans wide hi)]
  · intro i rd
    rw [env]
    by_cases eq : i = x
    · subst i
      rcases change with orig|⟨w,_⟩
      · simp [put,orig]
      · exact (rd w).elim
    · simp [put,eq,h.binding rd]
  · intro i u name
    rw [env] at name
    by_cases eq : i = x
    · subst i
      simp [put] at name
      exact change.imp (fun old => old.symm.trans name) (fun fresh => fresh.2 u name)
    · exact h.origin (by simpa [put,eq] using name)

theorem clear (h : Writes may a b args f) (write : a.env x = none ∨ may x)
    (env : g.env = put f.env x none) (bundle : g.bundle = f.bundle)
    (width : f.width = g.width) : Writes may a b args g :=
  h.set (write.imp Eq.symm (fun w => ⟨w,by simp⟩)) env bundle (Nat.le_of_eq width) (by simp)

theorem accept (h : Writes may a b args f) (write : some s = a.env x ∨ may x ∧ Export args b s)
    (env : g.env = put f.env x (some s)) (bundle : g.bundle = f.bundle)
    (width : g.width = max f.width (x+1)) : Writes may a b args g :=
  h.set (write.imp_right (fun ⟨w,e⟩ => ⟨w,by intro t hit; cases hit; exact e⟩))
    env bundle (by omega) (by intros; omega)

theorem resumeOk {ps hs} (h : Writes may a b args f) (ok : resume a b f ps hs = .ok g) :
    Writes may a b args g := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  cases last
  apply h.same
  · split
    · funext i
      simp [compact,Array.getElem?_range]
      split
      · rfl
      · exact (h.bound i (by omega)).symm
    · rfl
  · split <;> rfl
  · split <;> exact Nat.le_max_left _ _

end Writes

private abbrev Args := Frame × List Nat × List Nat × List Nat × Std.Legacy.Range

private theorem writeArgs {xs : List Input.Arg} {k : Input.Arg → Args → Check (ForInStep Args)}
    {p r : Args} {start : Nat} (ok : forIn xs p k = .ok r)
    (len : start + xs.length = args.length) (idx : p.2.2.2.2 = [start:args.length])
    (suffix : args.drop start = xs) (initial : Writes may a b args p.1)
    (next : ∀ m x (u : Args) j tail t, Std.Stream.next? u.2.2.2.2 = some (j,tail) →
      args[j]? = some (m,x) → Writes may a b args u.1 → k (m,x) u = .ok t →
      ∃ v, t = .yield v ∧ v.2.2.2.2 = tail ∧ Writes may a b args v.1) :
    Writes may a b args r.1 := by
  induction xs generalizing p start with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact initial
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    have step : Std.Stream.next? p.2.2.2.2 = some (start,[start+1:args.length]) := by
      rw [idx]; change (if start < args.length then _ else _) = _
      rw [ite_eq_left (by simp at len; omega : start < args.length)]
    have here : args[start]? = some (m,x) := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨v,rfl,stream,after⟩ := next m x p _ _ t step here initial one
    exact ih (p := v) (start := start+1) rest (by simp at len; omega) stream
      (by rw [← List.drop_drop,suffix]; rfl) after

private abbrev Cols := Frame × List Nat × List Nat × List (Nat × Ty)

private theorem writeFields {xs : List (Nat × Ty)} {k : Nat × Ty → Cols → Check (ForInStep Cols)}
    {p r : Cols} (ok : forIn xs p k = .ok r) (same : ResultPorts.sameTypes xs p.2.2.2)
    (initial : Writes may a b args p.1) (srcOK : Fields (args.map Prod.fst) xs)
    (dstOK : ∀ ⦃x ty⦄, (x,ty) ∈ p.2.2.2 → ty.resource → may x)
    (next : ∀ src ty (u : Cols) dst tail t,
      Std.Stream.next? u.2.2.2 = some ((dst,ty),tail) →
      (ty.resource → canExport (args.map Prod.fst) src ∧ may dst) →
      Writes may a b args u.1 → k (src,ty) u = .ok t →
      ∃ v, t = .yield v ∧ v.2.2.2 = tail ∧ Writes may a b args v.1) :
    Writes may a b args r.1 := by
  induction xs generalizing p with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact initial
  | cons hd xs ih =>
    obtain ⟨src,ty⟩ := hd
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    cases e : p.2.2.2 with
    | nil => simp [ResultPorts.sameTypes,e] at same
    | cons field ys =>
      obtain ⟨dst,other⟩ := field
      simp only [ResultPorts.sameTypes,Ty.beq_list_iff,e,List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,eq⟩ := same
      rw [e] at dstOK
      have first : Std.Stream.next? p.2.2.2 = some ((dst,ty),ys) := by rw [e]; rfl
      obtain ⟨v,rfl,stream,after⟩ := next src ty p _ _ _ first
        (fun hp => ⟨srcOK (.head _) hp,dstOK (.head _) hp⟩) initial one
      exact ih (p := v) rest (by rw [stream,ResultPorts.sameTypes,Ty.beq_list_iff]; exact eq) after
        (fun _ _ mem => srcOK (.tail _ mem)) (by rw [stream]; exact fun _ _ mem => dstOK (.tail _ mem))

private theorem resultTypes {u v} (layout : ResultPorts.compatible u v) :
    ResultPorts.sameTypes (u.getD []) (v.getD []) := by
  cases u <;> cases v <;> first | contradiction | rfl | exact layout

private theorem exclusiveArg {i x} (hit : args[i]? = some (.owned,x)) :
    canExport (args.map Prod.fst) (i+1) := by
  simp only [canExport,Bool.and_eq_true]
  exact ⟨by simp,(param hit).mpr (by intro eq; cases eq)⟩

theorem writeback (ha : Within a)
    (send : output.all (canExport (args.map Prod.fst))) (hb : Valid (args.map Prod.fst) b)
    (ok : leave a b args output target outputs = .ok g) :
    Writes (Receiver args target outputs) a b args g ∧ ((outputs.isSome || output.isSome || args.any (·.1.heap)) →
      b.env 0 = some 0) := by
  by_cases layout : ResultPorts.compatible b.bundle outputs = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have argsOK := writeArgs (may := Receiver args target outputs) (a := a) (b := b) (args := args) (start := 0) one
    (by simp) rfl rfl ⟨ha.names,rfl,fun _ _ => rfl,fun _ _ e => .inl e⟩ (by
    intro m x p j tail t next atJ init hit
    have writable (hp : m.heap) (ex : m.exclusive) : Receiver args target outputs x :=
      .inl ⟨m,List.mem_of_getElem? atJ,hp,ex⟩
    dsimp only at hit
    rw [next] at hit
    clear ok one rest
    cases m <;> simp (config := {ground := true}) only [Passing.heap, Passing.exclusive,
      Bool.true_and,Bool.false_and,Bool.false_eq_true, ↓reduceIte] at hit
    all_goals
      repeat' first | contradiction | split at hit
      all_goals cases hit; refine ⟨_,rfl,rfl,?_⟩
      all_goals first
        | exact init.same rfl rfl (Nat.le_refl _)
        | exact init.clear (.inr (writable rfl rfl)) rfl rfl rfl
        | exact init.accept (.inr ⟨writable rfl rfl,_,exclusiveArg atJ,by assumption⟩) rfl rfl rfl
        | exact init.clear (.inl (by rename_i absent; simpa using absent)) rfl rfl rfl
        | exact init.accept (.inl (by rename_i orig; simpa using orig)) rfl rfl rfl)
  obtain ⟨v,two,last⟩ := bind_ok rest
  have cols := writeFields two (resultTypes layout) argsOK hb.outputs
    (fun _ ty mem hp => .inr (.inr ⟨ty,mem,hp⟩)) (by
    intro src ty p dst tail t next use init hit
    clear ok one rest two last
    dsimp only at hit
    rw [next] at hit
    dsimp only at hit
    split at hit
    · rename_i own
      repeat' first | contradiction | split at hit
      all_goals cases hit; refine ⟨_,rfl,rfl,?_⟩
      all_goals first
        | exact init.same rfl rfl (Nat.le_refl _)
        | exact init.accept (.inr ⟨(use own).2,_,(use own).1,by assumption⟩) rfl rfl rfl
    · repeat' first | contradiction | split at hit
      all_goals cases hit; exact ⟨_,rfl,rfl,init.same rfl rfl (Nat.le_refl _)⟩)
  clear ok one rest two
  repeat' first | contradiction | split at last
  · rename_i localCall
    obtain ⟨_,_,done⟩ := bind_ok last
    cases done
    exact ⟨cols.same rfl rfl (Nat.le_refl _),by intro yes; rw [yes] at localCall; contradiction⟩
  all_goals
    have root : b.env 0 = some 0 := eq_of_beq ((Bool.and_eq_true _ _).mp
      (by assumption : (b.exit == some Exit.returned && b.stack.isEmpty && b.env 0 == some 0) = true)).2
    refine ⟨Writes.resumeOk ?_ last,fun _ => root⟩
  · exact cols.accept (.inr ⟨.inr (.inl rfl),_,send,by assumption⟩) rfl rfl rfl
  · exact cols.same rfl rfl (Nat.le_refl _)
  · exact cols

end Accord.Run.Access
