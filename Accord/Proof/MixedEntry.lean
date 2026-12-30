import Accord.Proof.FrameState

/-! 实际调用入口。按实参顺序标出可见的槽；未激活的列、标量和标量写回
    仍占形参位置，但不参加堆槽的冲突判断。 -/
namespace Accord.Run
open SHITalgebra

namespace Input
abbrev Arg := Passing × Nat
abbrev Site := Nat × Passing

def site (a : Frame) (arg : Arg) : Option Site :=
  if arg.1.heap && !a.vacant.contains arg.2 then
    (a.env arg.2).map (·,arg.1)
  else none

def Compatible (u v : Site) : Prop :=
  u.1 = v.1 → u.2.exclusive = false ∧ v.2.exclusive = false

/-- 这里的 i 是子帧形参号。不同的只读形参可以访问同一实际槽。 -/
def Bound (a b : Frame) (i : Nat) (arg : Arg) : Prop :=
  if arg.1.heap then
    if a.vacant.contains arg.2 then b.env i = none ∧ i ∈ b.vacant
    else ∃ s, a.env arg.2 = some s ∧ b.env i = some s ∧ i ∉ b.vacant
  else b.env i = none ∧ i ∉ b.vacant ∧ i ∈ b.vars

private abbrev State := List Value × Frame × List Site × Std.Legacy.Range

/-- 形参按 1、2、… 写入。空列只记一次，默认堆的 0 号名字没有空列。 -/
def Placeholders (f : Frame) : Prop :=
  0 ∉ f.vacant ∧ ∀ k ∈ f.vacant, f.vacant.count k = 1

private structure Layout (base child : Frame) (i : Nat) : Prop where
  heap : child.heap = base.heap
  trees : child.trees = base.trees
  pending : child.pending = base.pending
  exec : child.exec = base.exec
  released : child.released = base.released
  width : child.width = base.width
  outside : ∀ k, i < k → child.env k = none ∧ k ∉ child.vacant
  root : child.env 0 = base.env 0
  placeholders : Placeholders child

private structure Filled (a base child : Frame) (args : List Arg) (i : Nat) (seen : List Site)
    : Prop extends Layout base child i where
  argsOk : ∀ j arg, args[j]? = some arg → Bound a child (j+1) arg
  slots : seen = (args.filterMap (site a)).reverse
  separate : seen.Pairwise Compatible

private theorem add {a base b c : Frame} {args : List Arg} {arg : Arg} {seen next : List Site}
    (h : Filled a base b args args.length seen)
    (layout : Layout base c (args.length+1))
    (preserved : ∀ j, j ≤ args.length → c.env j = b.env j ∧
      (j ∈ c.vacant ↔ j ∈ b.vacant) ∧ (j ∈ c.vars ↔ j ∈ b.vars))
    (col : Bound a c (args.length+1) arg)
    (update : next = (site a arg).toList ++ seen)
    (disjoint : ∀ u ∈ (site a arg).toList, ∀ v ∈ seen, Compatible u v) :
    Filled a base c (args ++ [arg]) (args.length+1) next := by
  refine ⟨layout,?_,?_,?_⟩
  · intro j y atJ
    by_cases lt : j < args.length
    · rw [List.getElem?_append_left lt] at atJ
      obtain ⟨env,vac,vals⟩ := preserved (j+1) lt
      simpa only [Bound,env,vac,vals] using h.argsOk j y atJ
    · rw [List.getElem?_append_right (by omega)] at atJ
      have eq := (List.getElem?_eq_some_iff.mp atJ).choose
      simp only [List.length_cons,List.length_nil] at eq
      have : j = args.length := by omega
      subst j
      simp at atJ
      subst y
      exact col
  · simp [update,h.slots,List.filterMap_cons]; cases site a arg <;> rfl
  · rw [update,List.pairwise_append]
    exact ⟨by cases site a arg <;> simp,h.separate,disjoint⟩

private theorem fill {a base : Frame} {args pre : List Arg} {p r : State}
    {step : Arg → State → Check (ForInStep State)} {stop : Nat}
    (ok : forIn args p step = .ok r)
    (fit : pre.length + args.length = stop) (stream : p.2.2.2 = [pre.length:stop])
    (filled : Filled a base p.2.1 pre pre.length p.2.2.1)
    (each : ∀ (arg : Arg) (xs : List Arg) (p : State) tail,
      Std.Stream.next? p.2.2.2 = some (xs.length,tail) →
      Filled a base p.2.1 xs xs.length p.2.2.1 →
      ∀ t, step arg p = .ok t → ∃ q, t = .yield q ∧ q.2.2.2 = tail ∧
        Filled a base q.2.1 (xs ++ [arg]) (xs.length+1) q.2.2.1) :
    Filled a base r.2.1 (pre ++ args) stop r.2.2.1 := by
  induction args generalizing pre p with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    simpa [← fit] using filled
  | cons arg args ih =>
    simp only [List.length_cons] at fit
    have next : Std.Stream.next? p.2.2.2 = some (pre.length,[pre.length+1:stop]) := by
      rw [stream]
      change (if pre.length < stop then _ else _) = _
      rw [ite_eq_left (by omega)]
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := Physical.bind_ok ok
    obtain ⟨q,rfl,tail,h⟩ := each arg pre p _ next filled t one
    simpa using ih (pre := pre ++ [arg]) (p := q) rest (by simp; omega)
      (by simpa using tail) (by simpa using h)


variable {a base b : Frame} {xs : List Arg} {seen : List Site} {m : Passing} {x s : Nat}

private theorem scalar (v : Value) (h : Filled a base b xs xs.length seen) (plain : ¬m.heap) :
    Filled a base {b with vars := b.vars.insert (xs.length+1) v}
      (xs ++ [(m,x)]) (xs.length+1) seen := by
  apply add h
  · exact ⟨h.heap,h.trees,h.pending,h.exec,h.released,h.width,
      fun i hi => h.outside i (by omega),h.root,h.placeholders⟩
  · intro j hj
    simp [show xs.length+1 ≠ j by omega]
  · simpa [Bound,plain] using h.outside (xs.length+1) (by omega)
  · simp [site,plain]
  · simp [site,plain]

private theorem inactive (h : Filled a base b xs xs.length seen)
    (heap : m.heap) (vac : a.vacant.contains x) :
    Filled a base {b with vacant := (xs.length+1)::b.vacant}
      (xs ++ [(m,x)]) (xs.length+1) seen := by
  have vac : x ∈ a.vacant := by simpa using vac
  apply add h
  · refine ⟨h.heap,h.trees,h.pending,h.exec,h.released,h.width,?_,h.root,?_⟩
    · intro i hi
      simp [h.outside i (by omega),show i ≠ xs.length+1 by omega]
    · refine ⟨by simp [h.placeholders.1],?_⟩
      intro k mem
      have fresh := (h.outside (xs.length+1) (by omega)).2
      rcases List.mem_cons.mp mem with rfl | rest
      · simp [List.count_eq_zero_of_not_mem fresh]
      have ne : xs.length+1 ≠ k := by rintro rfl; contradiction
      simp [ne,h.placeholders.2 k rest]
  · intro j hj
    simp [show j ≠ xs.length+1 by omega]
  · simp [Bound,heap,vac,(h.outside (xs.length+1) (by omega)).1]
  · simp [site,vac]
  · simp [site,vac]

private theorem active (h : Filled a base b xs xs.length seen)
    (heap : m.heap) (vac : ¬a.vacant.contains x) (src : a.env x = some s)
    (safe : ¬seen.any (fun v => v.1 == s && (v.2.exclusive || m.exclusive))) :
    Filled a base {b with env := put b.env (xs.length+1) (some s)}
      (xs ++ [(m,x)]) (xs.length+1) ((s,m)::seen) := by
  have vac : x ∉ a.vacant := by simpa using vac
  apply add h
  · refine ⟨h.heap,h.trees,h.pending,h.exec,h.released,h.width,?_,?_,h.placeholders⟩
    · intro i hi
      simp [put,h.outside i (by omega),show i ≠ xs.length+1 by omega]
    · simp [put,h.root]
  · intro j hj
    simp [put,show j ≠ xs.length+1 by omega]
  · simp [Bound,heap,vac,src,put,(h.outside (xs.length+1) (by omega)).2]
  · simp [site,heap,vac,src]
  · simp [site,heap,vac,src,Compatible]
    intro t mode mem equal
    have hin := List.any_eq_false.mp (Bool.eq_false_iff.mpr safe) (t,mode) mem
    simp [equal] at hin
    exact hin.symm

end Input

open Input

/-- 参数位置、冲突与堆的来源都由同一次 enter 决定。 -/
structure MixedInputs (a b : Frame) (args : List Arg) (cross : Bool) : Prop where
  separation : ((args.filterMap (site a)).reverse).Pairwise Compatible
  binding : ∀ j arg, args[j]? = some arg → Bound a b (j+1) arg
  heap : b.heap = if cross then a.heap else {}
  trees : b.trees = if cross then a.trees else {}
  pending : b.pending = if cross then a.pending else []
  exec : b.exec = a.exec
  released : b.released = {}
  width : b.width = if cross then max a.width (args.length+1) else 0
  outside : ∀ k, args.length < k → b.env k = none ∧ k ∉ b.vacant
  root : b.env 0 = if cross then some 0 else none
  placeholders : Placeholders b

theorem enter_mixed {a caller child : Frame} {args : List Arg} {cross : Bool}
    (ok : enter a args cross = .ok (caller,child)) :
    caller = {a with stack := caller.stack} ∧ MixedInputs a child args cross := by
  unfold enter at ok
  obtain ⟨⟨vs,rest⟩,pop,more⟩ := Physical.bind_ok ok
  have same := Physical.popArgs_shape pop
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨r,fold,eq⟩ := Physical.bind_ok more
    cases eq
    have h := Input.fill (a := a) (pre := []) (stop := args.length) fold
      (by simp) rfl (base := _) ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [Owner.empty,put] <;> omega,rfl,by simp [Placeholders]⟩,
        by simp,rfl,by simp⟩ (by
      rintro ⟨m,x⟩ xs p tail next hp t hit
      dsimp only at hit
      simp only [next] at hit
      clear more fold ok
      repeat' first | contradiction | split at hit
      all_goals
        cases hit
        refine ⟨_,rfl,rfl,?_⟩
        first
        | exact Input.inactive hp (by assumption) (by assumption)
        | exact Input.active hp (by assumption) (by assumption) (by assumption) (by assumption)
        | exact Input.scalar _ hp (by assumption))
    exact ⟨same,h.slots ▸ h.separate,h.argsOk,h.heap,h.trees,h.pending,h.exec,h.released,h.width,
      h.outside,h.root,h.placeholders⟩

namespace MixedInputs
variable {a b : Frame} {args : List Arg} {cross : Bool}

/-- 任意长度的调用都适用。两处使用同一实际槽，两个位置都只能是共享读。 -/
theorem alias {i j : Nat} {u v : Arg} {s : Nat}
    (h : MixedInputs a b args cross) (order : i < j)
    (left : args[i]? = some u) (right : args[j]? = some v)
    (one : b.env (i+1) = some s) (two : b.env (j+1) = some s) :
    u.1 = .shared ∧ v.1 = .shared := by
  have visible {k z} (hit : args[k]? = some z) (live : b.env (k+1) = some s) :
      site a z = some (s,z.1) ∧ z.1.heap := by
    have hv := h.binding k z hit
    unfold Bound at hv
    split at hv
    · rename_i heap
      split at hv
      · rw [hv.1] at live; contradiction
      rename_i vac
      obtain ⟨t,origin,real,_⟩ := hv
      rw [real] at live
      cases live
      simp [site,origin,heap,show z.2 ∉ a.vacant by simpa using vac]
    · rw [hv.1] at live; contradiction
  obtain ⟨l,lh⟩ := visible left one
  obtain ⟨r,rh⟩ := visible right two
  have pair : args.Pairwise (fun x y => ∀ u, site a x = some u → ∀ v, site a y = some v → Compatible v u) := by
    simpa only [List.pairwise_reverse,List.pairwise_filterMap] using h.separation
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨gt,eq'⟩ := List.getElem?_eq_some_iff.mp right
  have both := List.pairwise_iff_getElem.mp pair i j lt gt order
  rw [eq,eq'] at both
  have safe := both (s,u.1) l (s,v.1) r rfl
  have only (m : Passing) (heap : m.heap) (clear : m.exclusive = false) : m = .shared := by
    cases m <;> first | rfl | contradiction
  exact ⟨only _ lh safe.2,only _ rh safe.1⟩

theorem within (h : MixedInputs a b args cross) (bound : Within a)
    (service : args.any (·.1.heap) → cross) : Within b := by
  cases cross
  · refine ⟨?_,?_,?_⟩
    · intro i _
      cases i with
      | zero => exact h.root
      | succ j =>
        cases hit : args[j]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hit
          exact (h.outside _ (by omega)).1
        | some arg =>
          have mode : ¬arg.1.heap :=
            fun heap => Bool.noConfusion (service (List.any_eq_true.mpr
              ⟨arg,List.mem_of_getElem? hit,heap⟩))
          have got := h.binding j arg hit
          rw [Bound,ite_eq_right mode] at got
          exact got.1
    · intro i _; rw [h.heap]; rfl
    · intro i _; rw [h.heap]; rfl
  · constructor <;> intro i wide <;> rw [h.width] at wide <;> simp only [↓reduceIte] at wide
    · exact (h.outside i (by omega)).1
    · rw [h.heap]; exact bound.data i (by omega)
    · rw [h.heap]; exact bound.epochs i (by omega)

end MixedInputs
end Accord.Run
