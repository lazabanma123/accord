import Accord.Interpreter.Runtime

/-! 对照资源投影与实际执行器的整槽创建。证明从进入 memory 开始，
    不假设调用者和当前帧共享同一个名字表。 -/

namespace Accord.Run
open SHITalgebra

private theorem scan (f : Frame) (xs : List Nat) :
    (forIn (m := Id) xs (none, ()) fun i _ =>
      if f.heap.data i = none then pure (ForInStep.done (some i, ()))
      else pure (ForInStep.yield (none, ()))).run.fst =
    xs.find? (fun i => (f.heap.data i).isNone) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : f.heap.data i <;> simp [h,ih]

theorem freeSlot_eq (f : Frame) :
    freeSlot f = ((List.range f.width).find? fun i => (f.heap.data i).isNone).getD f.width := by
  simp [freeSlot,List.range_eq_range',scan]
  cases (List.range' 0 f.width).find? (fun i => (f.heap.data i).isNone) <;> rfl

theorem first_free (f : Frame) (bound : f.heap.data f.width = none) :
    f.heap.data (freeSlot f) = none ∧ freeSlot f ≤ f.width ∧
      ∀ i, i < freeSlot f → (f.heap.data i).isSome := by
  rw [freeSlot_eq]
  cases hit : (List.range f.width).find? (fun i => (f.heap.data i).isNone) with
  | none =>
    refine ⟨bound,Nat.le_refl _,fun i lt => ?_⟩
    simpa [Option.isSome_iff_ne_none] using List.find?_eq_none.mp hit i (List.mem_range.mpr lt)
  | some s =>
    obtain ⟨empty,i,lt,eq,full⟩ := List.find?_eq_some_iff_getElem.mp hit
    simp at lt eq
    subst s
    exact ⟨by simpa using empty, Nat.le_of_lt lt,fun j hj => by simpa using full j hj⟩

-- 快照只复制 [0,width) 内的绑定、值和世代。宽度以外必须与初始状态一致。
structure Within (f : Frame) : Prop where
  names : ∀ i, f.width ≤ i → f.env i = none
  data : ∀ i, f.width ≤ i → f.heap.data i = none
  epochs : ∀ i, f.width ≤ i → f.heap.epoch i = 0

theorem compact_eq {f : Frame} (h : Within f) : compact f = {f with changes := 0} := by
  have env : (compact f).env = f.env := by
    funext i
    simp [compact,Array.getElem?_range]
    split
    · rfl
    · exact (h.names i (by omega)).symm
  have data : (compact f).heap.data = f.heap.data := by
    funext i
    simp [compact,Array.getElem?_range]
    split
    · rfl
    · exact (h.data i (by omega)).symm
  have epochs : (compact f).heap.epoch = f.heap.epoch := by
    funext i
    simp [compact,Array.getElem?_range]
    split
    · rfl
    · exact (h.epochs i (by omega)).symm
  change {f with
    env := (compact f).env,
    heap := {f.heap with data := (compact f).heap.data,epoch := (compact f).heap.epoch},
    changes := 0} = _
  rw [env,data,epochs]

private def installed (f : Frame) (x s : Nat) (n : Int) (vs : List Value) (label : String) : Frame :=
  {f with
    env := put f.env x (some s)
    heap := {f.heap with data := put f.heap.data s (some (encode n))}
    width := max f.width (max x s + 1)
    stack := vs
    exec.remaining := if x = 0 then f.exec.remaining else f.exec.remaining.map (· - 1)
    exec.events := f.exec.events.map (·.push (if x = 0 then "C heap" else s!"C {label} = {decode (encode n)}"))
    changes := f.changes + 1}

private theorem installed_within {f : Frame} (h : Within f) (x s n vs label) :
    Within (installed f x s n vs label) := by
  constructor <;> intro i hi <;> simp only [installed] at hi ⊢
  · simp [put,show i ≠ x by omega,h.names i (by omega)]
  · simp [put,show i ≠ s by omega,h.data i (by omega)]
  · exact h.epochs i (by omega)

private theorem create_eq {f : Frame} {x s : Nat} {n : Int} {vs : List Value} (label : String)
    (stk : f.stack = .scalar n :: vs) (vac : x ∉ f.vacant)
    (unbound : f.env x = none) (empty : f.heap.data s = none) (ne : x ≠ 0)
    (room : f.exec.remaining ≠ some 0) :
    memory f (.create x s 0) label = .ok
      (if 127 ≤ f.changes then compact (installed f x s n vs label)
       else installed f x s n vs label) := by
  simp [memory,popInt,pop,stk,vac,unbound,empty,ne,room,Owner.evalWith,Owner.lower,
    Owner.resolve,execute,Heap.step,installed]
  rfl

theorem create_oom {f : Frame} {x s : Nat} {n : Int} {vs : List Value} (label : String)
    (stk : f.stack = .scalar n :: vs) (vac : x ∉ f.vacant)
    (ne : x ≠ 0) (oom : f.exec.remaining = some 0) :
    memory f (.create x s 0) label = .error s!"OOM: {label} 分配失败" := by
  simp [memory,popInt,pop,stk,vac,ne,oom]
  rfl

theorem fixed_busy {f : Frame} {x s : Nat} {n : Int} {vs : List Value} (label : String)
    (stk : f.stack = .scalar n :: vs) (vac : x ∉ f.vacant) (unbound : f.env x = none)
    (busy : (f.heap.data s).isSome) (ne : x ≠ 0) (room : f.exec.remaining ≠ some 0) :
    (memory f (.create x s 0) label).toOption = none := by
  simp [memory,popInt,pop,stk,vac,unbound,busy,ne,room,Owner.evalWith,Owner.lower,
    Owner.resolve,execute,Heap.step]
  rfl

-- 只比较当前帧的责任。共享的堆可以还有调用者持有、当前帧看不到的活槽。
structure Matches (f : Frame) (p : E.State) : Prop extends Within f where
  namesAgree : ∀ i, Projection.domain p i = ((f.env i).isSome || f.vacant.contains i)
  vacantUnique : f.vacant.Nodup
  vacantOnly : ∀ i, i ∈ f.vacant → f.env i = none
  valid : ∀ i s, f.env i = some s → (f.heap.data s).isSome
  unique : ∀ i j s, f.env i = some s → f.env j = some s → i = j

private theorem Matches.reset {f : Frame} {p : E.State} (h : Matches f p) :
    Matches {f with changes := 0} p :=
  ⟨⟨h.names,h.data,h.epochs⟩,h.namesAgree,h.vacantUnique,h.vacantOnly,h.valid,h.unique⟩

theorem matches_start (e : Execution) :
    Matches {exec := e} Owner.Frame.start := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,.nil,fun _ _ => rfl,?_,?_⟩
  · intro _ _ h; cases h
  · intro _ _ _ h; cases h

theorem create_names {p q : E.State} {x hint : Nat}
    (step : p.advance [.create x hint 0] = some q) :
    p.env x = none ∧ q.env = put p.env x (some hint) := by
  have ev := Owner.Frame.advance_iff.mp step
  unfold Owner.evalWith at ev
  obtain ⟨⟨_,_⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases hx : p.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
  exact ⟨rfl,lo.1.symm⟩

private theorem installed_matches {f : Frame} {p q : E.State} {x s hint : Nat}
    (rel : Matches f p) (vac : x ∉ f.vacant) (empty : f.heap.data s = none)
    (after : q.env = put p.env x (some hint)) (n vs label) :
    Matches (installed f x s n vs label) q := by
  refine ⟨installed_within rel.toWithin _ _ _ _ _,?_,rel.vacantUnique,?_,?_,?_⟩
  · intro i
    by_cases eq : i = x
    · simp [Projection.domain,after,installed,put,eq]
    · simpa [Projection.domain,after,installed,put,eq] using rel.namesAgree i
  · intro i mem
    have ne : i ≠ x := by rintro rfl; contradiction
    simp [installed,put,ne,rel.vacantOnly i mem]
  · intro i t hi
    by_cases eq : t = s
    · simp [installed,put,eq]
    · by_cases same : i = x
      · simp [installed,put,same,Ne.symm eq] at hi
      · simp [installed,put,same] at hi
        simpa [installed,put,eq] using rel.valid i t hi
  · intro i j t hi hj
    have old (k) (hit : f.env k = some s) : False := by
      have live := rel.valid k s hit
      simp [empty] at live
    by_cases a : i = x <;> by_cases b : j = x <;> simp [installed,put,a,b] at hi hj
    · exact a.trans b.symm
    · subst t; exact (old _ hj).elim
    · subst t; exact (old _ hi).elim
    · exact rel.unique _ _ _ hi hj

-- 对应 executeCode 的 fresh 分支进入 memory 的时刻。投影初值为 0，
-- 实际初值来自值栈。使用同一创建动作的 acquire 也可复用该结论。
theorem fresh {f : Frame} {p q : E.State} {x hint : Nat} {n : Int} {vs : List Value}
    (label : String) (rel : Matches f p) (step : p.advance [.create x hint 0] = some q)
    (ne : x ≠ 0) (stk : f.stack = .scalar n :: vs) (room : f.exec.remaining ≠ some 0) :
    ∃ out, memory f (.create x (freeSlot f) 0) label = .ok out ∧ Matches out q ∧
      out.env = put f.env x (some (freeSlot f)) ∧
      out.heap = {f.heap with data := put f.heap.data (freeSlot f) (some (encode n))} ∧
      out.exec.remaining = f.exec.remaining.map (· - 1) ∧ out.stack = vs ∧
      out.released = f.released := by
  obtain ⟨before,after⟩ := create_names step
  have absent := rel.namesAgree x
  simp [Projection.domain,before] at absent
  have empty := (first_free f (rel.data _ (Nat.le_refl _))).1
  have next := installed_matches rel absent.2 empty after n vs label
  rw [create_eq label stk absent.2 absent.1 empty ne room, compact_eq next.toWithin]
  split
  · exact ⟨_,rfl,next.reset,rfl,rfl,by simp [installed,ne],rfl,rfl⟩
  · exact ⟨_,rfl,next,rfl,rfl,by simp [installed,ne],rfl,rfl⟩

-- 本地默认堆用固定的 0 号槽启动，不占对象配额。跨调用的根端口另行交接。
theorem local_root (e : Execution) (vs : List Value) {q : E.State}
    (step : Owner.Frame.start.advance [.create 0 0 0] = some q) :
    ∃ out, memory {exec := e, stack := .scalar 0 :: vs} (.create 0 0 0) "heap" = .ok out ∧
      Matches out q ∧ out.exec.remaining = e.remaining ∧ out.stack = vs ∧
      out.env 0 = some 0 ∧ out.heap.data 0 = some 0 := by
  let start : Frame := {exec := e}
  let out := installed start 0 0 0 vs "heap"
  have ready := installed_matches (s := 0) (matches_start e) (by simp) (by rfl)
    (create_names step).2 0 vs "heap"
  exact ⟨out,rfl,ready,rfl,rfl,rfl,rfl⟩

end Accord.Run
