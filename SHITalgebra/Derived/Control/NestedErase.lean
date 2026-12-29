import SHITalgebra.Core.Control.Nested
import SHITalgebra.Derived.Control.LoopErase

/-! 固定每层的槽位片段和出口。生成时遍历计划，观察时才提供各层的轮次。 -/
namespace SHITalgebra.Owner.NestedErase
open Nested (Schedule)
open LoopErase (Edge jump)

inductive Plan where
  | leading (ops : List Op) (rest : Plan)
  | leaf (edge : Edge)
  | loop (entry : List Op) (yes no rest : Plan)
  deriving Repr

structure Program where
  body : Plan
  result : Slot
  deriving Repr

def erase (e : Env) : Nested.Plan → Option Plan
  | .leading xs rest => do
    let (mid, ops) ← lower e xs
    return .leading ops (← erase mid rest)
  | .leaf a => do
    let (_, ops) ← lower e a.code
    return .leaf ⟨ops, jump a.dest⟩
  | .loop entry arms rest => do
    let (head, ops) ← lower e entry
    return .loop ops (← erase head (arms true)) (← erase head (arms false)) (← erase head rest)

def build (p : Nested.Program) : Option Program := do
  let (out, q) ← Nested.check Frame.start p
  let s ← out.env p.ret
  return ⟨← erase empty q, s⟩

def prepend (ops : List Op) (a : Edge) : Edge := ⟨ops ++ a.ops, a.dest⟩

def rounds (arm : Bool → List Schedule → Edge) : Schedule → Edge
  | .done => ⟨[], .stop⟩
  | .round b children more =>
    let a := arm b children
    match a.dest with
    | .again => prepend a.ops (rounds arm more)
    | .stop | .caller => a

def trace : Plan → List Schedule → Edge
  | .leading ops rest, ss => prepend ops (trace rest ss)
  | .leaf a, _ => a
  | .loop entry yes no rest, ss =>
    let a := rounds (fun b => if b then trace yes else trace no) (ss.headD .done)
    match a.dest with
    | .caller => prepend entry a
    | _ => prepend (entry ++ a.ops) (trace rest (ss.drop 1))

variable {start mid h k : Frame []} {a : Target.Arm} {u : Edge}

private def Related (start h k : Frame []) (a : Target.Arm) (u : Edge) : Prop :=
  u.dest = jump a.dest ∧ lower start.env a.code = some ((a.dest.select h k).env, u.ops)

private theorem chain {xs : List Instr} {ops : List Op}
    (first : lower start.env xs = some (mid.env, ops)) (last : Related mid h k a u) :
    Related start h k (Nested.prepend xs a) (prepend ops u) := by
  simp [Related, Nested.prepend, prepend, lower_append, first, last.1, last.2]

private theorem rounds_related {arm : Bool → List Schedule → Target.Arm}
    {arm' : Bool → List Schedule → Edge}
    (each : ∀ b ss, Related h h k (arm b ss) (arm' b ss)) (s : Schedule) :
    Related h h k (Nested.rounds arm s) (rounds arm' s) := by
  cases s with
  | done => exact ⟨rfl, rfl⟩
  | round b children more =>
    have one := each b children
    have ih := rounds_related each more
    have lo := one.2
    rw [Nested.rounds, rounds]
    cases d : (arm b children).dest <;> rw [d] at lo <;> simp only [one.1, d, jump]
    · exact chain lo ih
    · exact one
    · exact one

-- 子循环停下后从其判断点接续。直接返回时，父层后段不在轨迹中。
private theorem resume {xs : List Instr} {ops : List Op} {b : Target.Arm} {v : Edge}
    (first : lower start.env xs = some (mid.env, ops))
    (child : Related mid mid k a u) (post : Related mid h k b v) :
    Related start h k
      (match a.dest with
       | .caller _ => Nested.prepend xs a
       | _ => Nested.prepend (xs ++ a.code) b)
      (match u.dest with
       | .caller => prepend ops u
       | _ => prepend (ops ++ u.ops) v) := by
  have lo := child.2
  cases d : a.dest <;> rw [d] at lo <;> simp only [child.1, d, jump]
  · exact chain (by simp [lower_append, first, lo, Target.Dest.select]) post
  · exact chain (by simp [lower_append, first, lo, Target.Dest.select]) post
  · exact chain first ⟨child.1, by rw [d]; exact lo⟩

private theorem compile {q : Nested.Plan} (ok : Nested.Checked k start h q) :
    ∃ t, erase start.env q = some t ∧
      ∀ ss, Related start h k (Nested.run q ss) (trace t ss) := by
  induction ok with
  | @leaf _ _ a pass =>
    obtain ⟨ops, lo⟩ := Target.lower_of_advance pass
    exact ⟨.leaf ⟨ops, jump a.dest⟩, by simp [erase, lo], fun _ => ⟨rfl, lo⟩⟩
  | leading pass _ ih =>
    obtain ⟨ops, lo⟩ := Target.lower_of_advance pass
    obtain ⟨t, gen, rel⟩ := ih
    exact ⟨.leading ops t, by simp [erase, lo, gen], fun ss => chain lo (rel ss)⟩
  | @loop _ inner _ _ arms _ pass _ _ each post =>
    obtain ⟨ops, lo⟩ := Target.lower_of_advance pass
    obtain ⟨yes, y, left⟩ := each true
    obtain ⟨no, n, right⟩ := each false
    obtain ⟨rest, r, after⟩ := post
    refine ⟨.loop ops yes no rest, by simp [erase, lo, y, n, r], fun ss => ?_⟩
    have arm (b : Bool) (cs : List Schedule) :
        Related inner inner k (Nested.run (arms b) cs) ((if b then trace yes else trace no) cs) := by
      cases b
      · exact right cs
      · exact left cs
    exact resume lo (rounds_related (arm' := fun b => if b then trace yes else trace no)
      (arm := fun b => Nested.run (arms b)) arm (ss.headD .done)) (after (ss.drop 1))

variable {p : Nested.Program} {t : Program}

-- 入口可以带有调用者的活槽。所有有限调度复用同一份计划。
theorem from_checked {f out : Frame []} {q : Nested.Plan}
    (pass : Nested.check f p = some (out, q)) :
    ∃ body, erase f.env q = some body ∧ ∀ s : Schedule,
      (trace body [s]).dest = jump (Nested.run q [s]).dest ∧
      lower f.env (Nested.run q [s]).code = some (out.env, (trace body [s]).ops) := by
  obtain ⟨body, gen, rel⟩ := compile (Nested.checked pass)
  refine ⟨body, gen, fun s => ?_⟩
  obtain ⟨d, lo⟩ := rel [s]
  have sameOut : (Nested.run q [s]).dest.select out out = out := by
    cases (Nested.run q [s]).dest <;> rfl
  rw [sameOut] at lo
  exact ⟨d, lo⟩

theorem accepted (p : Nested.Program) :
    (build p).isSome = (Nested.check Frame.start p).isSome := by
  cases pass : Nested.check Frame.start p with
  | none => simp [build, pass]
  | some pair =>
    obtain ⟨out, q⟩ := pair
    obtain ⟨s, bound, _⟩ := Nested.only_result pass
    obtain ⟨body, gen, _⟩ := from_checked pass
    change erase empty q = some body at gen
    simp [build, pass, bound, gen]

theorem equivalent (built : build p = some t) (s : Schedule) :
    ∃ out q, Nested.check Frame.start p = some (out, q) ∧ out.env p.ret = some t.result ∧
      (trace t.body [s]).dest = jump (Nested.run q [s]).dest ∧
      lower empty (Nested.run q [s]).code = some (out.env, (trace t.body [s]).ops) := by
  obtain ⟨⟨out, q⟩, pass, next⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨slot, bound, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨body, gen, eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  obtain ⟨_, same, rel⟩ := from_checked pass
  cases Option.some.inj (same.symm.trans gen)
  exact ⟨out, q, pass, bound, rel s⟩

-- 直接在堆上逐段执行，不拼接路径。子循环只把堆与去向交给上一层。
abbrev Step := Heap → Option (Heap × LoopErase.Jump)

def drive (arm : Bool → List Schedule → Step) : Schedule → Step
  | .done => fun heap => some (heap, .stop)
  | .round b children more => fun heap => do
    let (next, dest) ← arm b children heap
    match dest with
    | .again => drive arm more next
    | .stop | .caller => return (next, dest)

def exec : Plan → List Schedule → Step
  | .leading ops rest, ss => fun heap => do
    exec rest ss (← execute Heap.step heap ops)
  | .leaf a, _ => fun heap => do
    return (← execute Heap.step heap a.ops, a.dest)
  | .loop entry yes no rest, ss => fun heap => do
    let initial ← execute Heap.step heap entry
    let (next, dest) ← drive (fun b => if b then exec yes else exec no) (ss.headD .done) initial
    match dest with
    | .caller => return (next, .caller)
    | _ => exec rest (ss.drop 1) next

def replay (a : Edge) (heap : Heap) : Option (Heap × LoopErase.Jump) := do
  return (← execute Heap.step heap a.ops, a.dest)

private theorem replay_prepend (ops : List Op) (a : Edge) (heap : Heap) :
    replay (prepend ops a) heap = (execute Heap.step heap ops).bind (replay a) := by
  simp [replay, prepend, execute_append, Option.bind_assoc]
  rfl

private theorem drive_eq {arm : Bool → List Schedule → Edge} {step : Bool → List Schedule → Step}
    (each : ∀ b ss heap, step b ss heap = replay (arm b ss) heap) (s : Schedule) (heap : Heap) :
    drive step s heap = replay (rounds arm s) heap := by
  cases s with
  | done => rfl
  | round b children more =>
    have ih := drive_eq each more
    simp only [drive, each, rounds]
    cases d : (arm b children).dest <;> simp only [replay_prepend, ih]
    all_goals
      unfold replay
      cases e : execute Heap.step heap (arm b children).ops <;> simp [d]

theorem exec_eq (plan : Plan) (ss : List Schedule) (heap : Heap) :
    exec plan ss heap = replay (trace plan ss) heap := by
  induction plan generalizing ss heap with
  | leaf => rfl
  | leading ops rest ih => simp [exec, trace, replay_prepend, ih]
  | loop entry yes no rest left right post =>
    have each (b : Bool) (cs : List Schedule) (h : Heap) :
        (if b then exec yes else exec no) cs h = replay ((if b then trace yes else trace no) cs) h := by
      cases b
      · exact right cs h
      · exact left cs h
    have go := drive_eq (arm := fun b => if b then trace yes else trace no)
      (step := fun b => if b then exec yes else exec no) each (ss.headD .done)
    simp only [exec, trace, go]
    generalize rounds _ _ = a
    cases d : a.dest <;> simp only [replay_prepend, execute_append, Option.bind_assoc]
    all_goals
      cases first : execute Heap.step heap entry with
      | none => rfl
      | some mid =>
        cases second : execute Heap.step mid a.ops <;> simp [replay, second, d, post]

theorem sound (built : build p = some t) (s : Schedule) :
    (∀ op ∈ (trace t.body [s]).ops, MixedBorrow.CRWF op) ∧
    ∃ heap, exec t.body [s] {} = some (heap, .caller) ∧ NoFuture heap ∧
      ∀ r, (heap.data r).isSome = true ↔ r = t.result := by
  obtain ⟨out, q, pass, slot, d, lo⟩ := equivalent built s
  obtain ⟨_, returned⟩ := Nested.exits_to_caller pass s
  rw [returned] at d
  have typed := Frame.advance_iff.mp (Nested.path_checked pass s)
  have wf : NoFuture {} := by intro a r g found; cases found
  obtain ⟨heap, ran, proj, safe⟩ := (Owner.sound wf empty_ok typed).2
  change evalWith Heap.step empty {} _ = some (out.env, heap) at ran
  unfold evalWith at ran
  rw [lo] at ran
  obtain ⟨r, bound, _, only⟩ := Nested.only_result pass
  have same := Option.some.inj (bound.symm.trans slot)
  refine ⟨MixedBorrow.lower_crwf lo, heap, ?_, safe, fun z => ?_⟩
  · rw [exec_eq]
    cases e : execute Heap.step {} (trace t.body [s]).ops <;> simp [e] at ran
    simp [replay, e, ran, d, jump]
  · change (project heap).live z = true ↔ _
    rw [proj, only, same]

theorem prefix_safe (built : build p = some t) (s : Schedule)
    {part : List Op} (cut : part <+: (trace t.body [s]).ops) :
    ∃ heap, SHITalgebra.run part = some heap := by
  obtain ⟨_, _, ran, _⟩ := sound built s
  obtain ⟨tail, eq⟩ := cut
  rw [exec_eq, replay, ← eq, execute_append] at ran
  obtain ⟨_, before, _⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨heap, pass, _⟩ := Option.bind_eq_some_iff.mp before
  exact ⟨heap, pass⟩

end SHITalgebra.Owner.NestedErase
