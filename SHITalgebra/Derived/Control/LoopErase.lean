import SHITalgebra.Core.Control.Target
import SHITalgebra.Derived.Borrow.MixedBorrow

/-! 将已检查的 Target 二臂循环编成固定的槽位片段。选择序列仅驱动执行与证明，
不参与构建。回跳臂已包含下一次条件求值，跳出臂进入后段，返回臂直接交接。 -/
namespace SHITalgebra.Owner.LoopErase
open Target (Program)

inductive Jump where
  | again | stop | caller
  deriving Repr, DecidableEq

def jump : Target.Dest → Jump
  | .again => .again
  | .stop => .stop
  | .caller _ => .caller

structure Edge where
  ops : List Op
  dest : Jump
  deriving Repr

structure Plan where
  entry : List Op
  yes : Edge
  no : Edge
  after : List Op
  result : Slot
  deriving Repr

def Plan.arm (t : Plan) (b : Bool) := if b then t.yes else t.no

private def emit (p : Program) (env : Env) (b : Bool) : Option Edge := do
  let names ← Target.edge p env b
  let (_, ops) ← lower env names
  return ⟨ops, jump (p.arms b).dest⟩

def build (p : Program) : Option Plan := do
  let out ← Target.check Frame.start p
  let slot ← out.env p.ret
  let (base, entry) ← lower empty p.entry
  let yes ← emit p base true
  let no ← emit p base false
  let tail ← Target.finish p base
  let (_, last) ← lower base tail
  return ⟨entry, yes, no, last, slot⟩

-- 只用于观察指令顺序。空选择表示条件为假，stop 和 caller 丢弃不可达的选择。
def Plan.steps (t : Plan) : List Bool → List Op
  | [] => t.after
  | b :: bs =>
    let a := t.arm b
    a.ops ++ match a.dest with
      | .again => t.steps bs
      | .stop => t.after
      | .caller => []

def Plan.trace (t : Plan) (cs : List Bool) := t.entry ++ t.steps cs

variable {p : Program} {t : Plan} {head out : Frame []}

-- 仅证明使用。两条臂均在同一个入口环境解析，返回目标的源名字不进入 Plan。
private structure Match (p : Program) (t : Plan) (head out : Frame []) : Prop where
  checked : Target.check Frame.start p = some out
  slot : out.env p.ret = some t.result
  initial : Frame.start.advance p.entry = some head
  balanced : Target.Balanced p head out
  entry : lower empty p.entry = some (head.env, t.entry)
  final : ∃ tail, Target.finish p head.env = some tail ∧
    lower head.env tail = some (out.env, t.after)
  arm : ∀ b, (t.arm b).dest = jump (p.arms b).dest ∧
    ∃ xs, Target.edge p head.env b = some xs ∧
      lower head.env xs = some (((p.arms b).dest.select head out).env, (t.arm b).ops)

private theorem compiled (pass : Target.check Frame.start p = some out) :
    ∃ t head, build p = some t ∧ Match p t head out := by
  obtain ⟨head, tail, initial, last, post, balanced⟩ := Target.check_iff.mp pass
  obtain ⟨s, bound, _⟩ := Target.only_result pass
  obtain ⟨first, start⟩ := Target.lower_of_advance initial
  change lower empty p.entry = some (head.env, first) at start
  obtain ⟨after, finish⟩ := Target.lower_of_advance post
  have arm (b : Bool) :
      ∃ xs ops, Target.edge p head.env b = some xs ∧
        lower head.env xs = some (((p.arms b).dest.select head out).env, ops) := by
    obtain ⟨xs, gen, ran⟩ := Option.bind_eq_some_iff.mp (balanced b)
    obtain ⟨ops, lo⟩ := Target.lower_of_advance ran
    exact ⟨xs, ops, gen, lo⟩
  obtain ⟨ys, y, yes, ly⟩ := arm true
  obtain ⟨ns, n, no, ln⟩ := arm false
  refine ⟨⟨first, ⟨y, jump (p.arms true).dest⟩, ⟨n, jump (p.arms false).dest⟩, after, s⟩,
    head, ?_, pass, bound, initial, balanced, start, ⟨tail, last, finish⟩, ?_⟩
  · simp [build, emit, pass, bound, start, last, finish, yes, ly, no, ln]
  · intro b
    cases b
    · exact ⟨rfl, ns, no, ln⟩
    · exact ⟨rfl, ys, yes, ly⟩

theorem accepted (p : Program) :
    (build p).isSome = (Target.check Frame.start p).isSome := by
  cases pass : Target.check Frame.start p with
  | none => simp [build, pass]
  | some out =>
    obtain ⟨_, _, built, _⟩ := compiled pass
    rw [built]; rfl

private theorem matched (built : build p = some t) : ∃ head out, Match p t head out := by
  cases pass : Target.check Frame.start p with
  | none => simp [build, pass] at built
  | some out =>
    obtain ⟨_, head, eq, h⟩ := compiled pass
    cases Option.some.inj (eq.symm.trans built)
    exact ⟨head, out, h⟩

private theorem Match.steps (ok : Match p t head out) (cs : List Bool) :
    ∃ xs, Target.trace p head.env cs = some xs ∧
      lower head.env xs = some (out.env, t.steps cs) := by
  obtain ⟨tail, gen, finish⟩ := ok.final
  induction cs with
  | nil => exact ⟨tail, gen, finish⟩
  | cons b bs ih =>
    obtain ⟨dest, xs, edge, lo⟩ := ok.arm b
    cases d : (p.arms b).dest <;> rw [d] at dest lo
    · obtain ⟨ys, next, done⟩ := ih
      exact ⟨xs ++ ys, by simp [Target.trace, edge, d, next],
        by simp [lower_append, lo, Target.Dest.select, done, Plan.steps, dest, jump]⟩
    · exact ⟨xs ++ tail, by simp [Target.trace, edge, d, gen],
        by simp [lower_append, lo, Target.Dest.select, finish, Plan.steps, dest, jump]⟩
    · exact ⟨xs, Target.skips_after d bs |>.trans edge,
        by simpa [Plan.steps, dest, jump, Target.Dest.select] using lo⟩

-- 先生成固定片段再选路，与先沿原程序选择任意有限次再降到槽位完全相同。
theorem equivalent (built : build p = some t) (cs : List Bool) :
    ∃ out xs, Target.check Frame.start p = some out ∧ out.env p.ret = some t.result ∧
      Target.path Frame.start p cs = some xs ∧ lower empty xs = some (out.env, t.trace cs) := by
  obtain ⟨head, out, ok⟩ := matched built
  obtain ⟨xs, gen, lo⟩ := ok.steps cs
  exact ⟨out, p.entry ++ xs, ok.checked, ok.slot, by simp [Target.path, ok.initial, gen],
    by simp [Plan.trace, lower_append, ok.entry, lo]⟩

private theorem fragment {f g : Frame []} {xs : List Instr} {ops : List Op}
    (pass : f.advance xs = some g) (lo : lower f.env xs = some (g.env, ops)) :
    Fragment f.table ops g.table := by
  have ran := Frame.advance_iff.mp pass
  unfold evalWith at ran
  rw [lo] at ran
  cases h : execute Table.step f.table ops <;> simp [h] at ran
  exact h.trans (congrArg some ran)

-- 严格回边只要求投影相同。不同的回跳臂可任意交替，不要求堆载荷或世代相同。
theorem invariant (built : build p = some t) :
    ∃ base, Fragment {} t.entry base ∧
      ∀ cs : List Bool, (∀ b ∈ cs, (t.arm b).dest = .again) →
        Fragment base (cs.flatMap fun b => (t.arm b).ops) base := by
  obtain ⟨head, out, ok⟩ := matched built
  refine ⟨head.table, fragment ok.initial ok.entry, ?_⟩
  intro cs loops
  induction cs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨dest, xs, edge, lo⟩ := ok.arm b
    have pass := ok.balanced b
    rw [edge] at pass
    change head.advance xs = some ((p.arms b).dest.select head out) at pass
    have again := loops b (by simp)
    rw [dest] at again
    cases d : (p.arms b).dest <;> rw [d] at again lo pass <;> try contradiction
    exact compose (fragment pass lo) (ih (fun c mem => loops c (List.mem_cons_of_mem b mem)))

-- 分段执行。每次只取一条已生成的臂，无需构造整条轨迹。
def Plan.drive (t : Plan) (h : Heap) : List Bool → Option Heap
  | [] => execute Heap.step h t.after
  | b :: bs => do
    let a := t.arm b
    let next ← execute Heap.step h a.ops
    match a.dest with
    | .again => t.drive next bs
    | .stop => execute Heap.step next t.after
    | .caller => return next

def Plan.run (t : Plan) (cs : List Bool) : Option Heap := do
  let h ← SHITalgebra.run t.entry
  t.drive h cs

private theorem drive_eq (t : Plan) (h : Heap) (cs : List Bool) :
    t.drive h cs = execute Heap.step h (t.steps cs) := by
  induction cs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    cases d : (t.arm b).dest <;> simp [Plan.drive, Plan.steps, d, execute_append, ih]

theorem run_eq (t : Plan) (cs : List Bool) :
    t.run cs = SHITalgebra.run (t.trace cs) := by
  simp [Plan.run, SHITalgebra.run, Plan.trace, execute_append, drive_eq]

theorem sound (built : build p = some t) (cs : List Bool) :
    (∀ op ∈ t.trace cs, MixedBorrow.CRWF op) ∧
    ∃ h, t.run cs = some h ∧ NoFuture h ∧
      ∀ r, (h.data r).isSome = true ↔ r = t.result := by
  obtain ⟨out, xs, checked, slot, path, lo⟩ := equivalent built cs
  obtain ⟨_, eq, pass⟩ := Target.path_checked checked cs
  cases Option.some.inj (eq.symm.trans path)
  have typed : Fragment (project {}) (t.trace cs) out.table := fragment pass lo
  obtain ⟨h, ran, proj, wf⟩ := fragment_sound (by intro a r g found; cases found) typed
  obtain ⟨s, bound, _, only⟩ := Target.only_result checked
  have same : s = t.result := Option.some.inj (bound.symm.trans slot)
  refine ⟨MixedBorrow.lower_crwf lo, h, by rw [run_eq]; exact ran, wf, fun r => ?_⟩
  change (project h).live r = true ↔ _
  rw [proj, only, same]

theorem prefix_safe (built : build p = some t) (cs : List Bool)
    {part : List Op} (cut : part <+: t.trace cs) : ∃ h, SHITalgebra.run part = some h := by
  obtain ⟨_, _, ran, _⟩ := sound built cs
  obtain ⟨tail, eq⟩ := cut
  rw [run_eq, SHITalgebra.run, ← eq, execute_append] at ran
  obtain ⟨h, before, _⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨h, before⟩

end SHITalgebra.Owner.LoopErase
