import SHITalgebra.Derived.Storage.ArenaLoop

/-! 无世代的执行对照。别名只记槽号，释放时不遍历别名。仅对已通过检查的
程序使用。这里的槽读写是抽象操作，不模拟机器指令或具体指针布局。 -/
namespace SHITalgebra.Untagged

structure State where
  data : Slot → Nat := fun _ => 0
  refs : Alias → Slot := fun _ => 0
  acc : Nat := 0

def strip (h : Heap) : State where
  data s := (h.data s).getD 0
  refs a := ((h.refs a).map Prod.fst).getD 0
  acc := h.acc

def address (a : State) : Place → Slot
  | .slot s => s
  | .ref p => a.refs p

def step (a : State) : Op → State
  | .create s n => {a with data := put a.data s n}
  | .use src act =>
    let s := address a src
    match act with
    | .bind p => {a with refs := put a.refs p s}
    | .read => {a with acc := a.data s}
    | .write n => {a with data := put a.data s n}
    | .free => {a with data := put a.data s 0}

variable {h k : Heap} {ops : List Op}

private theorem address_eq {p : Place} {s : Slot} (found : h.lookup p = some s) :
    address (strip h) p = s := by
  cases p with
  | slot => exact Option.some.inj found
  | ref x =>
    obtain ⟨⟨r, g⟩, bound, valid⟩ := Option.bind_eq_some_iff.mp found
    dsimp only at valid
    split at valid
    · cases valid; simp [address, strip, bound]
    · contradiction

private theorem map_put {α β : Type} (f : Nat → α) (g : α → β) (x : Nat) (v : α) :
    (fun z => g (put f x v z)) = put (fun z => g (f z)) x (g v) := by
  funext z
  by_cases eq : z = x <;> simp [put, eq]

-- 单向模拟。未经检查的悬空别名在这里可能直接命中新槽。
theorem step_eq {op : Op} (ran : h.step op = some k) :
    step (strip h) op = strip k := by
  cases op with
  | create s n =>
    simp only [Heap.step] at ran
    split at ran
    · contradiction
    · cases ran
      simp only [step, strip]
      exact congrArg (fun data => State.mk data _ _) (map_put h.data (fun v => v.getD 0) s (some n)).symm
  | use p act =>
    obtain ⟨s, found, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v, live, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    simp only [step, address_eq found]
    cases act with
    | read => simp [Heap.applyAt, strip, live]
    | bind dst =>
      simp only [Heap.applyAt, strip]
      exact congrArg (fun refs => State.mk _ refs _)
        (map_put h.refs (fun r => (r.map Prod.fst).getD 0) dst (some (s, h.epoch s))).symm
    | write n =>
      simp only [Heap.applyAt, strip]
      exact congrArg (fun data => State.mk data _ _) (map_put h.data (fun v => v.getD 0) s (some n)).symm
    | free =>
      simp only [Heap.applyAt, strip]
      exact congrArg (fun data => State.mk data _ _) (map_put h.data (fun v => v.getD 0) s none).symm

theorem run_eq (ran : execute Heap.step h ops = some k) :
    ops.foldl step (strip h) = strip k := by
  induction ops generalizing h with
  | nil => cases ran; rfl
  | cons op rest ih =>
    obtain ⟨_, first, later⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.foldl_cons, step_eq first]
    exact ih later

-- 实际重复同一段代码，不需要把 n 传给静态检查器或重新生成代码。
def iterate (body : List Op) (a : State) : Nat → State
  | 0 => a
  | n + 1 => iterate body (body.foldl step a) n

open Arena.Loop

theorem iterate_eq (body : List Op) (a : State) (n : Nat) :
    iterate body a n = (rounds body n).foldl step a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [iterate, ih, rounds, List.replicate_succ]

variable {c : Arena.Config} {es : List Arena.Event}

theorem loop_sound (pass : checkRound c es = some ops) (n : Nat) :
    ∃ k, SHITalgebra.run (rounds ops n) = some k ∧ project k = ({} : Table) ∧
      NoFuture k ∧ iterate ops {} n = strip k := by
  obtain ⟨_, _, ran, _, shape, code⟩ :=
    repeat_sound pass (Arena.start_ok c) rfl n
  obtain ⟨last, done, proj, wf⟩ := Arena.erase_sound (h := {})
    (by intro a s g found; cases found) rfl (Arena.start_ok c) ran
  rw [code] at done
  have empty := (Prod.mk.inj (Prod.mk.inj shape).2).2
  exact ⟨last, done, proj.trans empty, wf, (iterate_eq ops {} n).trans (run_eq done)⟩

theorem prefix_eq (pass : checkRound c es = some ops) (n : Nat)
    {part : List Op} (pre : part <+: rounds ops n) :
    ∃ k, SHITalgebra.run part = some k ∧ part.foldl step {} = strip k := by
  obtain ⟨_, ran, _⟩ := loop_sound pass n
  obtain ⟨rest, eq⟩ := pre
  unfold SHITalgebra.run at ran
  rw [← eq, execute_append] at ran
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨_, first, run_eq first⟩

end SHITalgebra.Untagged
