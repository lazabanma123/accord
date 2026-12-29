import SHITalgebra.Derived.Control.RecursiveErase

/-! 调用帧的生命周期投影。每个深度对应一个独立的帧槽，载荷为函数编号。
局部槽和参数槽仍由 RecursiveErase 管理。观察轨迹只用于证明和测试。 -/
namespace SHITalgebra.Owner.FrameLife
open RecursiveErase (Program State tick)

variable {n : Nat} {p : Program n} {a b : State n} {bit : Bool}

def live (d : Nat) : Table := {live := fun r => decide (r < d)}

def change (st : State n) : List Op :=
  match st.stack with
  | [] => []
  | f :: tail =>
    match f.code with
    | .call j _ => [.create (tail.length + 1) j.val]
    | .ret _ => [.use (.slot tail.length) .free]
    | _ => []

theorem enter (d id : Nat) : Fragment (live d) [.create d id] (live (d+1)) := by
  simp [Fragment, execute, Table.step, live]
  funext r
  by_cases eq : r = d
  · simp [put, eq]
  · simp [put, eq, show r < d + 1 ↔ r < d by omega]

theorem leave (d : Nat) : Fragment (live (d+1)) [.use (.slot d) .free] (live d) := by
  simp [Fragment, execute, Table.step, Table.lookup, Table.applyAt, live]
  funext r
  by_cases eq : r = d
  · simp [put, eq]
  · simp [put, eq, show r < d + 1 ↔ r < d by omega]

theorem step (ran : tick p bit a = some b) :
    Fragment (live a.stack.length) (change a) (live b.stack.length) := by
  obtain ⟨stack,arg⟩ := a
  cases stack with
  | nil => cases ran; rfl
  | cons f tail =>
    cases code : f.code <;> simp only [tick, code] at ran <;> simp only [change, code]
    case call j k => cases ran; exact enter (tail.length + 1) j.val
    case branch => cases ran; rfl
    case ret =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      exact leave tail.length
    all_goals
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      rfl

-- 只有原步骤成功才记下它的帧事件。返回步先执行局部清理，再记 F。
def follow (p : Program n) (st : State n) : List Bool → Option (State n × List Op)
  | [] => some (st, [])
  | bit :: bits => do
    let next ← tick p bit st
    let (last, ops) ← follow p next bits
    return (last, change st ++ ops)

def audit (p : Program n) (j : Fin n) (arg : Heap) (bits : List Bool) := do
  let (last, ops) ← follow p ⟨[{code := p[j]}],arg⟩ bits
  return (last, Op.create 0 j.val :: ops)

private theorem records (p : Program n) (a : State n) (bits : List Bool) :
    (follow p a bits).map Prod.fst = bits.foldlM (fun st bit => tick p bit st) a ∧
    ∀ b ops, follow p a bits = some (b,ops) →
      Fragment (live a.stack.length) ops (live b.stack.length) := by
  induction bits generalizing a with
  | nil =>
    refine ⟨rfl, fun b ops eq => ?_⟩
    cases eq
    rfl
  | cons bit bits ih =>
    cases ran : tick p bit a with
    | none => simp [follow, ran]
    | some next =>
      obtain ⟨same, typed⟩ := ih next
      cases rest : follow p next bits with
      | none => simp [follow, ran, ← same, rest]
      | some pair =>
        obtain ⟨last, ops⟩ := pair
        refine ⟨by simp [follow, ran, ← same, rest], fun b xs eq => ?_⟩
        simp [follow, ran, rest] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact compose (step ran) (typed _ _ rest)

variable {j : Fin n} {arg : Heap} {bits : List Bool} {ops : List Op}

theorem erase (p : Program n) (j : Fin n) (arg : Heap) (bits : List Bool) :
    (audit p j arg bits).map Prod.fst = RecursiveErase.run p j arg bits := by
  unfold RecursiveErase.run
  rw [← (records _ _ _).1]
  unfold audit
  cases follow p _ bits <;> simp

theorem footprint (ran : audit p j arg bits = some (b,ops)) :
    Fragment {} ops (live b.stack.length) := by
  obtain ⟨⟨last, events⟩, steps, eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  have init : Fragment {} [.create 0 j.val] (live 1) := enter 0 j.val
  exact compose init ((records _ _ _).2 _ _ steps)

theorem closed_iff (ran : audit p j arg bits = some (b,ops)) :
    Closed ops ↔ b.stack = [] := by
  have typed := footprint ran
  constructor
  · intro closed
    have eq := Option.some.inj (typed.symm.trans closed)
    have zero := congrArg (fun t : Table => t.live 0) eq
    simpa [live] using zero
  · intro done
    rw [done] at typed
    exact typed

-- 对每个有限前缀，都能用原有的槽位解释器回放帧的 C/F。
theorem sound {g : Recursion.Group n} {s gen : Nat} {input : RecursiveArg.Arg}
    (pass : RecursiveErase.build s g = some p) (held : RecursiveArg.Held input 0 s gen)
    (j : Fin n) (bits : List Bool) :
    ∃ last events heap, audit p j input.heap bits = some (last, events) ∧
      SHITalgebra.run events = some heap ∧ NoFuture heap ∧
      ∀ r, (heap.data r).isSome = true ↔ r < last.stack.length := by
  obtain ⟨_, last, _, ran, _⟩ := RecursiveErase.equivalent pass held j bits
  rw [← erase] at ran
  obtain ⟨⟨st, events⟩, steps, eq⟩ := Option.map_eq_some_iff.mp ran
  have ok : NoFuture {} := by intro a r g impossible; cases impossible
  obtain ⟨heap, ex, proj, safe⟩ := fragment_sound ok (footprint steps)
  refine ⟨st, events, heap, steps, ex, safe, fun r => ?_⟩
  change (project heap).live r = true ↔ _
  simp [proj, live]

-- 在发出帧 F 的位置，当前帧的实际清理必须先清空全部局部槽。
theorem before_free {g : Recursion.Group n} {s gen d : Nat} {input : RecursiveArg.Arg}
    (pass : RecursiveErase.build s g = some p) (held : RecursiveArg.Held input 0 s gen)
    (ran : audit p j input.heap bits = some (a,ops))
    (pop : change a = [.use (.slot d) .free]) :
    ∃ cleanup h tail last, a.stack = ⟨.ret cleanup, h⟩ :: tail ∧ tail.length = d ∧
      execute Heap.step h cleanup = some last ∧ (∀ r, last.data r = none) ∧
      ∀ bit, tick p bit a = some ⟨tail, a.arg⟩ := by
  have orig := erase p j input.heap bits
  rw [ran, Option.map_some] at orig
  obtain ⟨stack, result⟩ := a
  cases stack with
  | nil => contradiction
  | cons f tail =>
    obtain ⟨code,h⟩ := f
    cases code <;> simp [change] at pop
    case ret cleanup =>
      obtain ⟨last, done, emptyHeap⟩ := RecursiveErase.return_clean pass held orig.symm
      exact ⟨cleanup, h, tail, last, rfl, pop, done, emptyHeap, by simp [tick, done]⟩

end SHITalgebra.Owner.FrameLife
