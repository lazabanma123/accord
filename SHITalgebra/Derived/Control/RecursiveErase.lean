import SHITalgebra.Derived.Call.RecursiveArg
import SHITalgebra.Derived.Borrow.MixedBorrow

/-! 对一个只读写、逐层移交的整槽参数特化递归组。每个入口生成一次，
调用保留目标和后续代码，返回先执行固定清理。局部槽号只在当前帧内解释。 -/
namespace SHITalgebra.Owner.RecursiveErase
open Recursion (Code Group Activation)
open RecursiveArg (classify localCode permitted)

variable {n : Nat} {g : Group n} {s gen : Nat}

inductive Plan (n : Nat) where
  | ret (cleanup : List Op)
  | frame (ops : List Op) (rest : Plan n)
  | arg (op : Op) (rest : Plan n)
  | call (target : Fin n) (rest : Plan n)
  | branch (yes no : Plan n)
  deriving Repr

def emit (s : Slot) (e : Env) (xs : List Name) : Code n → Option (Plan n)
  | .ret => do
    let (_, ops) ← lower e (cleanup e xs)
    return .ret ops
  | .call j k => do return .call j (← emit s e xs k)
  | .branch l r => do return .branch (← emit s e xs l) (← emit s e xs r)
  | .op i k => match classify i with
    | .read => do return .arg (.use (.slot s) .read) (← emit s e xs k)
    | .write v => do return .arg (.use (.slot s) (.write v)) (← emit s e xs k)
    | .frame => do
      let (env, ops) ← lower e [i]
      return .frame ops (← emit s env (bindings [i] ++ xs) k)
    | .denied => none

def Plain : Plan n → Prop
  | .ret ops => ∀ i ∈ ops, MixedBorrow.CRWF i
  | .frame ops k => (∀ i ∈ ops, MixedBorrow.CRWF i) ∧ Plain k
  | .arg op k => MixedBorrow.CRWF op ∧ Plain k
  | .call _ k => Plain k
  | .branch l r => Plain l ∧ Plain r

private theorem cleanup_total (e : Env) (xs : List Name) :
    ∃ f ops, lower e (cleanup e xs) = some (f, ops) := by
  induction xs generalizing e with
  | nil => exact ⟨e, [], rfl⟩
  | cons x xs ih =>
    cases h : e x with
    | none => simpa [cleanup, h] using ih e
    | some r =>
      obtain ⟨f, ops, lo⟩ := ih (put e x none)
      exact ⟨f, .use (.slot r) .free :: ops, by simp [cleanup, h, lower, resolve, lo]⟩

private theorem compiled (s : Slot) {e : Env} {t : Table} (xs : List Name) {c : Code n}
    (ok : Recursion.accepts e t (localCode c) = true) (allow : permitted c = true) :
    ∃ p, emit s e xs c = some p ∧ Plain p := by
  induction c generalizing e t xs with
  | ret =>
    obtain ⟨f, ops, lo⟩ := cleanup_total e xs
    exact ⟨.ret ops, by simp [emit, lo], MixedBorrow.lower_crwf lo⟩
  | call j k ih =>
    obtain ⟨p, eq, clean⟩ := ih xs ok allow
    exact ⟨.call j p, by simp [emit, eq], clean⟩
  | branch l r left right =>
    simp only [localCode, Recursion.accepts, permitted, Bool.and_eq_true] at ok allow
    obtain ⟨p, a, u⟩ := left xs ok.1 allow.1
    obtain ⟨q, b, v⟩ := right xs ok.2 allow.2
    exact ⟨.branch p q, by simp [emit, a, b], u, v⟩
  | op i k ih =>
    cases kind : classify i <;> simp only [localCode, permitted, kind] at ok allow
    case denied => contradiction
    case frame =>
      obtain ⟨⟨f,u⟩, ran, rest⟩ := (Option.any_eq_true _ _).mp ok
      obtain ⟨⟨_,ops⟩, lo, next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      obtain ⟨p, gen, clean⟩ := ih (bindings [i] ++ xs) rest allow
      exact ⟨.frame ops p, by simp [emit, kind, lo, gen], MixedBorrow.lower_crwf lo, clean⟩
    case read =>
      obtain ⟨p, gen, clean⟩ := ih xs ok allow
      exact ⟨.arg (.use (.slot s) .read) p, by simp [emit, kind, gen], trivial, clean⟩
    case write v =>
      obtain ⟨p, gen, clean⟩ := ih xs ok allow
      exact ⟨.arg (.use (.slot s) (.write v)) p, by simp [emit, kind, gen], trivial, clean⟩

abbrev Program (n : Nat) := Vector (Plan n) n

private theorem atEntry (s : Slot) (ok : RecursiveArg.checkGroup g = true) (j : Fin n) :
    ∃ p, emit s empty [] (g j) = some p ∧ Plain p := by
  obtain ⟨locals, allowed⟩ := Bool.and_eq_true_iff.mp ok
  simp at allowed
  exact compiled s [] (Recursion.entry locals j).rest (allowed j)

def build (s : Slot) (g : Group n) : Option (Program n) :=
  if ok : RecursiveArg.checkGroup g = true then
    some (Vector.ofFn fun j => (emit s empty [] (g j)).get (by
      obtain ⟨_, eq, _⟩ := atEntry s ok j
      rw [eq]; rfl))
  else none

variable {p : Program n}

theorem accepted (s : Slot) (g : Group n) : (build s g).isSome = RecursiveArg.checkGroup g := by
  unfold build
  split <;> simp_all

theorem entries (pass : build s g = some p) (j : Fin n) :
    emit s empty [] (g j) = some p[j] ∧ Plain p[j] := by
  unfold build at pass
  split at pass
  · rename_i ok
    cases pass
    obtain ⟨q, eq, clean⟩ := atEntry s ok j
    simp [Vector.getElem_ofFn, eq, clean]
  · contradiction

structure Active (n : Nat) where
  code : Plan n
  heap : Heap := {}

structure State (n : Nat) where
  stack : List (Active n)
  arg : Heap

def tick (p : Program n) (bit : Bool) (st : State n) : Option (State n) :=
  match st.stack with
  | [] => some st
  | f :: tail =>
    match f.code with
    | .ret ops => do
      let _ ← execute Heap.step f.heap ops
      return ⟨tail, st.arg⟩
    | .frame ops k => do
      let heap ← execute Heap.step f.heap ops
      return ⟨⟨k, heap⟩ :: tail, st.arg⟩
    | .arg op k => do
      let arg ← Heap.step st.arg op
      return ⟨{f with code := k} :: tail, arg⟩
    | .call j k => some ⟨{code := p[j]} :: {f with code := k} :: tail, st.arg⟩
    | .branch yes no => some ⟨{f with code := if bit then yes else no} :: tail, st.arg⟩

def run (p : Program n) (j : Fin n) (arg : Heap) (bits : List Bool) :=
  bits.foldlM (fun st bit => tick p bit st) ⟨[{code := p[j]}], arg⟩

-- 每个挂起帧也要逐一对应，包含堆的全部内容和返回后的代码。
inductive Frames (s : Slot) : Recursion.Stack n → List (Active n) → Prop where
  | nil : Frames s [] []
  | cons {f : Activation n} {q fs ts}
      (gen : emit s f.env f.locals f.code = some q) (rest : Frames s fs ts) :
      Frames s (f :: fs) (⟨q, f.heap⟩ :: ts)

theorem Frames.depth {fs : Recursion.Stack n} {ts : List (Active n)} (rel : Frames s fs ts) :
    fs.length = ts.length := by
  induction rel <;> simp_all

def Matches (s : Slot) (a : RecursiveArg.State n) (b : State n) :=
  Frames s a.stack b.stack ∧ a.arg.heap = b.arg

private theorem resolved {e f : Env} {h k : Heap} {xs : List Instr}
    (ran : evalWith Heap.step e h xs = some (f, k)) :
    ∃ ops, lower e xs = some (f, ops) ∧ execute Heap.step h ops = some k := by
  obtain ⟨⟨_, ops⟩, lo, next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, step, eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  exact ⟨ops, lo, step⟩

private theorem moved {a b : RecursiveArg.Arg} {x y : Name}
    (step : RecursiveArg.exec a (.move x y) = some b) : a.heap = b.heap := by
  obtain ⟨⟨e,h⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  obtain ⟨ops, lo, ex⟩ := resolved ran
  cases src : a.env x <;> cases dst : a.env y <;> simp [lower, resolve, src, dst] at lo
  obtain ⟨_,rfl⟩ := lo
  exact Option.some.inj ex

private theorem arg_step {a b : RecursiveArg.Arg} {i : Instr} {op : Op}
    (lo : lower a.env [i] = some (a.env, [op]))
    (step : RecursiveArg.exec a i = some b) : Heap.step a.heap op = some b.heap := by
  obtain ⟨⟨e,h⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  obtain ⟨ops, l, ex⟩ := resolved ran
  cases Option.some.inj (lo.symm.trans l)
  simpa [execute] using ex

theorem simulate {a next : RecursiveArg.State n} {b : State n} {bit : Bool}
    (pass : build s g = some p) (bound : a.arg.env a.stack.length = some s)
    (rel : Matches s a b) (ran : RecursiveArg.tick g bit a = some next) :
    ∃ after, tick p bit b = some after ∧ Matches s next after := by
  obtain ⟨stack, arg⟩ := a
  obtain ⟨frames, heap⟩ := b
  obtain ⟨fs, rfl⟩ : Frames s stack frames ∧ arg.heap = heap := rel
  cases fs with
  | nil =>
    cases ran
    exact ⟨_, rfl, .nil, rfl⟩
  | @cons f q tail rest gen tailOK =>
    change arg.env (tail.length + 1) = some s at bound
    cases inst : f.code with
    | ret =>
      simp only [RecursiveArg.tick, inst] at ran
      obtain ⟨⟨e, last⟩, done, resume⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b, move, eq⟩ := Option.bind_eq_some_iff.mp resume
      cases eq
      obtain ⟨ops, lo, clean⟩ := resolved done
      simp [inst, emit, lo] at gen
      subst q
      exact ⟨⟨rest, arg.heap⟩, by simp [tick, clean], tailOK, (moved move).symm⟩
    | call j k =>
      simp only [RecursiveArg.tick, inst] at ran
      obtain ⟨b, move, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      rw [inst, emit] at gen
      obtain ⟨r, resume, eq⟩ := Option.bind_eq_some_iff.mp gen
      cases eq
      exact ⟨_, rfl, .cons (entries pass j).1 (.cons resume tailOK), (moved move).symm⟩
    | branch l r =>
      rw [inst, emit] at gen
      obtain ⟨x, left, eq⟩ := Option.bind_eq_some_iff.mp gen
      obtain ⟨y, right, eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      simp only [RecursiveArg.tick, inst] at ran
      cases ran
      cases bit
      · exact ⟨_, rfl, .cons right tailOK, rfl⟩
      · exact ⟨_, rfl, .cons left tailOK, rfl⟩
    | op i k =>
      cases kind : classify i <;> simp only [RecursiveArg.tick, inst, kind, emit] at ran gen
      case denied => contradiction
      case frame =>
        obtain ⟨⟨e,h⟩, step, eq⟩ := Option.bind_eq_some_iff.mp ran
        cases eq
        obtain ⟨ops, lo, ex⟩ := resolved step
        rw [lo] at gen
        obtain ⟨q, nextGen, eq⟩ := Option.bind_eq_some_iff.mp (show
          (emit s e (bindings [i] ++ f.locals) k).bind (fun r => some (Plan.frame ops r)) = _ from gen)
        cases eq
        exact ⟨⟨⟨q,h⟩ :: rest, arg.heap⟩, by simp [tick, ex], .cons nextGen tailOK, rfl⟩
      all_goals
        obtain ⟨q, nextGen, eq⟩ := Option.bind_eq_some_iff.mp gen
        cases eq
        obtain ⟨b, step, eq⟩ := Option.map_eq_some_iff.mp ran
        cases eq
        refine ⟨⟨⟨q, f.heap⟩ :: rest, b.heap⟩, ?_, .cons nextGen tailOK, rfl⟩
        simp only [tick]
        rw [arg_step _ step]
        · rfl
        · simp [lower, resolve, bound]

private theorem prefixes {a : RecursiveArg.State n} {b : State n}
    (pass : build s g = some p) (ok : RecursiveArg.Valid a s gen)
    (rel : Matches s a b) (bits : List Bool) :
    ∃ last final, RecursiveArg.runSteps g a bits = some last ∧
      bits.foldlM (fun st bit => tick p bit st) b = some final ∧
      RecursiveArg.Valid last s gen ∧ Matches s last final := by
  have checked : RecursiveArg.checkGroup g = true := by rw [← accepted s, pass]; rfl
  induction bits generalizing a b with
  | nil => exact ⟨a, b, rfl, rfl, ok, rel⟩
  | cons bit bits ih =>
    obtain ⟨next, ran, valid, _⟩ := RecursiveArg.step_safe checked ok bit
    obtain ⟨after, step, same⟩ := simulate pass ok.1.atDepth rel ran
    obtain ⟨last, final, orig, new, done⟩ := ih valid same
    exact ⟨last, final, by simpa [RecursiveArg.runSteps, ran] using orig,
      by simp [step, new], done⟩

-- 有限前缀不必到达返回。即使在调用中途，所有挂起帧和参数堆也与原执行相同。
theorem equivalent {arg : RecursiveArg.Arg} (pass : build s g = some p)
    (held : RecursiveArg.Held arg 0 s gen) (j : Fin n) (bits : List Bool) :
    ∃ last final, RecursiveArg.run g j arg bits = some last ∧ run p j arg.heap bits = some final ∧
      RecursiveArg.Valid last s gen ∧ Matches s last final := by
  have checked : RecursiveArg.checkGroup g = true := by rw [← accepted s, pass]; rfl
  obtain ⟨first, start, ok, same, _⟩ := RecursiveArg.started checked j held
  have init : Matches s first ⟨[{code := p[j]}], arg.heap⟩ := by
    refine ⟨?_, same⟩
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp start
    cases eq
    exact .cons (entries pass j).1 .nil
  obtain ⟨last, final, orig, new, done⟩ := prefixes pass ok init bits
  exact ⟨last, final, by simp [RecursiveArg.run, start, orig], new, done⟩

-- 在每次弹栈前验证实际执行的清理，不能通过直接丢弃帧来掩盖泄漏。
theorem return_clean {arg : RecursiveArg.Arg} {j : Fin n} {bits : List Bool}
    {ops : List Op} {heap result : Heap} {tail : List (Active n)}
    (pass : build s g = some p) (held : RecursiveArg.Held arg 0 s gen)
    (ran : run p j arg.heap bits = some ⟨⟨.ret ops, heap⟩ :: tail, result⟩) :
    ∃ last, execute Heap.step heap ops = some last ∧ ∀ r, last.data r = none := by
  obtain ⟨⟨stack, a⟩, final, _, same, ok, rel⟩ := equivalent pass held j bits
  cases Option.some.inj (same.symm.trans ran)
  have frames : Frames s stack (⟨.ret ops, heap⟩ :: tail) := rel.1
  cases frames with
  | @cons f _ fs _ emitted rest =>
    have ret : f.code = .ret := by
      cases inst : f.code with
      | ret => rfl
      | op i k =>
        cases kind : classify i <;> simp [emit, inst, kind, Option.bind_eq_some_iff] at emitted
      | _ => simp [inst, emit, Option.bind_eq_some_iff] at emitted
    obtain ⟨_, _, _, _, _, _, last, done, emptyHeap⟩ := RecursiveArg.returned ok ret g false
    obtain ⟨_, lo, ex⟩ := resolved done
    simp [ret, emit, lo] at emitted
    exact ⟨last, emitted ▸ ex, emptyHeap⟩

-- 程序返回后参数仍是同一代活实例。载荷取自运行结束时，不能还原旧值。
theorem returned {arg : RecursiveArg.Arg} {heap : Heap} {j : Fin n} {bits : List Bool}
    (pass : build s g = some p) (held : RecursiveArg.Held arg 0 s gen)
    (ran : run p j arg.heap bits = some ⟨[], heap⟩) :
    heap.epoch s = gen ∧ (∃ v, heap.data s = some v) ∧ NoFuture heap := by
  obtain ⟨last, final, _, same, ok, rel⟩ := equivalent pass held j bits
  cases Option.some.inj (same.symm.trans ran)
  rw [← show last.arg.heap = heap from rel.2]
  exact ⟨ok.1.epoch, RecursiveArg.live ok.1, ok.1.safe⟩

end SHITalgebra.Owner.RecursiveErase
