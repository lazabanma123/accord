import SHITalgebra.Core.Storage.Arena

/-! 空 Arena 的循环边界。只检查一轮。世代和已死槽的旧绑定可以不同。 -/
namespace SHITalgebra.Arena.Loop

abbrev Trace := List Storage.Proposal

-- 对任意两份满足 OK 的状态，以下三项决定下一步能否执行及擦除后的指令。
-- slots 的顺序决定 Reset 的逻辑释放顺序。此处的读写是整槽操作。
abbrev Key := Nat × List Slot × Table

def key (a : State) : Key := (a.cursor, a.store.slots, a.store.table)

private def observe (result : State × Trace) := (key result.1, Storage.erase result.2)

variable {c : Config} {a b d : State} {trace : Trace} {es : List Event}

private theorem reset_code (a : State) (c : Config) :
    Storage.erase (resetTrace c a) = a.store.slots.flatMap (fun s => [Op.use (.slot s) .free]) := by
  simp [Storage.erase, resetTrace, releases, List.flatMap_map, Storage.Change.code]

private theorem same_step (oa : OK c a) (ob : OK c b) (same : key a = key b) (e : Event) :
    (step c a e).map observe = (step c b e).map observe := by
  simp only [key, Prod.mk.injEq] at same
  obtain ⟨cursor, slots, table⟩ := same
  cases e with
  | reset =>
    obtain ⟨ta, ca, sa⟩ := reset_projection oa
    obtain ⟨tb, cb, sb⟩ := reset_projection ob
    simp [step, observe, key, reset_code, ta, ca, sa, tb, cb, sb, slots]
  | alloc s v len align =>
    have off : offset c a align = offset c b align := by simp [offset, cursor]
    simp [step, alloc, off, table, slots, Storage.update, request]
    split <;> rfl
  | use p act =>
    cases found : b.store.table.lookup p with
    | none => simp [step, access, table, found]
    | some x =>
      cases live : b.store.table.live x with
      | false => simp [step, access, table, found, live]
      | true =>
        simp only [step, access, table, found, live, ↓reduceIte, bind, Option.bind,
          pure, Option.map, observe]
        let result (u : State) :=
          ((u.cursor, u.store.slots.filter (u.store.table.applyAt x act).live,
            u.store.table.applyAt x act), [Op.use p act])
        change some (result a) = some (result b)
        simp [result, cursor, slots, table]

-- 相同的检查入口可重放同一段事件。新的存储证据可以不同，擦除的代码相同。
theorem replay (oa : OK c a) (ob : OK c b) (same : key a = key b)
    (pass : run c a es = some (d, trace)) :
    ∃ last other, run c b es = some (last, other) ∧ key last = key d ∧
      Storage.erase other = Storage.erase trace := by
  induction es generalizing a b d trace with
  | nil => cases pass; exact ⟨b, [], rfl, same.symm, rfl⟩
  | cons e es ih =>
    obtain ⟨⟨m, head⟩, first, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have matchStep := (same_step oa ob same e).symm
    rw [first, Option.map_some] at matchStep
    obtain ⟨⟨_, nextHead⟩, second, pair⟩ := Option.map_eq_some_iff.mp matchStep
    obtain ⟨shape, code⟩ := Prod.mk.inj pair
    obtain ⟨last, other, ran, final, erased⟩ :=
      ih (step_sound oa first).1 (step_sound ob second).1 shape.symm tail
    refine ⟨last, nextHead ++ other, ?_, final, ?_⟩
    · simp [run, second, ran]
    · simp only [Storage.erase, List.flatMap_append]
      exact congr (congrArg List.append code) erased

-- 包装一个空 Arena。OK 保证无活槽时也不会遗留有效别名。
def checkRound (c : Config) (es : List Event) : Option (List Op) := do
  let (out, tr) ← run c (start c) es
  if out.cursor = 0 ∧ out.store.slots = [] then some (Storage.erase tr) else none

theorem backedge_iff (ok : OK c a) :
    a.cursor = 0 ∧ a.store.slots = [] ↔ key a = key (start c) := by
  constructor
  · rintro ⟨cursor, slots⟩
    have dead (x : Slot) : a.store.table.live x = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have mem := (ok.covers x).mpr live
      simp [slots] at mem
    have absent (p : Alias) : a.store.table.refs p = none := by
      cases found : a.store.table.refs p with
      | none => rfl
      | some x =>
        have alive := ok.refs p x found
        rw [dead] at alive
        contradiction
    have table : a.store.table = (start c).store.table :=
      (Table.mk.injEq ..).mpr ⟨funext dead, funext absent⟩
    exact (Prod.mk.injEq ..).mpr ⟨cursor, (Prod.mk.injEq ..).mpr ⟨slots, table⟩⟩
  · intro eq
    exact ⟨(Prod.mk.inj eq).1, (Prod.mk.inj (Prod.mk.inj eq).2).1⟩

variable {ops : List Op}

theorem checkRound_iff : checkRound c es = some ops ↔
    ∃ last tr, run c (start c) es = some (last, tr) ∧ key last = key (start c) ∧
      Storage.erase tr = ops := by
  constructor
  · intro pass
    obtain ⟨⟨last, tr⟩, ran, gate⟩ := Option.bind_eq_some_iff.mp pass
    dsimp only at gate
    split at gate
    · exact ⟨last, tr, ran, (backedge_iff (run_sound (start_ok c) ran).1).mp
        (by assumption), Option.some.inj gate⟩
    · contradiction
  · rintro ⟨last, tr, ran, eq, rfl⟩
    have empty := (backedge_iff (run_sound (start_ok c) ran).1).mpr eq
    simp [checkRound, ran, empty]

private theorem append_run {xs ys : List Event} {l r : Trace}
    (left : run c a xs = some (b, l)) (right : run c b ys = some (d, r)) :
    run c a (xs ++ ys) = some (d, l ++ r) := by
  induction xs generalizing a l with
  | nil => cases left; exact right
  | cons e xs ih =>
    obtain ⟨⟨_, _⟩, first, rest⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [run, first, ih tail, List.append_assoc]

-- n 只用于描述执行，检查器不接收轮数。
def rounds {α : Type} (xs : List α) (n : Nat) := (List.replicate n xs).flatten

theorem repeat_sound (pass : checkRound c es = some ops)
    (ok : OK c a) (entry : key a = key (start c)) (n : Nat) :
    ∃ last tr, run c a (rounds es n) = some (last, tr) ∧
      OK c last ∧ key last = key (start c) ∧ Storage.erase tr = rounds ops n := by
  obtain ⟨_, _, ran, same, erased⟩ := checkRound_iff.mp pass
  induction n generalizing a with
  | zero => exact ⟨a, [], rfl, ok, entry, rfl⟩
  | succ n ih =>
    obtain ⟨m, head, first, shape, code⟩ := replay (start_ok c) ok entry.symm ran
    obtain ⟨last, tail, rest, ready, back, later⟩ :=
      ih (run_sound ok first).1 (shape.trans same)
    refine ⟨last, head ++ tail, ?_, ready, back, ?_⟩
    · simpa [rounds, List.replicate_succ] using append_run first rest
    · change Storage.erase (head ++ tail) = _
      have cat : Storage.erase (head ++ tail) = Storage.erase head ++ Storage.erase tail :=
        List.flatMap_append
      rw [cat, code, erased, later]
      simp [rounds, List.replicate_succ]

-- 即使只观察到某轮中途，包含 Reset 中间任意一个 F，仍然保持存储有效。
theorem prefix_sound (pass : checkRound c es = some ops) (n : Nat)
    {part : List Op} (pre : part <+: rounds ops n) :
    ∃ tr mid, Storage.erase tr = part ∧
      Storage.run (start c).store tr = some mid ∧ Storage.Valid mid := by
  obtain ⟨_, tr, ran, _, _, erased⟩ := repeat_sound pass (start_ok c) rfl n
  rw [← erased] at pre
  have cut (xs : Trace) (p : part <+: Storage.erase xs) :
      ∃ l r, xs = l ++ r ∧ Storage.erase l = part := by
    clear pre
    induction xs generalizing part with
    | nil =>
      have empty : part = [] := List.eq_nil_of_prefix_nil p
      exact ⟨[], [], rfl, empty.symm⟩
    | cons q xs ih =>
      cases part with
      | nil => exact ⟨[], q :: xs, rfl, rfl⟩
      | cons op rest =>
        obtain ⟨suffix, eq⟩ := p
        have small : q.change.code = [] ∨ ∃ inst, q.change.code = [inst] := by
          cases q.change <;> simp [Storage.Change.code]
        change op :: (rest ++ suffix) = q.change.code ++ Storage.erase xs at eq
        rcases small with empty | ⟨inst, one⟩
        · rw [empty, List.nil_append] at eq
          obtain ⟨l, r, rfl, el⟩ := ih (part := op :: rest) ⟨suffix, eq⟩
          exact ⟨q :: l, r, rfl, by change q.change.code ++ Storage.erase l = _; rw [empty, el]; rfl⟩
        · rw [one, List.singleton_append] at eq
          obtain ⟨rfl, restEq⟩ := List.cons.inj eq
          obtain ⟨l, r, rfl, el⟩ := ih (part := rest) ⟨suffix, restEq⟩
          exact ⟨q :: l, r, rfl, by change q.change.code ++ Storage.erase l = _; rw [one, el]; rfl⟩
  obtain ⟨l, r, rfl, el⟩ := cut tr pre
  obtain ⟨mid, first, safe, _⟩ := Storage.prefix_sound (start_ok c).covers
    (start_ok c).valid (run_sound (start_ok c) ran).2
  exact ⟨l, mid, el, first, safe⟩

-- 编译器在作用域末尾补一个 Reset 即可满足回边条件。
theorem wrapped (ran : run c (start c) es = some (d, trace)) :
    checkRound c (es ++ [.reset]) =
      some (Storage.erase (trace ++ resetTrace c d)) := by
  obtain ⟨table, cursor, slots⟩ := reset_projection (run_sound (start_ok c) ran).1
  have last : run c d [.reset] = some (reset c d, resetTrace c d) := by
    simp [run, step]
  apply checkRound_iff.mpr
  exact ⟨_, _, append_run ran last, by simp [key, table, cursor, slots, start], rfl⟩

end SHITalgebra.Arena.Loop
