import SHITalgebra.Derived.Data.Unwind

/-! 顺序调用多个构造器。每次成功时，调用者接手返回名；
后续构造器可以使用这些名字。某次失败时先退出该调用的嵌套作用域，
再从最近一次成功的调用开始清理已经接手的结果。 -/
namespace SHITalgebra.Owner.Adopt
open Construct Creation

abbrev Calls := List Unwind.Stack

def items (calls : Calls) : List Item := calls.flatten.flatten

def received (xs : List Item) : List Name := (fields xs).map Prod.snd

-- 只对失败前已完成的调用使用返回名。失败的调用仍由其内部的局部名清理。
def onError (st : State) : Calls → Nat → Option State
  | [], _ => none
  | frames :: rest, n => do
    if n < frames.flatten.length then
      Unwind.check st (Unwind.completed frames n)
    else
      let mid ← path st frames.flatten true
      let back ← onError mid rest (n - frames.flatten.length)
      let (last, ops) ← finish back (received frames.flatten) []
      if ops = Unwind.releaseOps frames.flatten then some last else none

def commit (st : State) : Calls → Option State
  | [] => some st
  | frames :: rest => do
    let mid ← path st frames.flatten true
    commit mid rest

def prepare (st : State) (calls : Calls) : Option State :=
  if (List.range (items calls).length).all (fun n => (onError st calls n).isSome)
    then commit st calls else none

def run (st : State) (calls : Calls) (n : Nat) (h : Heap) :
    Option (Except State State × Heap) := do
  let success ← prepare st calls
  if n < (items calls).length then
    let last ← onError st calls n
    let k ← execute Heap.step h (code ((items calls).take n) false)
    return (.error last, k)
  else
    let k ← execute Heap.step h (code (items calls) true)
    return (.ok success, k)

variable {st out : State} {xs : List Item} {calls : Calls} {h k : Heap} {n : Nat}

theorem received_names (xs : List Item) : received xs = xs.map Item.dst := by
  simp [received, fields, Function.comp_def]

private theorem cons_items (frames : Unwind.Stack) (rest : Calls) :
    items (frames :: rest) = frames.flatten ++ items rest := by simp [items]

private theorem around (xs ys : List Item) :
    code (xs ++ ys) false = code xs true ++ code ys false ++ Unwind.releaseOps xs := by
  simp [code, Unwind.releaseOps, Bundle.frees, List.reverse_append, List.append_assoc]

-- Move 之后不产生 F，因此分配记录与刚刚创建完毕时完全相同。
theorem moved_history (ok : OK st) (pass : path st xs true = some out) :
    ∃ mid, scan st (xs.map Item.event) = some mid ∧ out.history = mid.history := by
  obtain ⟨mid, scanned, later⟩ := Option.bind_eq_some_iff.mp (checked pass).1
  obtain ⟨⟨_, start⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨⟨last, tail⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  have pair := Option.some.inj eq
  have equal : last = out := congrArg Prod.fst pair
  subst out
  have ops : start ++ tail = code xs true := congrArg Prod.snd pair
  rw [Unwind.creation_code lo] at ops
  have noFree : tail = [] := List.append_cancel_left (ops.trans (List.append_nil _).symm)
  subst tail
  obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨t, exec, exit⟩ := Option.bind_eq_some_iff.mp rest
  cases exit
  cases exec
  refine ⟨mid, scanned, ?_⟩
  have record := (scan_sound ok scanned).1.recorded
  have order := List.filter_eq_self.mpr (fun s => (record.cover s).mp)
  have links : mid.history.links.filter (fun e => mid.table.live e.1) = mid.history.links :=
    List.filter_eq_self.mpr (fun _ edge => record.child edge)
  have providers := List.filter_eq_self.mpr record.current
  simp [History.retain, order, links, providers]


private theorem restored (ran : execute Heap.step h (code xs false) = some k) :
    k.data = h.data ∧ k.refs = h.refs ∧ k.acc = h.acc ∧
    ∀ s, k.epoch s = if s ∈ xs.map Item.slot then h.epoch s + 1 else h.epoch s := by
  have stack : execute Heap.step h (Unwind.trace [xs]) = some k := by
    simpa only [Unwind.flattened, List.flatten_cons, List.flatten_nil, List.append_nil] using ran
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using Unwind.rollback_stack stack

-- 失败后返回的堆由实际执行得到。调用者继续用新名字清理。
theorem error_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : onError st calls n = some out) :
    OK out ∧ out.env = st.env ∧ out.history = st.history ∧
    ∃ k, execute Heap.step h (code ((items calls).take n) false) = some k ∧
      project k = out.table ∧ NoFuture k := by
  induction calls generalizing st out h n with
  | nil => cases pass
  | cons frames rest ih =>
    rw [onError] at pass
    rw [cons_items]
    split at pass
    · rename_i lt
      obtain ⟨valid, names, hist, k, ran, final, safe⟩ := Unwind.sound ok wf proj pass
      rw [Unwind.flattened, Unwind.completed_items] at ran
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
      exact ⟨valid, names, hist, k, ran, final, safe⟩
    · rename_i ge
      obtain ⟨mid, moved, tail⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨back, later, exit⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨last, ops⟩, done, eq⟩ := Option.bind_eq_some_iff.mp exit
      dsimp only at eq
      split at eq
      · rename_i shape
        subst ops
        cases eq
        obtain ⟨entered, _, source, before, first, same, safe, _⟩ :=
          success_sound ok wf proj moved
        obtain ⟨valid, names, history, after, nested, aligned, noFuture⟩ :=
          ih entered safe same later
        obtain ⟨final, origin, k, cleanup, projected, wf', _⟩ :=
          finish_sound valid noFuture aligned done
        rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt ge)]
        have ran : execute Heap.step h
            (code (frames.flatten ++ (items rest).take (n - frames.flatten.length)) false)
            = some k := by
          rw [around, execute_append, execute_append, first]
          simp [nested, cleanup, -List.length_flatten]
        have live : out.table.live = st.table.live := by
          rw [← projected, ← proj]
          simp [project, (restored ran).1]
        obtain ⟨created, scanned, kept⟩ := moved_history ok moved
        refine ⟨final, restore_owners ok final live ?_,
          restore_history ok scanned (history.trans kept) done live, k, ran, projected, wf'⟩
        intro x s bound
        obtain ⟨outside, prior⟩ := (origin x s bound).resolve_left (by simp)
        rw [names] at prior
        exact (source x s prior).resolve_left outside
      · contradiction

theorem prepared (pass : prepare st calls = some out) :
    commit st calls = some out ∧
    ∀ n < (items calls).length, ∃ last, onError st calls n = some last := by
  unfold prepare at pass
  split at pass
  · rename_i all
    refine ⟨pass, fun n lt => Option.isSome_iff_exists.mp ?_⟩
    exact List.all_eq_true.mp all n (List.mem_range.mpr lt)
  · contradiction

theorem failed (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st calls = some out) (lt : n < (items calls).length) :
    ∃ last k, run st calls n h = some (.error last, k) ∧
      OK last ∧ last.env = st.env ∧ last.history = st.history ∧ project k = last.table ∧
      NoFuture k ∧ k.data = h.data ∧ k.refs = h.refs ∧ k.acc = h.acc ∧
      ∀ s, k.epoch s = if s ∈ ((items calls).take n).map Item.slot
        then h.epoch s + 1 else h.epoch s := by
  obtain ⟨last, checked⟩ := (prepared pass).2 n lt
  obtain ⟨valid, names, hist, k, ran, final, safe⟩ := error_sound ok wf proj checked
  exact ⟨last, k, by simp [run, pass, lt, checked, ran], valid, names, hist, final, safe,
    restored ran⟩


-- 一次成功交接不会使调用者原有的绑定消失。否则原槽的所有者
-- 只能是这次返回的名字，但返回槽在调用前必为空。
theorem keeps_owner (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : path st xs true = some out) {x : Name} {s : Slot}
    (bound : st.env x = some s) : out.env x = some s := by
  obtain ⟨valid, moved, origin, k, ran, final, _, _, kept, _⟩ :=
    success_sound ok wf proj pass
  have live := (ok.owns.cover s).mpr ⟨x, bound⟩
  rw [← proj] at live
  have outside : s ∉ xs.map Item.slot := by
    intro mem
    have absent := (Unwind.fresh ran).2 s mem
    simp [project, absent] at live
  obtain ⟨y, owner⟩ := (valid.owns.cover s).mp (by
    rw [← final]
    simpa [project, kept s outside] using live)
  rcases origin y s owner with result | old
  · change y ∈ received xs at result
    rw [received_names] at result
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp result
    have eq := Option.some.inj ((moved i mem).1.symm.trans owner)
    exact (outside (List.mem_map.mpr ⟨i, mem, eq⟩)).elim
  · rw [ok.owns.unique bound old]
    exact owner

theorem commit_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : commit st calls = some out) :
    OK out ∧ (∀ x s, st.env x = some s → out.env x = some s) ∧
    (∀ i ∈ items calls, out.env i.dst = some i.slot) ∧
    ∃ k, execute Heap.step h (code (items calls) true) = some k ∧
      project k = out.table ∧ NoFuture k := by
  induction calls generalizing st h with
  | nil =>
    cases pass
    exact ⟨ok, fun _ _ b => b, by simp [items], h, rfl, proj, wf⟩
  | cons frames rest ih =>
    obtain ⟨mid, moved, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨valid, names, _, before, first, same, safe, _⟩ := success_sound ok wf proj moved
    obtain ⟨final, keeps, results, k, later, projected, wf'⟩ := ih valid safe same tail
    rw [cons_items]
    refine ⟨final, fun x s b => keeps x s (keeps_owner ok wf proj moved b),
      ?_, k, ?_, projected, wf'⟩
    · intro i mem
      rcases List.mem_append.mp mem with left | right
      · exact keeps _ _ (names i left).1
      · exact results i right
    · rw [show code (frames.flatten ++ items rest) true =
        code frames.flatten true ++ code (items rest) true by simp [code],
        execute_append, first]
      exact later

theorem succeeded (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st calls = some out) (le : (items calls).length ≤ n) :
    OK out ∧ (∀ x s, st.env x = some s → out.env x = some s) ∧
    ∃ k, run st calls n h = some (.ok out, k) ∧ project k = out.table ∧ NoFuture k ∧
      (∀ i ∈ items calls, out.env i.dst = some i.slot ∧ k.data i.slot = some i.initial) ∧
      (∀ s ∉ (items calls).map Item.slot, k.data s = h.data s) ∧ k.epoch = h.epoch := by
  obtain ⟨valid, keeps, names, k, ran, final, safe⟩ := commit_sound ok wf proj (prepared pass).1
  obtain ⟨values, others, epoch, _⟩ := created (Unwind.fresh ran).1 ran
  exact ⟨valid, keeps, k, by simp [run, pass, Nat.not_lt.mpr le, ran], final, safe,
    fun i mem => ⟨names i mem, values i mem⟩, others, epoch⟩

end SHITalgebra.Owner.Adopt
