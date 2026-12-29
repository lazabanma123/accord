import SHITalgebra.Derived.Data.Construct

/-! 构造失败时的作用域栈。从外向内列出每层已完成的创建。
最内层的下一项失败，既不创建槽位，也不把部分结果交给调用者。 -/
namespace SHITalgebra.Owner.Unwind
open Construct Creation Bundle

abbrev Stack := List (List Item)

def releaseOps (xs : List Item) := frees (xs.map Item.slot).reverse

def trace : Stack → List Op
  | [] => []
  | xs :: rest => code xs true ++ trace rest ++ releaseOps xs

-- 每个作用域都用内层退出后的实际状态生成自己的清理指令。
def check (st : State) : Stack → Option State
  | [] => some st
  | xs :: rest => do
    let entered ← scan st (xs.map Item.event)
    let back ← check entered rest
    let (last, ops) ← finish back (bindings ((xs.map Item.event).map Event.instr)) []
    if ops = releaseOps xs then some last else none

variable {frames : Stack} {xs : List Item} {st out : State} {h k : Heap}

theorem flattened (frames : Stack) : trace frames = code frames.flatten false := by
  induction frames with
  | nil => rfl
  | cons xs rest ih =>
    simp [trace, ih, code, releaseOps, frees, List.reverse_append, List.append_assoc]

-- 从执行本身推出在同时存活的各层之间没有复用槽位。
theorem fresh (ran : execute Heap.step h (code xs true) = some k) :
    (xs.map Item.slot).Nodup ∧ ∀ s ∈ xs.map Item.slot, h.data s = none := by
  induction xs generalizing h with
  | nil => simp
  | cons i rest ih =>
    change (Heap.step h (.create i.slot i.initial)).bind
      (fun m => execute Heap.step m (code rest true)) = some k at ran
    cases empty : h.data i.slot with
    | some v => simp [Heap.step, empty] at ran
    | none =>
      simp [Heap.step, empty] at ran
      obtain ⟨distinct, absent⟩ := ih ran
      have newSlot : i.slot ∉ rest.map Item.slot := by
        intro mem
        have impossible := absent i.slot mem
        simp [put] at impossible
      rw [List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨newSlot, distinct⟩, ?_⟩
      intro s mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact empty
      · have ne : s ≠ i.slot := fun eq => newSlot (eq ▸ later)
        simpa [put, ne] using absent s later

theorem distinct_slots (ran : execute Heap.step h (trace frames) = some k) :
    (frames.flatten.map Item.slot).Nodup ∧
    ∀ s ∈ frames.flatten.map Item.slot, h.data s = none := by
  rw [flattened, show code frames.flatten false =
    code frames.flatten true ++ releaseOps frames.flatten by simp [code, releaseOps],
    execute_append] at ran
  obtain ⟨_, before, _⟩ := Option.bind_eq_some_iff.mp ran
  exact fresh before

theorem rollback_stack (ran : execute Heap.step h (trace frames) = some k) :
    k.data = h.data ∧ k.refs = h.refs ∧ k.acc = h.acc ∧
    ∀ s, k.epoch s = if s ∈ frames.flatten.map Item.slot then h.epoch s + 1 else h.epoch s := by
  have unique := (distinct_slots ran).1
  rw [flattened] at ran
  exact rollback unique ran

theorem creation_code {env last : Env} {ops : List Op}
    (lo : lower env ((xs.map Item.event).map Event.instr) = some (last, ops)) :
    ops = code xs true := by
  induction xs generalizing env ops with
  | nil => cases lo; rfl
  | cons i rest ih =>
    have instr : i.event.instr = .create i.src i.slot i.initial := by
      cases pr : i.provider <;> simp [Item.event, pr, Event.instr]
    rw [List.map_cons, List.map_cons, instr, lower] at lo
    obtain ⟨⟨e, head⟩, first, tail⟩ := Option.bind_eq_some_iff.mp lo
    obtain ⟨⟨_, later⟩, next, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [resolve] at first
    split at first
    · cases first
      rw [ih next]
      rfl
    · contradiction


-- 归纳假设只交还所有者与分配记录。新的堆和投影表由执行给出。
theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : check st frames = some out) :
    OK out ∧ out.env = st.env ∧ out.history = st.history ∧
    ∃ k, execute Heap.step h (trace frames) = some k ∧ project k = out.table ∧ NoFuture k := by
  induction frames generalizing st out h with
  | nil => cases pass; exact ⟨ok, rfl, rfl, h, rfl, proj, wf⟩
  | cons xs rest ih =>
    obtain ⟨mid, scanned, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨inner, nested, exit⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨last, ops⟩, done, eq⟩ := Option.bind_eq_some_iff.mp exit
    dsimp only at eq
    split at eq
    · rename_i expected
      subst ops
      cases eq
      obtain ⟨good, typed⟩ := scan_sound ok scanned
      have own := ok.owns
      rw [← proj] at typed own
      obtain ⟨_, before, entered, same, safe⟩ := Owner.sound wf own typed
      obtain ⟨⟨e, start⟩, lo, run⟩ := Option.bind_eq_some_iff.mp entered
      obtain ⟨_, first, pair⟩ := Option.bind_eq_some_iff.mp run
      cases pair
      rw [creation_code lo] at first
      obtain ⟨innerOK, names, book, back, child, projected, valid⟩ := ih good safe same nested
      obtain ⟨final, origin, k, after, aligned, noFuture, _⟩ :=
        finish_sound innerOK valid projected done
      have ran : execute Heap.step h (trace (xs :: rest)) = some k := by
        rw [trace, execute_append, execute_append, first]
        simp [child, after]
      have live : out.table.live = st.table.live := by
        rw [← aligned, ← proj]
        simp [project, (rollback_stack ran).1]
      refine ⟨final, restore_owners ok final live ?_, restore_history ok scanned book done live,
        k, ran, aligned, noFuture⟩
      intro x s bound
      obtain ⟨outside, prior⟩ := (origin x s bound).resolve_left (by simp)
      rw [names] at prior
      exact (binding_origin lo prior).resolve_left outside
    · contradiction


-- n 是失败前成功的项数。若恰好完成本层，失败发生在后续非空层。
def completed : Stack → Nat → Stack
  | [], _ => []
  | xs :: rest, n =>
    if n < xs.length then [xs.take n] else xs :: completed rest (n - xs.length)

theorem completed_items (frames : Stack) (n : Nat) :
    (completed frames n).flatten = frames.flatten.take n := by
  induction frames generalizing n with
  | nil => simp [completed]
  | cons xs rest ih =>
    rw [completed, List.flatten_cons]
    split
    · rename_i lt
      simp [List.take_append_of_le_length (Nat.le_of_lt lt)]
    · rename_i ge
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt ge), List.flatten_cons, ih]

-- 一次检查全部错误出口。成功时仍由原来的 Move 交接全组。
def prepare (st : State) (frames : Stack) : Option State :=
  if (List.range frames.flatten.length).all (fun n => (check st (completed frames n)).isSome)
    then path st frames.flatten true else none

def run (st : State) (frames : Stack) (n : Nat) (h : Heap) :
    Option (Except State State × Heap) := do
  let success ← prepare st frames
  if n < frames.flatten.length then
    let built := completed frames n
    let last ← check st built
    let k ← execute Heap.step h (trace built)
    return (.error last, k)
  else
    let k ← execute Heap.step h (code frames.flatten true)
    return (.ok success, k)

variable {n : Nat}

theorem prepared (pass : prepare st frames = some out) :
    path st frames.flatten true = some out ∧
    ∀ n < frames.flatten.length, ∃ last, check st (completed frames n) = some last := by
  unfold prepare at pass
  split at pass
  · rename_i all
    refine ⟨pass, fun n lt => Option.isSome_iff_exists.mp ?_⟩
    exact List.all_eq_true.mp all n (List.mem_range.mpr lt)
  · contradiction

theorem failed (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st frames = some out) (lt : n < frames.flatten.length) :
    ∃ last k, run st frames n h = some (.error last, k) ∧
      OK last ∧ last.env = st.env ∧ last.history = st.history ∧
      project k = last.table ∧ NoFuture k ∧ k.data = h.data ∧
      k.refs = h.refs ∧ k.acc = h.acc ∧
      ∀ s, k.epoch s = if s ∈ (frames.flatten.take n).map Item.slot
        then h.epoch s + 1 else h.epoch s := by
  obtain ⟨last, checked⟩ := (prepared pass).2 n lt
  obtain ⟨valid, names, book, k, ran, final, safe⟩ := sound ok wf proj checked
  have restored := rollback_stack ran
  rw [completed_items] at restored
  exact ⟨last, k, by simp [run, pass, lt, checked, ran, -List.length_flatten],
    valid, names, book, final, safe, restored⟩

theorem succeeded (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st frames = some out) (le : frames.flatten.length ≤ n) :
    OK out ∧ ∃ k, run st frames n h = some (.ok out, k) ∧ project k = out.table ∧ NoFuture k ∧
      (∀ i ∈ frames.flatten, out.env i.dst = some i.slot ∧ k.data i.slot = some i.initial) ∧
      (∀ s ∉ frames.flatten.map Item.slot, k.data s = h.data s) ∧ k.epoch = h.epoch := by
  obtain ⟨valid, names, _, k, ran, final, safe, values, kept, epoch, _⟩ :=
    success_sound ok wf proj (prepared pass).1
  exact ⟨valid, k, by simp [run, pass, Nat.not_lt.mpr le, ran, -List.length_flatten], final, safe,
    fun i mem => ⟨(names i mem).1, values i mem⟩, kept, epoch⟩


-- 若两种检查都接受同一程序，连出口表与堆的世代都一致。
theorem agrees {plan : Plan} (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : prepare st frames = some out) (flat : build st [] frames.flatten = some plan)
    (n : Nat) : run st frames n h = Construct.run st frames.flatten n h := by
  have pick := selected flat n
  rw [List.nil_append] at pick
  by_cases lt : n < frames.flatten.length
  · obtain ⟨last, checked⟩ := (prepared pass).2 n lt
    obtain ⟨_, names, book, k, ran, final, _⟩ := sound ok wf proj checked
    have flatPath := first_error flat lt
    obtain ⟨_, names', k', ran', final', _⟩ := failure_sound ok wf proj flatPath
    have book' := failure_history ok wf proj flatPath
    rw [flattened, completed_items] at ran
    have heaps := Option.some.inj (ran.symm.trans ran')
    have tables := final.symm.trans ((congrArg project heaps).trans final')
    have eq : last = plan.pick n := by
      have env := names.trans names'.symm
      have hist := book.trans book'.symm
      change State.mk last.env last.table last.history = _
      rw [env, tables, hist]
    simp [run, Construct.run, pass, flat, lt, checked, eq, flattened, completed_items,
      Nat.not_le.mpr lt, -List.length_flatten]
  · have le := Nat.le_of_not_lt lt
    rw [List.take_of_length_le le, decide_eq_true le] at pick
    have eq := Option.some.inj ((prepared pass).1.symm.trans pick)
    simp [run, Construct.run, pass, flat, lt, eq, le, List.take_of_length_le le,
      -List.length_flatten]

end SHITalgebra.Owner.Unwind
