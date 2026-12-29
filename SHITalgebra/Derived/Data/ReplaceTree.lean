import SHITalgebra.Derived.Data.Deferred
import SHITalgebra.Core.Borrow.Borrow

/-! 聚合值的赋值作用域。外层目标记录当前整棵树，叶子是内部所有者名。
右侧只允许创建。提交时将旧树的全部叶子交给清理器，新树成为下一轮的目标。 -/
namespace SHITalgebra.Owner.ReplaceTree
open Aggregate Creation Bundle

structure Cell where
  st : State
  value : Value

-- 除目标以外，所有名字的绑定构成外层环境。
def Cell.outside (a : Cell) : Env :=
  fun x => if x ∈ leaves a.value then none else a.st.env x

def Cell.ready (a : Cell) : Prop :=
  (leaves a.value).Nodup ∧ ∀ x ∈ leaves a.value, a.st.env x ≠ none

structure Init where
  name : Name
  slot : Slot
  initial : Nat
  kind : Kind
  provider : Option Name := none

def Init.event (i : Init) : Event :=
  match i.provider with
  | none => .root i.name i.slot i.initial i.kind
  | some p => .alloc i.name i.slot i.initial i.kind p

structure Plan where
  build : List Init
  value : Value

structure Guard where
  loans : Borrow.Loans := {}
  active : List Slot := []

def Guard.allowed (g : Guard) (a : Cell) (p : Plan) : Bool :=
  (leaves a.value).all (fun x => g.loans.available x &&
    (a.st.env x).any (fun s => !g.active.contains s)) &&
  p.build.all (fun i => g.loans.available i.name && !g.active.contains i.slot &&
    i.provider.all (fun y => g.loans.available y &&
      !(a.st.env y).any (fun s => g.active.contains s)))

-- 名字必须逐一对应，但构造次序可以不同于字段次序。
def compile (g : Guard) (a : Cell) (p : Plan) : Option (Cell × List Op) := do
  guard (g.allowed a p)
  guard ((leaves p.value).Perm (p.build.map Init.name))
  let mid ← scan a.st (p.build.map Init.event)
  let (_, head) ← lower a.st.env ((p.build.map Init.event).map Event.instr)
  let (next, tail) ← Aggregate.close mid (leaves a.value) a.value .ignore []
  return (⟨next, p.value⟩, head ++ tail)

variable {st next : State} {old : Value} {h : Heap} {ops : List Op}
  {g : Guard} {a b : Cell} {p : Plan}

theorem blocked {x : Name} {s : Slot} (leaf : x ∈ leaves a.value)
    (bound : a.st.env x = some s) (held : g.loans.available x = false ∨ s ∈ g.active) :
    compile g a p = none := by
  have deny : g.allowed a p = false := by
    cases gate : g.allowed a p with
    | false => rfl
    | true =>
      have openLeaf := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp gate).1 x leaf
      rcases held with borrowed | protectedSlot <;> simp [*, Option.any] at openLeaf
  simp [compile, guard, deny, failure]

private theorem created {env last : Env} {xs : List Init}
    (lo : lower env ((xs.map Init.event).map Event.instr) = some (last, ops)) :
    ops = xs.map (fun i => Op.create i.slot i.initial) ∧
    (xs.map Init.name).Nodup ∧
    (∀ x ∈ xs.map Init.name, env x = none ∧ last x ≠ none) ∧
    ∀ x ∉ xs.map Init.name, last x = env x := by
  induction xs generalizing env ops with
  | nil => cases lo; simp
  | cons i xs ih =>
    have instr : i.event.instr = .create i.name i.slot i.initial := by
      cases e : i.provider <;> simp [Init.event, e, Event.instr]
    simp only [List.map_cons, instr, lower, resolve] at lo
    split at lo
    case isFalse => contradiction
    rename_i vacant
    obtain ⟨⟨e, tail⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp
      (show (lower (put env i.name (some i.slot)) ((xs.map Init.event).map Event.instr)).bind
        (fun (e, tail) => some (e, [Op.create i.slot i.initial] ++ tail)) = some (last, ops)
        from lo)
    cases eq
    obtain ⟨rfl, unique, fresh, kept⟩ := ih rest
    have absent : i.name ∉ xs.map Init.name := by
      intro mem
      simpa [put] using (fresh _ mem).1
    simp only [List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨rfl, ⟨absent, unique⟩, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | mem
      · exact ⟨vacant, by simp [kept _ absent, put]⟩
      have ne : x ≠ i.name := fun eq => absent (eq ▸ mem)
      exact ⟨by simpa [put, ne] using (fresh _ mem).1, (fresh _ mem).2⟩
    · intro x hx
      rw [kept x (fun h => hx (.inr h))]
      simp [put, show x ≠ i.name from fun eq => hx (.inl eq)]

-- 按逆创建顺序找到旧树的所有者。排序不能漏掉或额外纳入任何叶子。
private theorem retire (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : Aggregate.close st (leaves old) old .ignore [] = some (next, ops)) :
    ∃ last, execute Heap.step h ops = some last ∧ Exit (leaves old) st.env h next.env last ∧
      Valid st.history.links (project last) := by
  obtain ⟨layout, _, done⟩ := Aggregate.checked pass
  obtain ⟨⟨_, _⟩, gen, rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨handover, cover, _⟩ := generate_sound ok.owns gen
  have owns := ok.owns
  rw [← proj] at owns handover
  obtain ⟨m, last, moved, _, ran, _, exit, _, _, valid, _⟩ := handoff_sound wf owns handover
  cases moved
  have same (x : Name) : x ∈ owners st.env (leaves old) st.history.created.reverse ↔
      x ∈ leaves old := by
    constructor
    · intro mem
      obtain ⟨_, _, found⟩ := List.mem_filterMap.mp mem
      exact List.mem_of_find?_eq_some found
    · intro mem
      exact (cover x mem).resolve_left (layout.2.1 x mem).2
  refine ⟨last, ran, ⟨?_, ?_, ?_, exit.refs, exit.acc⟩, valid⟩
  · intro x
    simp only [exit.names, same]
  · simpa only [localSlot, same] using exit.freed
  · simpa only [localSlot, same] using exit.kept

-- 在实际构造完成的中间堆上，检查旧树的释放和新树的全部依赖。
def Change (a b : Cell) (mid : State) (h before last : Heap) : Prop :=
  (∀ x ∈ leaves a.value, ∃ s, a.st.env x = some s ∧ last.data s = none ∧
    last.epoch s = h.epoch s + 1) ∧
  (∀ x ∈ leaves b.value, ∃ s, mid.env x = some s ∧ b.st.env x = some s ∧
    ∀ r, Needs mid.history.links s r → (project last).live r = true ∧
      last.data r = before.data r ∧ last.epoch r = before.epoch r)

theorem sound (ok : OK a.st) (wf : NoFuture h) (proj : project h = a.st.table)
    (pass : compile g a p = some (b, ops)) :
    b.value = p.value ∧ b.ready ∧ b.outside = a.outside ∧ OK b.st ∧
    ∃ last, execute Heap.step h ops = some last ∧ project last = b.st.table ∧ NoFuture last ∧
    ∃ mid before tail, scan a.st (p.build.map Init.event) = some mid ∧
      ops = p.build.map (fun i => Op.create i.slot i.initial) ++ tail ∧
      execute Heap.step h (p.build.map (fun i => Op.create i.slot i.initial)) = some before ∧
      Aggregate.close mid (leaves a.value) a.value .ignore [] = some (b.st, tail) ∧
      Change a b mid h before last := by
  by_cases allowed : g.allowed a p = true
  case neg => simp [compile, guard, allowed, failure] at pass
  by_cases perm : (leaves p.value).Perm (p.build.map Init.name)
  case neg => simp [compile, guard, perm, failure] at pass
  simp only [compile, guard, allowed, perm, ↓reduceIte, pure_bind] at pass
  obtain ⟨mid, scanned, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, head⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨next, tail⟩, closed, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨rfl, unique, fresh, kept⟩ := created lo
  obtain ⟨good, typed⟩ := scan_sound ok scanned
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, before, ran, same, safe⟩ := Owner.sound wf owns typed
  have epoch := Deferred.body_epoch ran
  cases exec : execute Heap.step h (p.build.map (fun i => Op.create i.slot i.initial)) <;>
    simp [evalWith, lo, exec, -List.map_map] at ran
  obtain ⟨rfl, rfl⟩ := ran
  obtain ⟨ready, _, last, after, final, valid, _⟩ := Aggregate.close_sound good safe same closed
  obtain ⟨_, done, exit, links⟩ := retire good safe same closed
  rw [after] at done
  cases done
  have bound (x) (hx : x ∈ leaves a.value) : a.st.env x ≠ none := by
    have holds := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp allowed).1 x hx
    intro empty
    simp [empty] at holds
  have disjoint (x) (hx : x ∈ leaves a.value) : x ∉ p.build.map Init.name :=
    fun mem => bound x hx (fresh x mem).1
  have stays (x) (hx : x ∈ leaves p.value) : next.env x = mid.env x ∧ mid.env x ≠ none := by
    have mem := perm.mem_iff.mp hx
    have outside : x ∉ leaves a.value := fun prior => disjoint x prior mem
    exact ⟨by simp [exit.names, outside], (fresh x mem).2⟩
  refine ⟨rfl, ⟨perm.nodup_iff.mpr unique, ?_⟩, ?_, ready, last, ?_, final, valid,
    mid, _, tail, scanned, rfl, rfl, closed, ?_, ?_⟩
  · intro x hx
    exact (stays x hx).1.symm ▸ (stays x hx).2
  · funext x
    change (if x ∈ leaves p.value then none else next.env x) = _
    by_cases mem : x ∈ p.build.map Init.name
    · simp [Cell.outside, perm.mem_iff, mem, (fresh x mem).1]
    · simp [Cell.outside, perm.mem_iff, mem, exit.names, kept x mem]
  · rw [execute_append, exec]
    exact after
  · intro x hx
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (bound x hx)
    obtain ⟨gone, once⟩ := exit.freed s ⟨x, hx, (kept x (disjoint x hx)).trans hs⟩
    exact ⟨s, hs, gone, by rwa [epoch] at once⟩
  · intro x hx
    obtain ⟨eq, alive⟩ := stays x hx
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp alive
    have out := eq.trans hs
    have live := (ready.owns.cover s).mpr ⟨x, out⟩
    rw [← final] at live
    refine ⟨s, hs, out, ?_⟩
    intro r path
    have present := links.ancestors live path
    refine ⟨present, exit.kept r ?_⟩
    intro localR
    simp [project, (exit.freed r localR).1] at present

-- 以构造后的真实依赖图为准，任意深度的旧父槽都会阻断替换。
theorem no_escape {mid : State} {x y : Name} {s r : Slot}
    (ok : OK a.st) (wf : NoFuture h) (proj : project h = a.st.table)
    (scanned : scan a.st (p.build.map Init.event) = some mid)
    (newLeaf : x ∈ leaves p.value) (child : mid.env x = some s)
    (path : Needs mid.history.links s r)
    (oldLeaf : y ∈ leaves a.value) (parent : a.st.env y = some r) :
    compile g a p = none := by
  cases pass : compile g a p with
  | none => rfl
  | some result =>
    obtain ⟨b, code⟩ := result
    obtain ⟨shape, _, _, _, last, _, _, _, _, _, _, seen, _, _, _, gone, kept⟩ :=
      sound ok wf proj pass
    rw [scanned] at seen
    cases seen
    rw [← shape] at newLeaf
    obtain ⟨_, hs, _, valid⟩ := kept x newLeaf
    obtain ⟨_, hr, freed, _⟩ := gone y oldLeaf
    rw [child] at hs
    rw [parent] at hr
    cases hs
    cases hr
    have live := (valid r path).1
    simp [project, freed] at live

-- 检查每个清理前缀。仅看终态会漏掉先释放父槽、再释放子槽的错误顺序。
theorem cleanup_prefix {mid : State} {before : Heap} {tail part : List Op}
    (ok : OK a.st) (wf : NoFuture h) (proj : project h = a.st.table)
    (pass : compile g a p = some (b, ops))
    (seen : scan a.st (p.build.map Init.event) = some mid)
    (split : ops = p.build.map (fun i => Op.create i.slot i.initial) ++ tail)
    (built : execute Heap.step h (p.build.map (fun i => Op.create i.slot i.initial)) = some before)
    (pre : part <+: tail) :
    ∃ k, execute Heap.step before part = some k ∧ Valid mid.history.links (project k) ∧
      NoFuture k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, scanned, eq, ran, closed, _⟩ :=
    sound ok wf proj pass
  rw [seen] at scanned
  cases scanned
  rw [built] at ran
  cases ran
  rw [split] at eq
  cases List.append_cancel_left eq
  obtain ⟨good, typed⟩ := scan_sound ok seen
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, _, first, same, safe⟩ := Owner.sound wf owns typed
  obtain ⟨⟨_, raw⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨rfl, _⟩ := created lo
  simp [built] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact Aggregate.prefix_sound good safe same closed pre

def rounds (g : Guard) (a : Cell) : List Plan → Option (Cell × List Op)
  | [] => some (a, [])
  | p :: rest => do
    let (b, first) ← compile g a p
    let (last, later) ← rounds g b rest
    return (last, first ++ later)

theorem rounds_sound {xs : List Plan} (ok : OK a.st) (ready : a.ready)
    (wf : NoFuture h) (proj : project h = a.st.table)
    (pass : rounds g a xs = some (b, ops)) :
    b.ready ∧ b.outside = a.outside ∧ OK b.st ∧
    ∃ last, execute Heap.step h ops = some last ∧ project last = b.st.table ∧ NoFuture last := by
  induction xs generalizing a h ops with
  | nil => cases pass; exact ⟨ready, rfl, ok, h, rfl, proj, wf⟩
  | cons p xs ih =>
    obtain ⟨⟨mid, first⟩, step, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, tail⟩, later, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_, good, frame, valid, before, ran, same, safe, _⟩ := sound ok wf proj step
    obtain ⟨final, outside, done, last, exec, agree, clean⟩ := ih valid good safe same later
    exact ⟨final, outside.trans frame, done, last, by rw [execute_append, ran]; exact exec,
      agree, clean⟩

-- 在表上闭合的一段替换可以重复。堆的具体内容和世代无需返回入口值。
theorem repeatable {xs : List Plan} (pass : rounds g a xs = some (a, ops)) (n : Nat) :
    rounds g a (List.replicate n xs).flatten = some (a, (List.replicate n ops).flatten) := by
  have append (ys : List Plan) (start : Cell) (first : List Op)
      (run : rounds g start ys = some (a, first)) (zs : List Plan) (tail : List Op)
      (rest : rounds g a zs = some (a, tail)) :
      rounds g start (ys ++ zs) = some (a, first ++ tail) := by
    induction ys generalizing start first with
    | nil => cases run; exact rest
    | cons p ys ih =>
      obtain ⟨⟨mid, code⟩, step, more⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨_, later⟩, next, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      simp [rounds, step, ih mid later next]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact append xs a ops pass _ _ ih

end SHITalgebra.Owner.ReplaceTree
