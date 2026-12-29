import SHITalgebra.Derived.Data.Deferred
import SHITalgebra.Core.Borrow.Borrow

/-! 返回值的私有依赖。按创建逆序传播一次，最后只移交本次退出持有的名字。
额外字段必须有接口允许的私有位置；不改变原来的显式交接检查器。 -/
namespace SHITalgebra.Owner.ExportDeps
open Aggregate Creation Bundle

-- 已需要 c 时才将其分配来源加入集合。每个槽只处理一次。
def add (links : Links) (c : Slot) (seen : List Slot) : List Slot :=
  if c ∈ seen then seen ++ (links.filter (fun e => e.1 == c)).map Prod.snd else seen

def climb (links : Links) : List Slot → List Slot → List Slot
  | [], seen => seen
  | c :: rest, seen => climb links rest (add links c seen)

variable {links : Links} {order seen : List Slot} {c p : Slot}

private theorem mem_add : p ∈ add links c seen ↔
    p ∈ seen ∨ (c ∈ seen ∧ (c,p) ∈ links) := by
  by_cases hc : c ∈ seen
  · simp [add, hc, List.mem_map, Prod.exists]
  · simp [add, hc]

private theorem kept (mem : p ∈ seen) : p ∈ climb links order seen := by
  induction order generalizing seen with
  | nil => exact mem
  | cons _ _ ih => exact ih (mem_add.mpr (.inl mem))

private theorem origin (mem : p ∈ climb links order seen) :
    p ∈ seen ∨ ∃ x ∈ order, (x,p) ∈ links := by
  induction order generalizing seen with
  | nil => exact .inl mem
  | cons x xs ih =>
    rcases ih mem with hit | ⟨y, hy, edge⟩
    · rcases mem_add.mp hit with start | ⟨_, edge⟩
      · exact .inl start
      · exact .inr ⟨x, .head _, edge⟩
    · exact .inr ⟨y, .tail _ hy, edge⟩

-- 处理 c 后，所有未扫描的槽都比它老，无法再把 c 加为父槽。
private theorem closed (age : order.Pairwise (fun x y => (y,x) ∉ links))
    (edge : (c,p) ∈ links) (inside : c ∈ order) (mem : c ∈ climb links order seen) :
    p ∈ climb links order seen := by
  induction order generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨older, tail⟩ := List.pairwise_cons.mp age
    rcases List.mem_cons.mp inside with rfl | later
    · rcases origin (show c ∈ climb links xs (add links c seen) from mem) with now | ⟨z, hz, bad⟩
      · have hit := (mem_add.mp now).elim id And.left
        exact kept (order := xs) (seen := add links c seen) (mem_add.mpr (.inr ⟨hit, edge⟩))
      · exact (older z hz bad).elim
    · exact ih tail later mem

private theorem reachable (mem : p ∈ climb links order seen) :
    ∃ s ∈ seen, Needs links s p := by
  induction order generalizing seen with
  | nil => exact ⟨p, mem, .self⟩
  | cons c xs ih =>
    obtain ⟨s, hs, path⟩ := ih mem
    rcases mem_add.mp hs with start | ⟨hc, edge⟩
    · exact ⟨s, start, path⟩
    · have trans {a b d : Slot} (ab : Needs links a b) (bd : Needs links b d) :
          Needs links a d := by
        induction bd with
        | self => exact ab
        | parent _ e h => exact .parent h e
      exact ⟨c, hc, trans (.parent .self edge) path⟩

variable {st next : State} {v : Value} {roots locals : List Name} {x : Name} {ops : List Op}

theorem climb_iff (ok : OK st) :
    p ∈ climb st.history.links st.history.created.reverse seen ↔
      ∃ s ∈ seen, Needs st.history.links s p := by
  refine ⟨reachable, ?_⟩
  rintro ⟨s, hs, path⟩
  induction path with
  | self => exact kept hs
  | parent _ edge ih =>
    exact closed (List.pairwise_reverse.mpr ok.recorded.age) edge
      (List.mem_reverse.mpr ((ok.recorded.cover _).mpr (ok.recorded.child edge))) ih

-- v 为整个退出范围的内部所有权树，roots 仅为本次返回的显式叶子。
def select (st : State) (v : Value) (roots : List Name) : List Name :=
  let slots := climb st.history.links st.history.created.reverse (roots.filterMap st.env)
  (leaves v).filter fun z => (st.env z).any (fun r => slots.contains r)

theorem selected_iff (ok : OK st) :
    x ∈ select st v roots ↔ x ∈ leaves v ∧
      ∃ y ∈ roots, ∃ s r, st.env y = some s ∧ st.env x = some r ∧
        Needs st.history.links s r := by
  cases bound : st.env x with
  | none => simp [select, bound]
  | some r =>
    simp only [select, List.mem_filter, bound, Option.any, List.contains_iff_mem, climb_iff ok,
      List.mem_filterMap, Option.some.injEq]
    grind

-- 对任何允许移交所有显式叶子的方案，选中的每一个局部祖先都不可省略。
theorem necessary {fields : Fields} {pat : Pattern} {h : Heap}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (allRoots : ∀ y ∈ roots, y ∈ fields.map Prod.fst)
    (pass : Aggregate.close st locals v pat fields = some (next, ops)) :
    ∀ z ∈ select st v roots, z ∈ fields.map Prod.fst := by
  intro z mem
  obtain ⟨localZ, y, hy, s, r, child, parent, path⟩ := (selected_iff ok).mp mem
  obtain ⟨⟨_, dst⟩, field, rfl⟩ := List.mem_map.mp (allRoots y hy)
  apply Classical.byContradiction
  intro missing
  have denied := Aggregate.no_escape (locals := locals) (pat := pat)
    ok wf proj field child path parent localZ missing
  rw [pass] at denied
  contradiction

-- extra 为返回表示可以一并持有的私有名。base 给出已解析的调用者内部名区间。
structure Request where
  roots : List Name
  extra : List Name
  base : Name
  loans : Borrow.Loans := {}
  active : List Slot := []

def fields (st : State) (v : Value) (q : Request) : Fields :=
  (select st v q.roots).map (fun z => (z, q.base + z))

def pack (st : State) (locals : List Name) (v : Value) (q : Request) : Option (State × List Op) :=
  let xs := select st v q.roots
  if q.roots.Nodup ∧ (∀ y ∈ q.roots, y ∈ xs) ∧
      (∀ z ∈ xs, (z ∈ q.roots ∨ z ∈ q.extra) ∧ q.loans.available (q.base + z) = true) ∧
      (∀ z ∈ leaves v, q.loans.available z = true ∧
        (st.env z).any (fun s => !q.active.contains s) = true) then
    Aggregate.close st locals v (Deferred.unpack v) (fields st v q)
  else none

variable {q : Request} {h : Heap}

theorem checked (pass : pack st locals v q = some (next, ops)) :
    (∀ y ∈ q.roots, y ∈ select st v q.roots) ∧
    (∀ z ∈ select st v q.roots, z ∈ q.roots ∨ z ∈ q.extra) ∧
    Aggregate.close st locals v (Deferred.unpack v) (fields st v q) = some (next, ops) := by
  unfold pack at pass
  dsimp only at pass
  split at pass
  · rename_i allow
    exact ⟨allow.2.1, fun z hz => (allow.2.2.1 z hz).1, pass⟩
  · contradiction

theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : pack st locals v q = some (next, ops)) :
    let xs := select st v q.roots
    xs.Nodup ∧ (∀ y ∈ q.roots, y ∈ xs) ∧ (∀ z ∈ xs, z ∈ q.roots ∨ z ∈ q.extra) ∧
    OK next ∧ ∃ k, execute Heap.step h ops = some k ∧ project k = next.table ∧ NoFuture k ∧
      (∀ z ∈ xs, Returned st.history.links st.env h next.env k z (q.base + z)) ∧
      (∀ z ∈ leaves v, z ∉ xs → ∃ s, st.env z = some s ∧
        k.data s = none ∧ k.epoch s = h.epoch s + 1) := by
  obtain ⟨allRoots, allowed, closeOK⟩ := checked pass
  obtain ⟨layout, _⟩ := Aggregate.checked closeOK
  obtain ⟨valid, _, k, ran, same, safe, freed, keptAll⟩ := Aggregate.close_sound ok wf proj closeOK
  refine ⟨layout.1.filter _, allRoots, allowed, valid, k, ran, same, safe, ?_, ?_⟩
  · intro z hz
    exact keptAll _ _ (List.mem_map_of_mem hz)
  · intro z localZ hidden
    apply freed z localZ
    simpa [fields, Function.comp_def] using hidden

-- 返回后仍沿用原依赖边，不能把旧关系擦掉来通过交接。
theorem edges (pass : pack st locals v q = some (next, ops)) :
    (c,p) ∈ next.history.links ↔ (c,p) ∈ st.history.links ∧ next.table.live c = true :=
  finish_edges (Aggregate.checked (checked pass).2.2).2.2

-- 只传入抵达 return 的直线前缀。局部名由该前缀生成，不能靠漏报整棵树来跳过清理。
def compile (st : State) (body : List Event) (v : Value) (q : Request) :
    Option (State × List Op) := do
  let mid ← scan st body
  let (_, head) ← lower st.env (body.map Event.instr)
  let (last, tail) ← pack mid (bindings (body.map Event.instr)) v q
  return (last, head ++ tail)

theorem erase {body : List Event} (pass : compile st body v q = some (next, ops)) :
    ∃ mid, scan st body = some mid ∧
      Aggregate.compile st body v (Deferred.unpack v) (fields mid v q) = some (next, ops) := by
  obtain ⟨mid, scanned, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_, _⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨mid, scanned, ?_⟩
  simpa [Aggregate.compile, scanned, lo, (checked done).2.2] using eq

-- 显式交接取 extra = []。推导出的局部依赖与结果实际包含的叶子逐名一致。
theorem explicit_exact {body : List Event} {mid : State}
    (declared : q.extra = []) (scanned : scan st body = some mid)
    (pass : compile st body v q = some (next, ops)) :
    ∀ z, z ∈ select mid v q.roots ↔ z ∈ q.roots := by
  obtain ⟨_, seen, rest⟩ := Option.bind_eq_some_iff.mp pass
  rw [scanned] at seen
  cases seen
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_, _⟩, done, _⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨included, allowed, _⟩ := checked done
  intro z
  exact ⟨fun hz => by simpa [declared] using allowed z hz, included z⟩

end SHITalgebra.Owner.ExportDeps
