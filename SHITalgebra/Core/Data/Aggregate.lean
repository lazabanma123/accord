import SHITalgebra.Core.Storage.Creation

/-! 整体解构与匿名字段。以二元积编码多字段结构，变体只携带当前标签的载荷。
叶子引用已解析的内部所有者名。模式只决定哪些名字可以交给调用者。 -/
namespace SHITalgebra.Owner.Aggregate
open Bundle Creation

inductive Value where
  | plain
  | owned (x : Name)
  | pair (left right : Value)
  | variant (tag : Nat) (payload : Value)

inductive Pattern where
  | ignore
  | bind
  | pair (left right : Pattern)
  | variant (tag : Nat) (payload : Pattern)

def leaves : Value → List Name
  | .plain => []
  | .owned x => [x]
  | .pair a b => leaves a ++ leaves b
  | .variant _ v => leaves v

-- 通配符可以覆盖整个子树。匹配失败和成功但没有可见名字必须分开。
def visible : Value → Pattern → Option (List Name)
  | _, .ignore => some []
  | .plain, .bind => some []
  | .owned x, .bind => some [x]
  | .pair a b, .pair l r => do
    let xs ← visible a l
    let ys ← visible b r
    return xs ++ ys
  | .variant t v, .variant u p => if t = u then visible v p else none
  | _, _ => none

-- 只有仍由本作用域持有的名字进入解构。已移走的名字不能复活。
def covers (st : State) (locals : List Name) (v : Value) : Prop :=
  (leaves v).Nodup ∧
  (∀ x ∈ leaves v, x ∈ locals ∧ st.env x ≠ none) ∧
  (∀ x ∈ locals, st.env x = none ∨ x ∈ leaves v)

instance (st : State) (locals : List Name) (v : Value) : Decidable (covers st locals v) := by
  unfold covers
  infer_instance

def close (st : State) (locals : List Name) (v : Value) (pat : Pattern)
    (fields : Fields) : Option (State × List Op) := do
  let seen ← visible v pat
  if covers st locals v ∧ (∀ f ∈ fields, f.1 ∈ seen) then
    finish st locals fields
  else none

-- 块体与 Creation.compile 相同，局部名从实际指令收集，不依赖用户提交的字段清单。
def compile (st : State) (body : List Event) (v : Value) (pat : Pattern)
    (fields : Fields) : Option (State × List Op) := do
  let mid ← scan st body
  let (_, head) ← lower st.env (body.map Event.instr)
  let (last, tail) ← close mid (bindings (body.map Event.instr)) v pat fields
  return (last, head ++ tail)

variable {st next : State} {locals : List Name} {v : Value} {pat : Pattern}
  {fields : Fields} {ops : List Op} {h : Heap} {body : List Event}

theorem checked (pass : close st locals v pat fields = some (next, ops)) :
    covers st locals v ∧ (∃ seen, visible v pat = some seen ∧ ∀ f ∈ fields, f.1 ∈ seen) ∧
    finish st locals fields = some (next, ops) := by
  obtain ⟨seen, vis, gate⟩ := Option.bind_eq_some_iff.mp pass
  split at gate
  · exact ⟨‹_ ∧ _›.1, ⟨seen, vis, ‹_ ∧ _›.2⟩, gate⟩
  · contradiction

-- 改写为通配符只影响可见性。只要返回字段仍可见，整个出口及清理代码不变。
theorem change_pattern {other : Pattern} {seen : List Name}
    (pass : close st locals v pat fields = some (next, ops))
    (matchesOther : visible v other = some seen) (kept : ∀ f ∈ fields, f.1 ∈ seen) :
    close st locals v other fields = some (next, ops) := by
  obtain ⟨layout, _, done⟩ := checked pass
  simp [close, matchesOther, layout, done]
  exact fun a b => kept (a,b)

theorem ignore_all (pass : close st locals v pat [] = some (next, ops)) :
    close st locals v .ignore [] = some (next, ops) :=
  change_pattern pass (by cases v <;> rfl : visible v .ignore = some []) (by simp)

theorem erase (pass : compile st body v pat fields = some (next, ops)) :
    Creation.compile st body fields = some (next, ops) := by
  obtain ⟨mid, scanOK, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_, _⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  simpa [Creation.compile, scanOK, lo, (checked done).2.2] using eq

-- 分配依赖与字段的可见性无关。每条清理指令之后都要保留仍活着的子槽所需的父槽。
theorem prefix_sound {part : List Op} (ok : OK st) (wf : NoFuture h)
    (proj : project h = st.table) (pass : close st locals v pat fields = some (next, ops))
    (pre : part <+: ops) :
    ∃ k, execute Heap.step h part = some k ∧ Valid st.history.links (project k) ∧
      NoFuture k := by
  obtain ⟨suffix, rfl⟩ := pre
  obtain ⟨⟨_, _⟩, gen, rest⟩ := Option.bind_eq_some_iff.mp (checked pass).2.2
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have ran := (generate_sound ok.owns gen).1
  rw [← proj] at ran
  exact handoff_prefix wf ran

-- 可见但未交接的字段和匿名字段都必须清理。世代精确增加一，避免只证明终态为空。
def Discharged (v : Value) (fields : Fields) (st : State) (h k : Heap) : Prop :=
  ∀ x ∈ leaves v, x ∉ fields.map Prod.fst →
    ∃ s, st.env x = some s ∧ k.data s = none ∧ k.epoch s = h.epoch s + 1

theorem close_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : close st locals v pat fields = some (next, ops)) :
    OK next ∧ Origin st.env next.env locals fields ∧
    ∃ k, execute Heap.step h ops = some k ∧ project k = next.table ∧ NoFuture k ∧
      Discharged v fields st h k ∧
      ∀ x y, (x, y) ∈ fields → Returned st.history.links st.env h next.env k x y := by
  obtain ⟨layout, _, done⟩ := checked pass
  obtain ⟨ready, origin, k, ran, same, safe, returned⟩ := finish_sound ok wf proj done
  refine ⟨ready, origin, k, ran, same, safe, ?_, returned⟩
  obtain ⟨⟨_, _⟩, gen, rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨handover, cover, _⟩ := generate_sound ok.owns gen
  have owns := ok.owns
  rw [← proj] at handover owns
  obtain ⟨_, _, moved, _, exec, _, exit, _⟩ := handoff_sound wf owns handover
  rw [ran] at exec
  cases exec
  intro x hx stays
  obtain ⟨localName, bound⟩ := layout.2.1 x hx
  have inside := (cover x localName).resolve_left bound
  obtain ⟨s, atX⟩ := Option.ne_none_iff_exists'.mp bound
  obtain ⟨_, _, _, names, _⟩ := moveAll_sound owns moved
  exact ⟨s, atX, exit.freed s ⟨x, inside, by rw [names x inside, ite_eq_right stays, atX]⟩⟩

-- 只要一个未移交的本地叶子是返回资源的祖先，就不能通过。也覆盖多层分配器。
theorem no_escape {x y z : Name} {s p : Slot}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (field : (x, y) ∈ fields) (child : st.env x = some s)
    (needs : Needs st.history.links s p) (parent : st.env z = some p)
    (leaf : z ∈ leaves v) (stays : z ∉ fields.map Prod.fst) :
    close st locals v pat fields = none := by
  cases pass : close st locals v pat fields with
  | none => rfl
  | some result =>
    obtain ⟨last, code⟩ := result
    obtain ⟨_, _, k, _, _, _, freed, returned⟩ := close_sound ok wf proj pass
    obtain ⟨_, src, _, _, _, keep⟩ := returned x y field
    obtain ⟨_, atZ, gone, _⟩ := freed z leaf stays
    rw [child] at src
    rw [parent] at atZ
    cases src
    cases atZ
    have alive := (keep _ needs).1
    simp [project, gone] at alive

-- 省略名字不影响释放，也不能把隐去的字段偷偷转交给外层。
theorem hidden {x : Name} {seen : List Name}
    (pass : close st locals v pat fields = some (next, ops))
    (vis : visible v pat = some seen) (anon : x ∉ seen) : x ∉ fields.map Prod.fst := by
  obtain ⟨_, eq, allowed⟩ := (checked pass).2.1
  rw [vis] at eq
  cases eq
  intro mem
  obtain ⟨f, present, rfl⟩ := List.mem_map.mp mem
  exact anon (allowed f present)

-- 连接创建、解构和退出。中间堆来自实际执行的块体，清理的世代增量从这里计算。
theorem compile_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st body v pat fields = some (next, ops)) :
    OK next ∧ ∃ mid before k,
      scan st body = some mid ∧
      evalWith Heap.step st.env h (body.map Event.instr) = some (mid.env, before) ∧
      execute Heap.step h ops = some k ∧ project k = next.table ∧ NoFuture k ∧
      Discharged v fields mid before k ∧
      ∀ x y, (x, y) ∈ fields → Returned mid.history.links mid.env before next.env k x y := by
  obtain ⟨mid, scanned, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, head⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_, _⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨good, typed⟩ := scan_sound ok scanned
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, before, ran, same, safe⟩ := Owner.sound wf owns typed
  have runBody := ran
  cases exec : execute Heap.step h head <;> simp [evalWith, lo, exec] at ran
  obtain ⟨rfl, rfl⟩ := ran
  obtain ⟨ready, _, k, after, final, valid, gone, returned⟩ := close_sound good safe same done
  exact ⟨ready, mid, _, k, scanned, runBody, by rw [execute_append, exec]; exact after,
    final, valid, gone, returned⟩

theorem closed_empty (pass : compile {} body v pat [] = some (next, ops)) :
    ∃ k, SHITalgebra.run ops = some k ∧ ∀ s, k.data s = none :=
  Creation.closed_empty (erase pass)

-- 零次读写。任意内部名、槽号和初值都能直接生成 C F。
theorem unused (x : Name) (s : Slot) (n : Nat) :
    ∃ last, compile {} [.root x s n .value] (.owned x) .ignore [] =
      some (last, [.create s n, .use (.slot s) .free]) := by
  simp [compile, scan, step, History.record, History.add, Event.instr, evalWith, lower,
    resolve, empty, execute, Table.step, close, visible, covers, leaves, bindings,
    finish, generate, owners, put, valid, moveAll, cleanup, Table.lookup]

-- 入口有匹配的参考堆时，任意被通配符隐藏的局部祖先都阻止子资源单独返回。
theorem anonymous_dependency {x y z : Name} {s p : Slot} {seen : List Name}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (field : (x, y) ∈ fields) (child : st.env x = some s)
    (needs : Needs st.history.links s p) (parent : st.env z = some p)
    (leaf : z ∈ leaves v) (vis : visible v pat = some seen) (anon : z ∉ seen) :
    close st locals v pat fields = none := by
  cases pass : close st locals v pat fields with
  | none => rfl
  | some pair =>
    obtain ⟨last, code⟩ := pair
    have denied := no_escape (locals := locals) (pat := pat)
      ok wf proj field child needs parent leaf (hidden pass vis anon)
    rw [pass] at denied
    contradiction

theorem cf_closed (s : Slot) (n : Nat) :
    Closed [.create s n, .use (.slot s) .free] := by
  let mid : Table := {live := put (fun _ => false) s true}
  apply compose (a := [.create s n]) (b := [.use (.slot s) .free]) (m := mid)
  · rfl
  · have live : mid.live s = true := by simp [mid, put]
    have cleared : mid.applyAt s .free = {} := by
      apply (Table.mk.injEq ..).mpr
      constructor
      · funext r
        by_cases same : r = s <;> simp [mid, put, same]
      · funext r
        simp [mid]
    simp [Fragment, execute, Table.step, Table.lookup, live, cleared]

end SHITalgebra.Owner.Aggregate
