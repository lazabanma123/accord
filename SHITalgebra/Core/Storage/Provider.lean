import SHITalgebra.Core.Storage.Creation
import SHITalgebra.Core.Storage.Arena

/-! 以稳定的分配器槽为实例句柄。把全局分配边接到若干独立的 Arena。
每座 Arena 有自己的存储域，释放只撤销它的子槽，不回退游标。 -/
namespace SHITalgebra.Owner.Provider
open Creation

abbrev Pool := Slot → Arena.State
abbrev Config := Slot → Arena.Config

structure Buffer where
  slot : Slot
  provider : Slot
  block : Storage.Block
  deriving DecidableEq, Repr

-- 对应关系按真实路径建立。不能拿候选边的并集来充当实际分配记录。
def Matches (st : State) (pool : Pool) : Prop :=
  ∀ s p, (pool p).store.table.live s = true ↔ (s,p) ∈ st.history.links

def Ready (cfg : Config) (pool : Pool) : Prop :=
  ∀ p, Arena.OK (cfg p) (pool p)

def Current (st : State) (pool : Pool) (b : Buffer) : Prop :=
  (b.slot, b.provider) ∈ st.history.links ∧ (pool b.provider).store.block b.slot = b.block

structure Request where
  name : Name
  slot : Slot
  initial : Nat
  via : Name
  size : Nat
  align : Nat

def Request.event (r : Request) := Event.alloc r.name r.slot r.initial .value r.via

-- 按分配当时解析出的实例调用一次 Arena.alloc，同时把该实例交给缓冲区。
def allocate (cfg : Config) (st : State) (pool : Pool) (r : Request) :
    Option (State × Pool × Buffer) := do
  guard (0 < r.size)
  let p ← st.env r.via
  let next ← step st r.event
  let a ← Arena.alloc (cfg p) (pool p) r.slot r.initial r.size r.align
  return (next, put pool p a, ⟨r.slot, p, a.store.block r.slot⟩)

-- release 不读取静态检查表。checkedRelease 额外核对参考模型中的存储块。
def release (pool : Pool) (b : Buffer) : Option Pool := do
  let out ← Arena.access (pool b.provider) (.slot b.slot) .free
  return put pool b.provider out

def checkedRelease (pool : Pool) (b : Buffer) : Option Pool :=
  if (pool b.provider).store.block b.slot = b.block then release pool b else none

variable {cfg : Config} {st next : State} {pool out : Pool} {b : Buffer} {r : Request}

theorem start (cfg : Config) (empty : st.history.links = []) :
    Ready cfg (fun p => Arena.start (cfg p)) ∧ Matches st (fun p => Arena.start (cfg p)) :=
  ⟨fun _ => Arena.start_ok _, by simp [Matches, Arena.start, empty]⟩

theorem allocated (ok : OK st) (ready : Ready cfg pool) (agree : Matches st pool)
    (pass : allocate cfg st pool r = some (next, out, b)) :
    OK next ∧ Ready cfg out ∧ Matches next out ∧ Current next out b ∧
    st.env r.via = some b.provider ∧ b.slot = r.slot ∧
    b.block.size = r.size ∧ 0 < b.block.size ∧
    (∀ p, p ≠ b.provider → out p = pool p) ∧
    ∀ p, (b.slot,p) ∈ next.history.links → p = b.provider := by
  by_cases pos : 0 < r.size
  case neg => simp [allocate, guard, pos, failure] at pass
  simp only [allocate, guard, pos, ↓reduceIte, pure_bind] at pass
  obtain ⟨p, via, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨m, made, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a, allocatedAt, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have good := (step_sound ok made).1
  obtain ⟨_, bound, _, _, links⟩ := alloc_origin made
  rw [via] at bound
  cases bound
  obtain ⟨valid, _, _, _, size, _⟩ := Arena.alloc_sound (ready p) allocatedAt
  have edge : (r.slot,p) ∈ next.history.links := by simp [links]
  unfold Matches at agree
  refine ⟨good, ?_, ?_, ⟨edge, by simp [put]⟩, via, rfl, size, by rwa [size],
    fun q ne => by simp [put, ne], fun q h => good.recorded.unique h edge⟩
  · intro q
    by_cases e : q = p
    · simpa [put, e] using valid
    · simpa [put, e] using ready q
  · intro s q
    by_cases e : q = p
    · subst q
      simp only [Arena.alloc] at allocatedAt
      split at allocatedAt
      · cases allocatedAt
        by_cases h : s = r.slot <;>
          simp [put, Storage.update, Arena.request, links, h, agree]
      · contradiction
    · simp [put, e, links, agree]

-- 对应成立时，重查存储块与直接路由返回完全相同的结果。
theorem erase_check (cur : Current st pool b) : checkedRelease pool b = release pool b := by
  simp [checkedRelease, cur.2]

theorem checked_iff (agree : Matches st pool) :
    (checkedRelease pool b).isSome = true ↔ Current st pool b := by
  by_cases same : (pool b.provider).store.block b.slot = b.block
  · cases live : (pool b.provider).store.table.live b.slot <;>
      simp [checkedRelease, same, release, Arena.access, Table.lookup, live, Current, ← agree _ _]
  · simp [checkedRelease, same, Current]

theorem wrong_instance {p : Slot} (ok : OK st) (agree : Matches st pool)
    (edge : (b.slot,p) ∈ st.history.links) (wrong : b.provider ≠ p) :
    release pool b = none := by
  have absent : (pool b.provider).store.table.live b.slot ≠ true :=
    fun h => wrong (ok.recorded.unique ((agree _ _).mp h) edge)
  simp [release, Arena.access, Table.lookup, absent]

-- 所有权交接只改名时，原实例与块的对应关系不变。
theorem handoff {locals : List Name} {fields : Bundle.Fields}
    (ok : OK st) (agree : Matches st pool) (cur : Current st pool b)
    (pass : finish st locals fields = some (next, [])) :
    Matches next pool ∧ Current next pool b := by
  have same : next.table = st.table := by
    obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_, ran, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases ran
    rfl
  have edge (s p : Slot) : (s,p) ∈ next.history.links ↔ (s,p) ∈ st.history.links := by
    rw [finish_edges pass, same]
    exact ⟨And.left, fun e => ⟨e, ok.recorded.child e⟩⟩
  exact ⟨fun s p => (agree s p).trans (edge s p).symm, (edge _ _).mpr cur.1, cur.2⟩

-- 一个生成的 F 对应原 Arena 的一次访问。release 的输入只有缓冲区和实例池。
theorem released {locals : List Name} {fields : Bundle.Fields}
    (ok : OK st) (ready : Ready cfg pool) (agree : Matches st pool) (cur : Current st pool b)
    (pass : finish st locals fields = some (next, [.use (.slot b.slot) .free])) :
    ∃ last, release pool b = some last ∧ checkedRelease pool b = some last ∧
      Ready cfg last ∧ Matches next last ∧
      (last b.provider).store.table.live b.slot = false ∧
      (last b.provider).cursor = (pool b.provider).cursor ∧
      (∀ p, p ≠ b.provider → last p = pool p) ∧ release last b = none := by
  have live := (agree _ _).mpr cur.1
  have existsOut : (Arena.access (pool b.provider) (.slot b.slot) .free).isSome = true := by
    simp [Arena.access, Table.lookup, live]
  obtain ⟨a, ran⟩ := Option.isSome_iff_exists.mp existsOut
  obtain ⟨good, _, cursor, _⟩ := Arena.access_sound (ready b.provider) ran
  have table : a.store.table = (pool b.provider).store.table.applyAt b.slot .free := by
    simp [Arena.access, Table.lookup, live] at ran
    subst a
    rfl
  have tab : next.table = st.table.applyAt b.slot .free := by
    obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_, run, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp [execute, Table.step, Table.lookup, ok.recorded.child cur.1] at run
    exact run.symm
  rw [erase_check cur]
  let last := put pool b.provider a
  have freed : (last b.provider).store.table.live b.slot = false := by
    simp [last, put, table, Table.applyAt]
  refine ⟨last, by simp [release, ran, last], by simp [release, ran, last], ?_, ?_, freed,
    by simpa [last, put] using cursor, fun q ne => by simp [last, put, ne], ?_⟩
  · intro q
    by_cases e : q = b.provider
    · simpa [last, put, e] using good
    · simpa [last, put, e] using ready q
  · intro s p
    rw [finish_edges pass]
    have alive (edge : (s,p) ∈ st.history.links) : st.table.live s = true :=
      ok.recorded.child edge
    by_cases eq : s = b.slot
    · subst s
      by_cases ep : p = b.provider
      · simp [ep, freed, tab, Table.applyAt, put]
      · have absent : (b.slot,p) ∉ st.history.links :=
          fun edge => ep (ok.recorded.unique edge cur.1)
        simp [last, put, ep, agree _ _, absent]
    · have same : (last p).store.table.live s = (pool p).store.table.live s := by
        by_cases ep : p = b.provider <;> simp [last, put, ep, table, Table.applyAt, eq]
      rw [same, agree, tab]
      simp only [Table.applyAt, put, eq, ↓reduceIte]
      exact ⟨fun edge => ⟨edge, alive edge⟩, And.left⟩
  · simp [release, Arena.access, Table.lookup, freed]

theorem location {c : Arena.Config} {a d : Arena.State} {s n size align : Nat}
    (pass : Arena.alloc c a s n size align = some d) :
    c.base + a.cursor ≤ (d.store.block s).base := by
  have pos := (Arena.alloc_iff.mp (Option.isSome_iff_exists.mpr ⟨d, pass⟩)).1
  have mono := (Arena.aligned c a pos).1
  simp only [Arena.alloc] at pass
  split at pass
  · cases pass
    simpa [Storage.update, Arena.request, put] using Nat.add_le_add_left mono c.base
  · contradiction

-- 同一实例内没有 reset 的立即复用。旧块非空，游标不回退，所以新块基址严格更大。
theorem stale_after_reuse {mid : State} {last : Pool} {fresh : Buffer}
    (ready : Ready cfg pool) (agree : Matches st pool) (cur : Current st pool b)
    (positive : 0 < b.block.size) (freed : release pool b = some out)
    (via : mid.env r.via = some b.provider) (slot : r.slot = b.slot)
    (again : allocate cfg mid out r = some (next,last,fresh)) :
    b.block.base < fresh.block.base ∧ checkedRelease last b = none := by
  have stop := ((ready b.provider).inside b.slot ((agree _ _).mpr cur.1)).2.1
  rw [cur.2] at stop
  obtain ⟨a, ran, eq⟩ := Option.bind_eq_some_iff.mp freed
  have cursor := (Arena.access_sound (ready b.provider) ran).2.2.1
  cases eq
  obtain ⟨_,_,res⟩ := Option.bind_eq_some_iff.mp again
  obtain ⟨p, source,res⟩ := Option.bind_eq_some_iff.mp res
  rw [via] at source
  cases source
  obtain ⟨_,_,res⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨d, made, final⟩ := Option.bind_eq_some_iff.mp res
  have low := location made
  simp [put, cursor] at low
  have diff : b.block.base < (d.store.block r.slot).base := by omega
  cases final
  refine ⟨diff, ?_⟩
  have ne : d.store.block b.slot ≠ b.block := by
    intro same
    rw [slot, same] at diff
    exact Nat.lt_irrefl _ diff
  simp [checkedRelease, put, ne]

-- 在同一实例复用同一槽时，未核对块的路径无法区分两个句柄。
theorem same_route {fresh : Buffer} (agree : Matches st pool) (cur : Current st pool fresh)
    (provider : b.provider = fresh.provider) (slot : b.slot = fresh.slot) :
    release pool b = release pool fresh ∧ (release pool b).isSome = true := by
  have pass := (checked_iff agree).mpr cur
  rw [erase_check cur] at pass
  have same : release pool b = release pool fresh := by simp only [release, provider, slot]
  exact ⟨same, same.symm ▸ pass⟩

end SHITalgebra.Owner.Provider
