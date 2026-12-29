import SHITalgebra.Core.Storage.Dynamic

/-! 栈跨多轮操作的分配句柄。句柄取自 allocate 的返回值，移动只改变所有者。
清理时比较逐项核对存储块和直接调用原分配器两条路径。 -/
namespace SHITalgebra.Owner.Handles
open Provider

abbrev Saved := Slot → Option Buffer

structure Frame where
  stack : Dynamic.Stack
  pool : Pool
  saved : Saved

-- 只对当前依赖边索取句柄。弹到外层的资源仍有边，仍须保存它。
def Tracks (w : Frame) : Prop :=
  ∀ s p, (s,p) ∈ w.stack.state.history.links →
    ∃ b, w.saved s = some b ∧ b.slot = s ∧ b.provider = p ∧ Current w.stack.state w.pool b

structure OK (cfg : Config) (base : Nat) (w : Frame) : Prop where
  core : Dynamic.OK base w.stack
  ready : Ready cfg w.pool
  agree : Matches w.stack.state w.pool
  tracked : Tracks w
  backed : ∀ s, Dynamic.Member base w.stack s → ∃ p, (s,p) ∈ w.stack.state.history.links
  heap : ∃ h, NoFuture h ∧ project h = w.stack.state.table

variable {cfg : Config} {base : Nat} {w v : Frame}

def start (cfg : Config) (st : Creation.State) : Frame :=
  ⟨⟨st,0⟩,fun p => Arena.start (cfg p),fun _ => none⟩

theorem initial {st : Creation.State} {h : Heap} (cfg : Config)
    (core : Creation.OK st) (vacant : ∀ z, base ≤ z → st.env z = none)
    (empty : st.history.links = []) (wf : NoFuture h) (proj : project h = st.table) :
    OK cfg base (start cfg st) := by
  obtain ⟨good, no⟩ := Dynamic.new core vacant
  obtain ⟨ready, agree⟩ := Provider.start cfg empty
  exact ⟨good,ready,agree,by simp [Tracks,start,empty],fun s mem => (no s mem).elim,
    h,wf,proj⟩

theorem member (ok : OK cfg base w) {s : Slot} (mem : Dynamic.Member base w.stack s) :
    ∃ b, w.saved s = some b ∧ b.slot = s ∧ Current w.stack.state w.pool b := by
  obtain ⟨p,edge⟩ := ok.backed s mem
  obtain ⟨b,atS,slot,_,cur⟩ := ok.tracked s p edge
  exact ⟨b,atS,slot,cur⟩

def grow (cfg : Config) (base : Nat) (w : Frame) (r : Request) : Option Frame := do
  guard (r.name < base ∧ r.via < base)
  let (mid,pool,b) ← allocate cfg w.stack.state w.pool r
  let next ← Dynamic.push base ⟨mid,w.stack.depth⟩ r.name
  return ⟨next,pool,put w.saved b.slot (some b)⟩

private theorem other_blocks {st next : Creation.State} {pool out : Pool} {b : Buffer}
    {r : Request} (pass : allocate cfg st pool r = some (next,out,b))
    (s p : Slot) (ne : s ≠ r.slot) : (out p).store.block s = (pool p).store.block s := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,made,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp only [Arena.alloc] at made
  split at made
  · cases made
    by_cases e : p = a <;> simp [put,e,Storage.update,Arena.request,ne]
  · contradiction

private theorem creation {st next : Creation.State} {pool out : Pool} {b : Buffer}
    {r : Request} (made : allocate cfg st pool r = some (next,out,b)) :
    Creation.step st r.event = some next := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,work,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact work

private theorem push_table {a b : Dynamic.Stack} {x : Name}
    (pass : Dynamic.push base a x = some b) : b.state.table = a.state.table := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,move,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases dst : a.state.env (base + a.depth) <;>
    simp [Creation.step,Creation.History.record,Creation.Event.instr,evalWith,lower,resolve,
      src,dst,execute] at move
  subst_vars
  rfl

theorem grown {r : Request} (ok : OK cfg base w) (pass : grow cfg base w r = some v) :
    OK cfg base v ∧ v.stack.depth = w.stack.depth + 1 ∧
    (∀ z, z < base → v.stack.state.env z = w.stack.state.env z) ∧
    ∃ b, v.saved r.slot = some b ∧ b.slot = r.slot ∧
      Current v.stack.state v.pool b ∧ b.block.size = r.size ∧
      v.stack.state.history.links = (r.slot,b.provider) :: w.stack.state.history.links ∧
      ∀ s, s ≠ r.slot → v.saved s = w.saved s := by
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨mid,pool,b⟩,made,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨next,pushed,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,ready,agree,cur,via,slot,size,_⟩ := allocated ok.core.core ok.ready ok.agree made
  have work := creation made
  have added : Dynamic.grow base w.stack r.name ⟨r.slot,r.initial,r.via⟩ = some next :=
    Option.bind_eq_some_iff.mpr ⟨_,gate,Option.bind_eq_some_iff.mpr ⟨_,work,pushed⟩⟩
  obtain ⟨good,depth,outer,mem,a,bound,links⟩ := Dynamic.grown ok.core added
  obtain ⟨q,toQ,_,_,edges⟩ := Creation.alloc_origin work
  have same : next.state.history.links = mid.history.links := by
    rw [links,edges,Option.some.inj (bound.symm.trans toQ)]
  have fresh : Current next.state pool b := ⟨by rw [same]; exact cur.1,cur.2⟩
  have source : a = b.provider := Option.some.inj (bound.symm.trans via)
  refine ⟨⟨good,ready,?_,?_,?_,?_⟩,depth,outer,b,by simp [put,slot],slot,fresh,size,
    by rw [← source]; exact links,fun s ne => by simp [put,slot,ne]⟩
  · intro s p
    change _ ↔ (s,p) ∈ next.state.history.links
    rw [same]
    exact agree s p
  · intro s p edge
    change (s,p) ∈ next.state.history.links at edge
    by_cases e : s = r.slot
    · subst s
      have ep := good.core.recorded.unique edge (slot ▸ fresh.1 : (r.slot,b.provider) ∈ _)
      exact ⟨b,by simp [put,slot],slot,ep.symm,fresh⟩
    · rw [links] at edge
      have prior : (s,p) ∈ w.stack.state.history.links := (List.mem_cons.mp edge).resolve_left
        (fun pair => e (congrArg Prod.fst pair))
      obtain ⟨old,atS,os,op,oldCur⟩ := ok.tracked s p prior
      refine ⟨old,by simp [put,slot,e,atS],os,op,?_,?_⟩
      · change (old.slot,old.provider) ∈ next.state.history.links
        rw [links]
        exact List.mem_cons_of_mem _ oldCur.1
      · change (pool old.provider).store.block old.slot = old.block
        rw [other_blocks made _ _ (by rwa [os]),oldCur.2]
  · intro s inside
    change ∃ p, (s,p) ∈ next.state.history.links
    rw [links]
    rcases (mem s).mp inside with rfl | prior
    · exact ⟨a,List.mem_cons_self⟩
    · obtain ⟨p,edge⟩ := ok.backed s prior
      exact ⟨p,List.mem_cons_of_mem _ edge⟩
  · obtain ⟨h,wf,proj⟩ := ok.heap
    have typed := (Creation.step_sound ok.core.core work).2
    obtain ⟨⟨_,ops⟩,_,rest⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨t,ran,eq⟩ := Option.bind_eq_some_iff.mp rest
    have tab : next.state.table = mid.table := push_table pushed
    rw [← proj] at ran
    obtain ⟨k,_,final,safe⟩ := fragment_sound wf ran
    exact ⟨k,safe,final.trans ((congrArg Prod.snd (Option.some.inj eq)).trans tab.symm)⟩


-- 用同一份句柄清单分别执行带核对和不带核对的清理。
def drain (free : Pool → Buffer → Option Pool) (saved : Saved) (pool : Pool) :
    List Slot → Option Pool
  | [] => some pool
  | s :: ss => do
    let b ← saved s
    let next ← free pool b
    drain free saved next ss

private theorem one {pool : Pool} {b : Buffer} (ready : Ready cfg pool)
    (live : (pool b.provider).store.table.live b.slot = true)
    (unique : ∀ p, (pool p).store.table.live b.slot = true → p = b.provider) :
    ∃ out, release pool b = some out ∧ Ready cfg out ∧
      (∀ p s, (out p).store.table.live s = true ↔
        (pool p).store.table.live s = true ∧ s ≠ b.slot) ∧
      (∀ p, (out p).store.block = (pool p).store.block) ∧
      (∀ p, (out p).cursor = (pool p).cursor) := by
  have can : (Arena.access (pool b.provider) (.slot b.slot) .free).isSome = true := by
    simp [Arena.access,Table.lookup,live]
  obtain ⟨a,ran⟩ := Option.isSome_iff_exists.mp can
  obtain ⟨good,_,cursor,_⟩ := Arena.access_sound (ready _) ran
  have facts : a.store.table = (pool b.provider).store.table.applyAt b.slot .free ∧
      a.store.block = (pool b.provider).store.block := by
    simp [Arena.access,Table.lookup,live] at ran
    subst a
    exact ⟨rfl,rfl⟩
  refine ⟨put pool b.provider a,by simp [release,ran],?_,?_,?_,?_⟩
  · intro p
    by_cases e : p = b.provider
    · simpa [put,e] using good
    · simpa [put,e] using ready p
  · intro p s
    by_cases e : p = b.provider
    · by_cases eq : s = b.slot <;> simp [put,e,facts.1,Table.applyAt,eq]
    · simp only [put,e,↓reduceIte]
      exact ⟨fun l => ⟨l,fun eq => e (unique p (eq ▸ l))⟩,And.left⟩
  · intro p
    by_cases e : p = b.provider <;> simp [put,e,facts.2]
  · intro p
    by_cases e : p = b.provider <;> simp [put,e,cursor]

-- 归纳过程中，前面的 F 不得使后一个句柄失效。
private theorem batch {slots : List Slot} (distinct : slots.Nodup) {pool : Pool}
    (ready : Ready cfg pool) (saved : Saved)
    (cur : ∀ s ∈ slots, ∃ b, saved s = some b ∧ b.slot = s ∧
      (pool b.provider).store.block s = b.block ∧
      (pool b.provider).store.table.live s = true ∧
      ∀ p, (pool p).store.table.live s = true → p = b.provider) :
    ∃ out, drain release saved pool slots = some out ∧
      drain checkedRelease saved pool slots = some out ∧ Ready cfg out ∧
      (∀ p s, (out p).store.table.live s = true ↔
        (pool p).store.table.live s = true ∧ s ∉ slots) ∧
      (∀ p, (out p).store.block = (pool p).store.block) ∧
      (∀ p, (out p).cursor = (pool p).cursor) := by
  induction slots generalizing pool with
  | nil => exact ⟨pool,rfl,rfl,ready,by simp,fun _ => rfl,fun _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨b,src,slot,block,live,unique⟩ := cur s List.mem_cons_self
    subst s
    obtain ⟨mid,freed,good,alive,same,pos⟩ := one ready live unique
    have check : checkedRelease pool b = some mid := by simp [checkedRelease,block,freed]
    obtain ⟨out,ran,verified,valid,kept,blocks,cursors⟩ := ih rest good (by
      intro t mem
      obtain ⟨x,atT,hx,loc,on,only⟩ := cur t (List.mem_cons_of_mem _ mem)
      exact ⟨x,atT,hx,by rw [same,loc],(alive _ _).mpr ⟨on,fun eq => off (eq ▸ mem)⟩,
        fun p l => only p ((alive _ _).mp l).1⟩)
    refine ⟨out,by simp [drain,src,freed,ran],by simp [drain,src,check,verified],valid,?_,
      fun p => (blocks p).trans (same p),fun p => (cursors p).trans (pos p)⟩
    intro p t
    simp [kept,alive,and_assoc]


-- 保留下方 keep 个元素。上方的名字区间恰好又是一个 Dynamic.Stack。
def suffix (a : Dynamic.Stack) (keep : Nat) : Dynamic.Stack :=
  ⟨a.state,a.depth - keep⟩

def removed (a after : Dynamic.Stack) : List Slot :=
  a.state.history.created.filter fun s => !after.state.table.live s

def trim (free : Pool → Buffer → Option Pool) (base : Nat) (w : Frame) (keep : Nat) :
    Option Frame := do
  guard (keep ≤ w.stack.depth)
  let after ← Dynamic.clear (base + keep) (suffix w.stack keep)
  let pool ← drain free w.saved w.pool (removed w.stack after)
  return ⟨⟨after.state,keep⟩, pool, fun s => if after.state.table.live s then w.saved s else none⟩

private theorem cleared_shape {a after : Dynamic.Stack} {limit : Nat}
    (pass : Dynamic.clear limit a = some after) :
    after.state.history = a.state.history.retain after.state.table := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rfl

-- 无论是否逐项核对，未退出作用域的存储都保留原来的句柄与分配边。
theorem retained {free : Pool → Buffer → Option Pool} {keep : Nat} {b : Buffer}
    (pass : trim free base w keep = some v) (live : v.stack.state.table.live b.slot = true)
    (edge : (b.slot,b.provider) ∈ w.stack.state.history.links) (saved : w.saved b.slot = some b) :
    (b.slot,b.provider) ∈ v.stack.state.history.links ∧ v.saved b.slot = some b := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨a,cleared,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  change a.state.table.live b.slot = true at live
  change (b.slot,b.provider) ∈ a.state.history.links ∧ _
  rw [cleared_shape cleared]
  exact ⟨List.mem_filter.mpr ⟨edge,live⟩,(ite_eq_left live).trans saved⟩

theorem trimmed (ok : OK cfg base w) {keep : Nat} (le : keep ≤ w.stack.depth) :
    ∃ v, trim release base w keep = some v ∧ trim checkedRelease base w keep = some v ∧
      OK cfg base v ∧ v.stack.depth = keep ∧
      (∀ z, z < base + keep → v.stack.state.env z = w.stack.state.env z) ∧
      (∀ s, s ∈ removed w.stack v.stack ↔
        Dynamic.Member (base + keep) (suffix w.stack keep) s) ∧
      (∀ s, s ∈ removed w.stack v.stack → v.saved s = none ∧
        ∀ p, (v.pool p).store.table.live s = false) ∧
      (∀ p, (v.pool p).cursor = (w.pool p).cursor) ∧
      (∀ p, (v.pool p).store.block = (w.pool p).store.block) ∧
      (∀ p s, (v.pool p).store.table.live s = true → (w.pool p).store.table.live s = true) := by
  have sub : Dynamic.OK (base + keep) (suffix w.stack keep) := by
    refine ⟨ok.core.core,?_,?_⟩
    · intro z hz
      simp only [suffix,ok.core.dense z (by omega)]
      omega
    · rintro s ⟨z,hz,src⟩
      exact ok.core.leaf s ⟨z,by omega,src⟩
  obtain ⟨h,wf,proj⟩ := ok.heap
  obtain ⟨a,k,pass,empty,depth,_,aligned,safe,outer,freed,kept⟩ :=
    Dynamic.cleared sub wf proj
  have hist : a.state.history = w.stack.state.history.retain a.state.table :=
    cleared_shape (a := suffix w.stack keep) pass
  have outside (s) (prior : w.stack.state.table.live s = true) :
      a.state.table.live s = true ↔ ¬ Dynamic.Member (base + keep) (suffix w.stack keep) s := by
    rw [← aligned]
    constructor
    · intro on mem
      simp [project,(freed s mem).1] at on
    · intro off
      rw [← proj] at prior
      simpa only [project,(kept s off).1] using prior
  have lost (s) : s ∈ removed w.stack a ↔ Dynamic.Member (base + keep) (suffix w.stack keep) s := by
    simp only [removed,List.mem_filter,ok.core.core.recorded.cover,Bool.not_eq_true']
    constructor
    · rintro ⟨live,dead⟩
      exact Classical.byContradiction fun off => by
        have on := (outside s live).mpr off
        simp [dead] at on
    · rintro ⟨z,hz,src⟩
      have live := (ok.core.core.owns.cover s).mpr ⟨z,src⟩
      exact ⟨live,Bool.eq_false_iff.mpr (fun on => (outside s live).mp on ⟨z,hz,src⟩)⟩
  have once : (removed w.stack a).Nodup :=
    List.Pairwise.filter _ ok.core.core.recorded.once
  obtain ⟨out,ran,verified,ready,alive,blocks,pos⟩ := batch once ok.ready w.saved (by
    intro s mem
    obtain ⟨z,hz,src⟩ := (lost s).mp mem
    obtain ⟨b,atS,slot,cur⟩ := member ok (s := s) ⟨z,by omega,src⟩
    subst s
    exact ⟨b,atS,rfl,cur.2,(ok.agree _ _).mpr cur.1,
      fun p on => ok.core.core.recorded.unique ((ok.agree _ _).mp on) cur.1⟩)
  let final : Dynamic.Stack := ⟨a.state,keep⟩
  let saved : Saved := fun s => if a.state.table.live s then w.saved s else none
  have link (s p) : (s,p) ∈ a.state.history.links ↔
      (s,p) ∈ w.stack.state.history.links ∧ a.state.table.live s = true := by
    rw [hist]
    exact List.mem_filter
  have prior (s) (mem : Dynamic.Member base final s) : Dynamic.Member base w.stack s := by
    obtain ⟨z,hz,atZ⟩ := mem
    have bound : z < base + keep := by
      apply Nat.lt_of_not_ge
      intro ge
      have on := (empty.dense z ge).mp (Option.isSome_iff_exists.mpr ⟨s,atZ⟩)
      omega
    exact ⟨z,hz,(outer z bound).symm.trans atZ⟩
  have good : Dynamic.OK base final := by
    refine ⟨empty.core,?_,?_⟩
    · intro z hz
      change (a.state.env z).isSome = true ↔ z < base + keep
      by_cases low : z < base + keep
      · rw [outer z low]
        exact ⟨fun _ => low,(fun _ => (ok.core.dense z hz).mpr (by omega))⟩
      · rw [empty.dense z (by omega),depth,Nat.add_zero]
    · intro s mem
      change s ∉ a.state.history.allocators
      rw [hist]
      exact fun e => ok.core.leaf s (prior s mem) (List.mem_filter.mp e).1
  refine ⟨⟨final,out,saved⟩,by simp [trim,guard,le,pass,ran,final,saved],
    by simp [trim,guard,le,pass,verified,final,saved],
    ⟨good,ready,?_,?_,?_,k,safe,aligned⟩,rfl,outer,lost,?_,pos,blocks,
    fun p s on => ((alive p s).mp on).1⟩
  · intro s p
    change (out p).store.table.live s = true ↔ (s,p) ∈ a.state.history.links
    rw [alive,ok.agree,lost,link]
    exact and_congr_right fun edge => (outside s (ok.core.core.recorded.child edge)).symm
  · intro s p edge
    obtain ⟨old,on⟩ := (link s p).mp edge
    obtain ⟨b,atS,slot,via,cur⟩ := ok.tracked s p old
    refine ⟨b,by simp [saved,on,atS],slot,via,?_,(blocks b.provider ▸ cur.2)⟩
    rw [slot,via]
    exact edge
  · intro s mem
    obtain ⟨p,edge⟩ := ok.backed s (prior s mem)
    obtain ⟨z,_,src⟩ := mem
    exact ⟨p,(link s p).mpr ⟨edge,(empty.core.owns.cover s).mpr ⟨z,src⟩⟩⟩
  · intro s mem
    have off : a.state.table.live s = false := by
      rw [← aligned]
      simp [project,(freed s ((lost s).mp mem)).1]
    refine ⟨by simp [saved,off],fun p => Bool.eq_false_iff.mpr ?_⟩
    exact fun on => ((alive p s).mp on).2 mem


-- 所有者名可以在栈内外迁移。压回栈的值必须有存储来源。
def takeTop (base : Nat) (w : Frame) (x : Name) : Option Frame := do
  let (next,some _) ← Dynamic.pop base w.stack x | none
  return {w with stack := next}

def pushBack (base : Nat) (w : Frame) (x : Name) : Option Frame := do
  let s ← w.stack.state.env x
  guard (w.stack.state.history.links.any (fun e => e.1 == s))
  let next ← Dynamic.push base w.stack x
  return {w with stack := next}

private theorem moved (ok : OK cfg base w) {a : Dynamic.Stack}
    (core : Dynamic.OK base a) (hist : a.state.history = w.stack.state.history)
    (tab : a.state.table = w.stack.state.table)
    (sources : ∀ s, Dynamic.Member base a s → ∃ p, (s,p) ∈ w.stack.state.history.links) :
    OK cfg base {w with stack := a} := by
  obtain ⟨h,wf,proj⟩ := ok.heap
  refine ⟨core,ok.ready,?_,?_,?_,h,wf,proj.trans tab.symm⟩
  · simpa only [Matches,hist] using ok.agree
  · simpa only [Tracks,Current,hist] using ok.tracked
  · simpa only [hist] using sources

theorem taken {x : Name} (ok : OK cfg base w) (pass : takeTop base w x = some v) :
    OK cfg base v ∧ ∃ b, v.stack.state.env x = some b.slot ∧
      v.saved b.slot = some b ∧ Current v.stack.state v.pool b := by
  obtain ⟨⟨a,s⟩,pop,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases s with
  | none => contradiction
  | some t =>
    cases eq
    obtain ⟨good,_,hist,tab,dst,_,_,members⟩ := Dynamic.popped ok.core pop
    obtain ⟨b,src,slot,cur⟩ := member ok ((members t).mpr (.inl rfl))
    refine ⟨moved ok good hist tab (fun s m => ok.backed s ((members s).mpr (.inr m))),
      b,by simp [slot,dst],by simp [slot,src],?_⟩
    simpa only [Current,hist] using cur

theorem pushed {x : Name} (ok : OK cfg base w) (pass : pushBack base w x = some v) :
    OK cfg base v := by
  obtain ⟨s,src,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,add,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨good,_,hist,tab,_,_,_,bound,_,_,members⟩ := Dynamic.pushed ok.core add
  cases src.symm.trans bound
  apply moved ok good hist tab
  intro t inside
  rcases (members t).mp inside with rfl | prior
  · by_cases has : w.stack.state.history.links.any (fun e => e.1 == t) = true
    · obtain ⟨⟨c,p⟩,edge,same⟩ := List.any_eq_true.mp has
      simp at same
      exact ⟨p,same ▸ edge⟩
    · simp [guard,has,failure] at gate
  · exact ok.backed t prior

inductive Action where
  | grow (r : Request)
  | takeTop (x : Name)
  | pushBack (x : Name)
  | trim (keep : Nat)

def step (free : Pool → Buffer → Option Pool) (cfg : Config) (base : Nat) (w : Frame) :
    Action → Option Frame
  | .grow r => grow cfg base w r
  | .takeTop x => takeTop base w x
  | .pushBack x => pushBack base w x
  | .trim keep => trim free base w keep

def run (free : Pool → Buffer → Option Pool) (cfg : Config) (base : Nat) (w : Frame) :
    List Action → Option Frame
  | [] => some w
  | a :: rest => (step free cfg base w a).bind fun u => run free cfg base u rest

theorem single (ok : OK cfg base w) (a : Action) :
    step release cfg base w a = step checkedRelease cfg base w a ∧
    ∀ u, step release cfg base w a = some u → OK cfg base u := by
  cases a with
  | grow _ => exact ⟨rfl,fun _ pass => (grown ok pass).1⟩
  | takeTop _ => exact ⟨rfl,fun _ pass => (taken ok pass).1⟩
  | pushBack _ => exact ⟨rfl,fun _ pass => pushed ok pass⟩
  | trim n =>
    by_cases le : n ≤ w.stack.depth
    · obtain ⟨u,plain,checked,good,_⟩ := trimmed ok le
      simp [step,plain,checked,good]
    · simp [step,trim,guard,le,failure]

-- 同时比较成功和拒绝。即使中途再次占用刚释放的槽，后面的 F 也取到新句柄。
theorem sound (ok : OK cfg base w) (xs : List Action) :
    run release cfg base w xs = run checkedRelease cfg base w xs ∧
    ∀ u, run release cfg base w xs = some u → OK cfg base u := by
  induction xs generalizing w with
  | nil => simp [run,ok]
  | cons a rest ih =>
    obtain ⟨same,post⟩ := single ok a
    simp only [run,← same]
    cases pass : step release cfg base w a with
    | none => simp
    | some u => exact ih (post u pass)

theorem final_cleanup {xs : List Action} (ok : OK cfg base w)
    (ran : run release cfg base w xs = some v) :
    ∃ u, trim release base v 0 = some u ∧ trim checkedRelease base v 0 = some u ∧
      OK cfg base u ∧ u.stack.depth = 0 ∧
      (∀ z, z < base → u.stack.state.env z = v.stack.state.env z) ∧
      ∀ s, Dynamic.Member base v.stack s →
        u.saved s = none ∧ ∀ p, (u.pool p).store.table.live s = false := by
  obtain ⟨u,plain,checked,good,depth,outer,lost,off,_⟩ :=
    trimmed ((sound ok xs).2 v ran) (Nat.zero_le _)
  exact ⟨u,plain,checked,good,depth,outer,fun s m => off s ((lost s).mpr m)⟩


-- 同一 Arena 的游标不回退。即使再次分配同一槽，新的块也只能在旧基址之后。
def Past (cfg : Config) (pool : Pool) (b : Buffer) : Prop :=
  b.block.base < (cfg b.provider).base + (pool b.provider).cursor ∧
  ((pool b.provider).store.table.live b.slot = true →
    b.block.base < ((pool b.provider).store.block b.slot).base)

private theorem advance {st next : Creation.State} {pool out : Pool} {r : Request}
    {old fresh : Buffer} (ready : Ready cfg pool) (past : Past cfg pool old)
    (made : allocate cfg st pool r = some (next,out,fresh)) : Past cfg out old := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,alloc,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  by_cases hit : old.provider = p
  · subst p
    have mono := (Arena.alloc_sound (ready _) alloc).2.2.1
    simp only [Past,put,↓reduceIte]
    refine ⟨Nat.lt_of_lt_of_le past.1 (Nat.add_le_add_left mono _),?_⟩
    by_cases same : old.slot = r.slot
    · rw [same]
      exact fun _ => Nat.lt_of_lt_of_le past.1 (location alloc)
    · simp only [Arena.alloc] at alloc
      split at alloc
      · cases alloc
        simpa [Storage.update,Arena.request,put,same] using past.2
      · contradiction
  · simpa [Past,put,hit] using past

theorem preserve {old : Buffer} (ok : OK cfg base w) (past : Past cfg w.pool old)
    {a : Action} (pass : step release cfg base w a = some v) : Past cfg v.pool old := by
  cases a with
  | grow r =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_,_⟩,made,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact advance ok.ready past made
  | takeTop x =>
    obtain ⟨⟨_,s⟩,_,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases s <;> cases eq
    exact past
  | pushBack x =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact past
  | trim n =>
    by_cases le : n ≤ w.stack.depth
    · obtain ⟨u,ran,_,_,_,_,_,_,pos,blocks,subset⟩ := trimmed ok le
      cases ran.symm.trans pass
      exact ⟨by rw [pos]; exact past.1,fun on => by rw [blocks]; exact past.2 (subset _ _ on)⟩
    · simp [step,trim,guard,le,failure] at pass

private theorem future {old : Buffer} (ok : OK cfg base w) (past : Past cfg w.pool old)
    {xs : List Action} (pass : run release cfg base w xs = some v) : Past cfg v.pool old := by
  induction xs generalizing w with
  | nil => cases pass; exact past
  | cons a rest ih =>
    obtain ⟨u,ran,tail⟩ := Option.bind_eq_some_iff.mp pass
    exact ih ((single ok a).2 u ran) (preserve ok past ran) tail

-- 旧句柄只用于反例探测。直接 release 没有检查块，不能用它探测旧实例。
theorem stale_forever {old : Buffer} {keep : Nat} {u : Frame} {xs : List Action}
    (ok : OK cfg base w) (cur : Current w.stack.state w.pool old)
    (positive : 0 < old.block.size)
    (inside : Dynamic.Member (base + keep) (suffix w.stack keep) old.slot)
    (trimmedAt : trim release base w keep = some u) (later : run release cfg base u xs = some v) :
    checkedRelease v.pool old = none ∧
      ((v.pool old.provider).store.table.live old.slot = true →
        old.block.base < ((v.pool old.provider).store.block old.slot).base) := by
  have le : keep ≤ w.stack.depth := by
    apply Nat.le_of_not_gt
    intro lt
    simp [trim,guard,Nat.not_le.mpr lt,failure] at trimmedAt
  obtain ⟨_,ran,_,good,_,_,lost,off,pos,_⟩ := trimmed ok le
  cases ran.symm.trans trimmedAt
  have stop := ((ok.ready _).inside old.slot ((ok.agree _ _).mpr cur.1)).2.1
  rw [cur.2] at stop
  have dead := (off old.slot ((lost old.slot).mpr inside)).2 old.provider
  have past := future good (old := old) ⟨by rw [pos]; omega,by simp [dead]⟩ later
  refine ⟨?_,past.2⟩
  have final := (sound good xs).2 v later
  cases found : checkedRelease v.pool old with
  | none => rfl
  | some out =>
    have current := (checked_iff final.agree).mp (Option.isSome_iff_exists.mpr ⟨out,found⟩)
    have diff := past.2 ((final.agree _ _).mpr current.1)
    rw [current.2] at diff
    exact (Nat.lt_irrefl _ diff).elim

end SHITalgebra.Owner.Handles
