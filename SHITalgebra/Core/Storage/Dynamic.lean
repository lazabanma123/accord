import SHITalgebra.Core.Storage.Provider

/-! 动态所有权容器。用一个栈给出可执行的见证。base 以下是调用者名字，
从 base 起的连续名字只在证明中代表栈内所有者。槽号与栈下标无关。 -/
namespace SHITalgebra.Owner.Dynamic
open Creation

structure Stack where
  state : State
  depth : Nat

def Member (base : Nat) (w : Stack) (s : Slot) : Prop :=
  ∃ z, base ≤ z ∧ w.state.env z = some s

-- 只收叶资源。分配器留在外层，便于独立清空栈。
structure OK (base : Nat) (w : Stack) : Prop where
  core : Creation.OK w.state
  dense : ∀ z, base ≤ z → ((w.state.env z).isSome = true ↔ z < base + w.depth)
  leaf : ∀ s, Member base w s → s ∉ w.state.history.allocators

variable {base x y : Nat} {w u : Stack} {s p : Slot}

theorem new {st : State} (ok : Creation.OK st) (vacant : ∀ z, base ≤ z → st.env z = none) :
    OK base ⟨st,0⟩ ∧ ∀ s, ¬ Member base ⟨st,0⟩ s := by
  have empty : ∀ s, ¬ Member base ⟨st,0⟩ s := by
    rintro _ ⟨z, hz, h⟩
    simp [vacant z hz] at h
  exact ⟨⟨ok, fun z hz => by simp [vacant z hz, Nat.not_lt.mpr hz],
    fun s h => (empty s h).elim⟩, empty⟩

theorem disjoint (ok : OK base w) (pub : x < base) (bound : w.state.env x = some s) :
    ¬ Member base w s := by
  rintro ⟨z,hz,h⟩
  exact Nat.not_lt_of_ge hz ((ok.core.owns.unique bound h) ▸ pub)

def push (base : Nat) (w : Stack) (x : Name) : Option Stack := do
  guard (x < base)
  let s ← w.state.env x
  guard (s ∉ w.state.history.allocators)
  let next ← step w.state (.move x (base + w.depth))
  return ⟨next, w.depth + 1⟩

-- 外层 none 是检查失败，内层 none 是成功弹出空栈的结果。
def pop (base : Nat) (w : Stack) (y : Name) : Option (Stack × Option Slot) :=
  match w.depth with
  | 0 => some (w, none)
  | n+1 => do
    guard (y < base)
    let s ← w.state.env (base + n)
    let next ← step w.state (.move (base + n) y)
    return (⟨next,n⟩, some s)

private theorem moved {st next : State} (ok : Creation.OK st)
    (src : st.env x = some s) (pass : step st (.move x y) = some next) :
    Creation.OK next ∧ next.history = st.history ∧ next.table = st.table ∧
    next.env x = none ∧ next.env y = some s ∧
    ∀ z, z ≠ x → z ≠ y → next.env z = st.env z := by
  have good := (step_sound ok pass).1
  cases dst : st.env y with
  | some r =>
    simp [step, History.record, Event.instr, evalWith, lower, resolve, src, dst] at pass
  | none =>
    have ran := move_unchanged Table.step st.table src dst
    simp [step, History.record, Event.instr, ran] at pass
    subst next
    exact ⟨good, rfl, rfl, (move_spec ok.owns src dst).2.2⟩

theorem pushed (ok : OK base w) (pass : push base w x = some u) :
    OK base u ∧ u.depth = w.depth + 1 ∧ u.state.history = w.state.history ∧
    u.state.table = w.state.table ∧ u.state.env x = none ∧
    (∀ z, z < base → z ≠ x → u.state.env z = w.state.env z) ∧
    ∃ r, w.state.env x = some r ∧ ¬ Member base w r ∧
      u.state.env (base + w.depth) = some r ∧
      ∀ t, Member base u t ↔ t = r ∨ Member base w t := by
  by_cases pub : x < base
  case neg => simp [push, guard, pub, failure] at pass
  simp only [push, guard, pub, ↓reduceIte, pure_bind] at pass
  obtain ⟨r, src, tail⟩ := Option.bind_eq_some_iff.mp pass
  by_cases leaf : r ∉ w.state.history.allocators
  case neg => simp [leaf, failure] at tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨next, ran, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨core, hist, tab, gone, top, keep⟩ := moved ok.core src ran
  have vacant : w.state.env (base + w.depth) = none := by
    simpa using ok.dense (base + w.depth) (by omega)
  have members (t) : Member base ⟨next,w.depth+1⟩ t ↔ t = r ∨ Member base w t := by
    constructor
    · rintro ⟨z,hz,h⟩
      change next.env z = some t at h
      by_cases e : z = base + w.depth
      · left; rw [e,top] at h; exact (Option.some.inj h).symm
      · exact .inr ⟨z,hz,(keep z (by omega) e).symm.trans h⟩
    · rintro (rfl | ⟨z,hz,h⟩)
      · exact ⟨_, Nat.le_add_right _ _, top⟩
      · have ne : z ≠ base + w.depth := by rintro rfl; simp [vacant] at h
        exact ⟨z,hz,(keep z (by omega) ne).trans h⟩
  refine ⟨⟨core,?_,?_⟩,rfl,hist,tab,gone,fun z hz ne => keep z ne (by omega),
    r,src,disjoint ok pub src,top,members⟩
  · intro z hz
    dsimp only
    by_cases e : z = base + w.depth
    · simp [e,top]
    rw [keep z (by omega) e, ok.dense z hz]
    omega
  · intro t mem
    dsimp only
    rw [hist]
    rcases (members t).mp mem with rfl|old
    · exact leaf
    · exact ok.leaf _ old

theorem twice (ok : OK base w) (pass : push base w x = some u) : push base u x = none := by
  have gone := (pushed ok pass).2.2.2.2.1
  by_cases h : x < base <;> simp [push, guard, h, gone, failure]

theorem empty_pop : pop base w y = some (u, none) ↔ w.depth = 0 ∧ u = w := by
  cases e : w.depth with
  | zero => simp [pop,e,eq_comm]
  | succ n =>
    simp only [pop, e]
    constructor
    · intro h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
    · simp

theorem popped (ok : OK base w) (pass : pop base w y = some (u, some s)) :
    OK base u ∧ w.depth = u.depth + 1 ∧ u.state.history = w.state.history ∧
    u.state.table = w.state.table ∧ u.state.env y = some s ∧ ¬ Member base u s ∧
    (∀ z, z < base → z ≠ y → u.state.env z = w.state.env z) ∧
    ∀ t, Member base w t ↔ t = s ∨ Member base u t := by
  cases h : w.depth with
  | zero => simp [pop,h] at pass
  | succ n =>
    by_cases pub : y < base
    case neg => simp [pop,h,guard,pub,failure] at pass
    simp only [pop,h,guard,pub,↓reduceIte,pure_bind] at pass
    obtain ⟨_,src,tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨next,ran,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨core,hist,tab,gone,dst,keep⟩ := moved ok.core src ran
    have members (t) : Member base w t ↔ t = s ∨ Member base ⟨next,n⟩ t := by
      constructor
      · rintro ⟨z,hz,e⟩
        by_cases top : z = base + n
        · left; rw [top,src] at e; exact (Option.some.inj e).symm
        · exact .inr ⟨z,hz,(keep z top (by omega)).trans e⟩
      · rintro (rfl | ⟨z,hz,e⟩)
        · exact ⟨_, Nat.le_add_right _ _, src⟩
        · change next.env z = some t at e
          have ne : z ≠ base + n := by rintro rfl; simp [gone] at e
          exact ⟨z,hz,(keep z ne (by omega)).symm.trans e⟩
    have good : OK base ⟨next,n⟩ := by
      refine ⟨core,?_,?_⟩
      · intro z hz
        dsimp only
        by_cases top : z = base + n
        · simp [top,gone]
        rw [keep z top (by omega),ok.dense z hz,h]
        omega
      · intro t mem
        dsimp only
        rw [hist]
        exact ok.leaf t ((members t).mpr (.inr mem))
    exact ⟨good,rfl,hist,tab,dst,disjoint good pub dst,
      fun z hz ne => keep z (by omega) ne,members⟩

-- 同一个句柄在两次移动中继续指向相同实际块，调用者改名不改变来源。
theorem roundtrip {v : Stack} {pool : Provider.Pool} {b : Provider.Buffer}
    (ok : OK base w) (bound : w.state.env x = some b.slot)
    (cur : Provider.Current w.state pool b)
    (add : push base w x = some u) (take : pop base u y = some (v, some s)) :
    s = b.slot ∧ v.state.env y = some b.slot ∧ Provider.Current v.state pool b ∧
    v.state.history = w.state.history ∧ v.state.table = w.state.table := by
  obtain ⟨mid,d,hist,tab,_,_,r,src,_,top,_⟩ := pushed ok add
  obtain ⟨_,_,hist',tab',dst,_⟩ := popped mid take
  rw [bound] at src
  cases src
  have same := hist'.trans hist
  simp only [pop,d] at take
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp take
  obtain ⟨_,atTop,tail⟩ := Option.bind_eq_some_iff.mp tail
  rw [top] at atTop
  cases atTop
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨rfl,dst,⟨by rw [same]; exact cur.1,cur.2⟩,same,tab'.trans tab⟩

-- 临时名字必须为空。每轮可以选不同的槽和分配器，节点数没有静态上限。
-- 合成单个节点往返与原实例释放。出口用实际弹出的槽号，无需另行假设出口 Current。
theorem roundtrip_release {v : Stack} {cfg : Provider.Config} {pool : Provider.Pool}
    {b : Provider.Buffer} {last : State} (ok : OK base w)
    (bound : w.state.env x = some b.slot) (cur : Provider.Current w.state pool b)
    (ready : Provider.Ready cfg pool) (agree : Provider.Matches w.state pool)
    (add : push base w x = some u) (take : pop base u y = some (v,some s))
    (exit : finish v.state [y] [] = some (last,[.use (.slot s) .free])) :
    ∃ out, Provider.release pool b = some out ∧ Provider.Matches last out ∧
      (out b.provider).store.table.live s = false ∧
      (∀ p, p ≠ b.provider → out p = pool p) ∧ Provider.release out b = none := by
  obtain ⟨rfl,_,current,hist,_⟩ := roundtrip ok bound cur add take
  have valid := (popped (pushed ok add).1 take).1.core
  have matchesNow : Provider.Matches v.state pool := by
    unfold Provider.Matches
    rw [hist]
    exact agree
  obtain ⟨out,ran,_,_,links,dead,_,same,twice⟩ :=
    Provider.released valid ready matchesNow current exit
  exact ⟨out,ran,links,dead,same,twice⟩

structure Request where
  slot : Slot
  initial : Nat
  via : Name
  deriving Repr

def grow (base : Nat) (w : Stack) (x : Name) (r : Request) : Option Stack := do
  guard (x < base ∧ r.via < base)
  let mid ← step w.state (.alloc x r.slot r.initial .value r.via)
  push base ⟨mid,w.depth⟩ x

theorem grown {r : Request} (ok : OK base w) (pass : grow base w x r = some u) :
    OK base u ∧ u.depth = w.depth + 1 ∧
    (∀ z, z < base → u.state.env z = w.state.env z) ∧
    (∀ t, Member base u t ↔ t = r.slot ∨ Member base w t) ∧
    ∃ a, w.state.env r.via = some a ∧
      u.state.history.links = (r.slot,a) :: w.state.history.links := by
  by_cases pub : x < base ∧ r.via < base
  case neg => simp [grow,guard,pub,failure] at pass
  obtain ⟨_,_,pass⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨mid,made,add⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨a,via,_,_,links⟩ := alloc_origin made
  obtain ⟨core,checked⟩ := step_sound ok.core made
  have env : w.state.env x = none ∧ mid.env = put w.state.env x (some r.slot) := by
    cases e : w.state.env x <;> simp [evalWith,lower,resolve,Event.instr,e] at checked
    obtain ⟨_,h⟩ := Option.bind_eq_some_iff.mp checked
    grind
  have allocs : mid.history.allocators = w.state.history.allocators := by
    obtain ⟨_,book,tail⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp [History.record,via] at book
    grind [History.add]
  have same (z : Nat) (hz : base ≤ z) : mid.env z = w.state.env z := by
    simp [env.2,put,show z ≠ x by omega]
  have mem (t : Slot) : Member base ⟨mid,w.depth⟩ t ↔ Member base w t := by
    exact ⟨fun ⟨z,hz,h⟩ => ⟨z,hz,(same z hz).symm.trans h⟩,
      fun ⟨z,hz,h⟩ => ⟨z,hz,(same z hz).trans h⟩⟩
  have valid : OK base ⟨mid,w.depth⟩ := by
    refine ⟨core, fun z hz => by simpa only [same z hz] using ok.dense z hz, ?_⟩
    intro t h
    change t ∉ mid.history.allocators
    rw [allocs]
    exact ok.leaf t ((mem t).mp h)
  obtain ⟨good,d,hist,_,gone,keep,t,src,_,_,members⟩ := pushed valid add
  change mid.env x = some t at src
  simp [env.2,put] at src
  subst t
  refine ⟨good,d,?_,fun z => by rw [members,mem],a,via,by rw [hist]; exact links⟩
  intro z hz
  by_cases e : z = x
  · exact e.symm ▸ (gone.trans env.1.symm)
  · rw [keep z hz e]
    simp [env.2,put,e]

def growAll (base : Nat) (w : Stack) (x : Name) : List Request → Option Stack
  | [] => some w
  | r :: rs => (grow base w x r).bind fun v => growAll base v x rs

theorem growth {rs : List Request} (ok : OK base w)
    (pass : growAll base w x rs = some u) :
    OK base u ∧ u.depth = w.depth + rs.length ∧
    (∀ z, z < base → u.state.env z = w.state.env z) ∧
    (∀ t, Member base u t ↔ t ∈ rs.map Request.slot ∨ Member base w t) ∧
    ∀ edge ∈ w.state.history.links, edge ∈ u.state.history.links := by
  induction rs generalizing w with
  | nil => cases pass; simp [ok]
  | cons r rs ih =>
    obtain ⟨v,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨mid,d,same,inside,_,_,links⟩ := grown ok first
    obtain ⟨good,len,env,members,edges⟩ := ih mid rest
    refine ⟨good,by rw [len,d,List.length_cons]; omega,
      fun z hz => (env z hz).trans (same z hz),?_,?_⟩
    · intro t
      rw [members,inside,List.map_cons,List.mem_cons]
      grind
    · intro e found
      exact edges e (by simp [links,found])

-- 任一通过检查的出口都必须保留活节点的所有分配祖先，包括刚刚弹出的节点。
theorem survives {h : Heap} {last : State} {locals : List Name} {fields : Bundle.Fields}
    {ops : List Op} (ok : OK base w) (wf : NoFuture h) (proj : project h = w.state.table)
    (pass : finish w.state locals fields = some (last,ops))
    (live : last.table.live s = true) (need : Bundle.Needs w.state.history.links s p) :
    last.table.live p = true := by
  have final := (finish_sound ok.core wf proj pass).1
  induction need with
  | self => exact live
  | parent _ edge ih =>
    exact final.recorded.valid ((finish_edges pass).mpr ⟨edge,ih⟩) ih

-- 尚有活子槽时，不允许直接撤销对应实例。
theorem blocked (ok : OK base w) (edge : (s,p) ∈ w.state.history.links) :
    Bundle.release w.state.history.links w.state.table (.use (.slot p) .free) = none := by
  have child := ok.core.recorded.child edge
  have parent := ok.core.recorded.valid edge child
  have ne := ok.core.recorded.distinct edge
  have bad : Bundle.valid w.state.history.links (w.state.table.applyAt p .free) ≠ true := by
    intro h
    have fail := (Bundle.valid_iff _ _).mp h edge (by simp [Table.applyAt,put,ne,child])
    simp [Table.applyAt,put] at fail
  simp [Bundle.release,Table.step,Table.lookup,parent,bad]

-- 清空容器，保留容器外部所有者。只枚举内部名字，不沿引用追踪。
def names (base n : Nat) := (List.range n).map fun i => base + i

def clear (base : Nat) (w : Stack) : Option Stack := do
  let (env,t) ← evalWith Table.step w.state.env w.state.table
    (cleanup w.state.env (names base w.depth))
  guard (Bundle.valid w.state.history.links t)
  return ⟨⟨env,t,w.state.history.retain t⟩,0⟩

private theorem named (ok : OK base w) (t : Slot) :
    localSlot w.state.env (names base w.depth) t ↔ Member base w t := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨_, Nat.le_add_right _ _, h⟩
  · rintro ⟨z,hz,h⟩
    have bound := (ok.dense z hz).mp (by simp [h])
    exact ⟨z,List.mem_map.mpr ⟨z-base,List.mem_range.mpr (by omega),Nat.add_sub_of_le hz⟩,h⟩

theorem cleared {h : Heap} (ok : OK base w) (wf : NoFuture h) (proj : project h = w.state.table) :
    ∃ v k, clear base w = some v ∧ OK base v ∧ v.depth = 0 ∧
      evalWith Heap.step w.state.env h (cleanup w.state.env (names base w.depth)) =
        some (v.state.env,k) ∧ project k = v.state.table ∧ NoFuture k ∧
      (∀ z, z < base → v.state.env z = w.state.env z) ∧
      (∀ t, Member base w t → k.data t = none ∧ k.epoch t = h.epoch t + 1) ∧
      (∀ t, ¬ Member base w t → k.data t = h.data t ∧ k.epoch t = h.epoch t) := by
  have owns := ok.core.owns
  rw [← proj] at owns
  obtain ⟨e,k,typed,ran,exit,final,safe⟩ := cleanup_spec (names base w.depth) wf owns
  have freed (t) (inside : Member base w t) := exit.freed t ((named ok t).mpr inside)
  have kept (t) (out : ¬ Member base w t) := exit.kept t (mt (named ok t).mp out)
  have subset (r) (hr : (project k).live r = true) : w.state.table.live r = true := by
    by_cases mem : Member base w r
    · simp [project,(freed r mem).1] at hr
    · rw [← proj]
      simpa only [project,(kept r mem).1] using hr
  have valid : Bundle.Valid w.state.history.links (project k) := by
    intro c p edge _
    have still := ok.core.recorded.current p (ok.core.recorded.provider edge)
    have out : ¬ Member base w p := fun mem => ok.leaf p mem (ok.core.recorded.provider edge)
    rw [← proj] at still
    simpa only [project,(kept p out).1] using still
  let st : State := ⟨e,project k,w.state.history.retain (project k)⟩
  have good : Creation.OK st := ⟨final,ok.core.recorded.retain subset valid⟩
  have vacant (z : Nat) (hz : base ≤ z) : st.env z = none := by
    change e z = none
    rw [exit.names]
    split
    · rfl
    · rename_i outside
      cases src : w.state.env z with
      | none => rfl
      | some t =>
        have bound := (ok.dense z hz).mp (by simp [src])
        exact (outside (List.mem_map.mpr ⟨z-base,List.mem_range.mpr (by omega),
          Nat.add_sub_of_le hz⟩)).elim
  refine ⟨⟨st,0⟩,k,?_,(new good vacant).1,rfl,ran,rfl,safe,?_,freed,kept⟩
  · rw [proj] at typed
    simp [clear,typed,guard,(Bundle.valid_iff _ _).mpr valid,st]
  · intro z hz
    have outside : z ∉ names base w.depth := by
      intro mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      omega
    exact (exit.names z).trans (by simp [outside])

-- 有限的外层契约。每个成员有一个实际的直接提供者，外层只记录候选上界。
def Covers (base : Nat) (w : Stack) (allowed : List Slot) : Prop :=
  ∀ t, Member base w t → ∃ a ∈ allowed, (t,a) ∈ w.state.history.links

def permitted (base : Nat) (env : Env) (allowed : List Slot) (r : Request) : Bool :=
  decide (r.via < base) && match env r.via with
  | none => false
  | some a => decide (a ∈ allowed)

variable {allowed : List Slot}

theorem push_summary (ok : OK base w) (prior : Covers base w allowed)
    (pass : push base w x = some u) (name : w.state.env x = some s)
    (edge : (s,p) ∈ w.state.history.links) (allowedParent : p ∈ allowed) :
    Covers base u allowed := by
  obtain ⟨_,_,hist,_,_,_,t,h,_,_,members⟩ := pushed ok pass
  rw [name] at h
  cases h
  intro r mem
  rw [hist]
  rcases (members r).mp mem with rfl|old
  · exact ⟨p,allowedParent,edge⟩
  · exact prior _ old

theorem summary {rs : List Request} (ok : OK base w) (prior : Covers base w allowed)
    (pass : growAll base w x rs = some u)
    (accepted : rs.all (permitted base w.state.env allowed) = true) : Covers base u allowed := by
  induction rs generalizing w with
  | nil => cases pass; exact prior
  | cons r rs ih =>
    obtain ⟨v,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨mid,_,same,inside,a,via,links⟩ := grown ok first
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. ▸ accepted)
    have accept : a ∈ allowed := by
      simp [permitted,via] at here
      exact here.2
    refine ih mid ?_ rest ?_
    · intro t mem
      rcases (inside t).mp mem with rfl | old
      · exact ⟨a,accept,by simp [links]⟩
      · obtain ⟨p,hp,e⟩ := prior t old
        exact ⟨p,hp,by simp [links,e]⟩
    · rw [List.all_eq_true] at later ⊢
      intro q mem
      have pub : q.via < base := of_decide_eq_true (Bool.and_eq_true_iff.mp (later q mem)).1
      simpa only [permitted,same q.via pub] using later q mem

theorem pop_summary (ok : OK base w) (prior : Covers base w allowed)
    (pass : pop base w y = some (u,some s)) :
    Covers base u allowed ∧ ∃ a ∈ allowed, (s,a) ∈ u.state.history.links ∧
      Bundle.release u.state.history.links u.state.table (.use (.slot a) .free) = none := by
  obtain ⟨good,_,hist,_,_,_,_,members⟩ := popped ok pass
  constructor
  · intro t h
    rw [hist]
    exact prior t ((members t).mpr (.inr h))
  · obtain ⟨a,ha,edge⟩ := prior s ((members s).mpr (.inl rfl))
    rw [← hist] at edge
    exact ⟨a,ha,edge,blocked good edge⟩

end SHITalgebra.Owner.Dynamic
