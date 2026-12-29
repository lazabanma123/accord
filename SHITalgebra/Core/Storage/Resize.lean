import SHITalgebra.Core.Storage.Handles

/-! 连续缓冲区的扩容。元素是不可复制的独立叶资源，用稳定的槽号表示。
一格占一个存储单位。名字 base+i 属于逻辑元素，缓冲区本身另占栈顶。 -/
namespace SHITalgebra.Owner.Resize
open Provider

structure Vec where
  frame : Handles.Frame
  cells : List Slot
  storage : Slot
  capacity : Nat

structure OK (cfg : Config) (base : Nat) (v : Vec) : Prop where
  frame : Handles.OK cfg base v.frame
  depth : v.frame.stack.depth = v.cells.length + 1
  bound : v.cells.length ≤ v.capacity
  positive : 0 < v.capacity
  unique : v.cells.Nodup
  owner : ∀ i s, v.cells[i]? = some s → v.frame.stack.state.env (base+i) = some s
  top : v.frame.stack.state.env (base+v.cells.length) = some v.storage
  size : ∃ b, v.frame.saved v.storage = some b ∧ b.slot = v.storage ∧ b.block.size = v.capacity

-- 只在所有权模型中表示已初始化的格。移动时从源头移除一项，追加到目标末尾。
structure Progress where
  dst : List Slot
  src : List Slot
  deriving DecidableEq, Repr

def advance : Nat → Progress → Progress
  | n+1, ⟨ys,x::xs⟩ => advance n ⟨ys ++ [x],xs⟩
  | _, state => state

theorem progress (n : Nat) (p : Progress) :
    (advance n p).dst ++ (advance n p).src = p.dst ++ p.src ∧
    (advance n p).src.length = p.src.length - n := by
  induction n generalizing p with
  | zero => simp [advance]
  | succ n ih =>
    obtain ⟨ys,_|⟨x,xs⟩⟩ := p
    · simp [advance]
    · obtain ⟨seq,len⟩ := ih ⟨ys ++ [x],xs⟩
      simp only [advance,seq,len,List.append_assoc,List.singleton_append,List.length_cons]
      exact ⟨trivial,by simp⟩

variable {cfg : Config} {base : Nat} {v : Vec} {r : Request}

-- 每个中间状态都只有一份所有权，剩余源区和已初始化目标区没有共同元素。
theorem linear (ok : OK cfg base v) (n cap : Nat) (room : v.capacity < cap) :
    let p := advance n ⟨[],v.cells⟩
    p.dst ++ p.src = v.cells ∧ (p.dst ++ p.src).Nodup ∧
    (∀ s ∈ p.dst, s ∉ p.src) ∧ p.dst.length < cap := by
  let p := advance n ⟨[],v.cells⟩
  have same : p.dst ++ p.src = v.cells := (progress n ⟨[],v.cells⟩).1
  have once : (p.dst ++ p.src).Nodup := by rw [same]; exact ok.unique
  have len := congrArg List.length same
  rw [List.length_append] at len
  have fit := ok.bound
  refine ⟨same,once,?_,show p.dst.length < cap by omega⟩
  intro s left right
  exact (List.pairwise_append.mp once).2.2 s left s right rfl

theorem moved (xs : List Slot) : advance xs.length ⟨[],xs⟩ = ⟨xs,[]⟩ := by
  obtain ⟨seq,len⟩ := progress xs.length ⟨[],xs⟩
  cases h : advance xs.length ⟨[],xs⟩ with
  | mk ys zs =>
    rw [h] at seq len
    simp at len
    subst zs
    simp at seq
    subst ys
    rfl

-- 检查临时名、目标槽、分配器和容量请求。只有空间不足属于运行时错误。
def validate (base : Nat) (v : Vec) (r : Request) : Option Slot := do
  let p ← v.frame.stack.state.env r.via
  guard (r.name < base ∧ r.via < base ∧ v.frame.stack.state.env r.name = none ∧
    v.frame.stack.state.table.live r.slot = false ∧
    p ∈ v.frame.stack.state.history.allocators ∧ v.capacity < r.size ∧ 0 < r.align)
  return p

def fits (cfg : Config) (v : Vec) (r : Request) (p : Slot) : Prop :=
  Arena.offset (cfg p) (v.frame.pool p) r.align + r.size ≤ (cfg p).capacity

instance (cfg : Config) (v : Vec) (r : Request) (p : Slot) : Decidable (fits cfg v r p) :=
  by unfold fits; infer_instance

-- 把新块放在旧块的逻辑位置，旧块转入临时作用域。交换时两个名字都已初始化。
def exchange (w : Handles.Frame) (i : Nat) : Handles.Frame :=
  let st := w.stack.state
  {w with stack := {w.stack with state := {st with env := transfer st.env i (i+1)}}}

inductive Tag where
  | ok
  | outOfMemory
  deriving DecidableEq, Repr

def resize (cfg : Config) (base : Nat) (v : Vec) (r : Request) : Option (Tag × Vec) := do
  let p ← validate base v r
  if fits cfg v r p then
    let w ← Handles.grow cfg base v.frame r
    let done := advance v.cells.length ⟨[],v.cells⟩
    let next ← Handles.trim release base (exchange w (base + v.cells.length)) v.frame.stack.depth
    return (.ok,⟨next,done.dst,r.slot,r.size⟩)
  else return (.outOfMemory,v)

theorem failed {p : Slot} (pass : validate base v r = some p) (short : ¬ fits cfg v r p) :
    resize cfg base v r = some (.outOfMemory,v) ∧
    Arena.alloc (cfg p) (v.frame.pool p) r.slot r.initial r.size r.align = none := by
  unfold fits at short
  exact ⟨by simp [resize,pass,fits,short],by simp [Arena.alloc,short]⟩


private theorem rules {p : Slot} (pass : validate base v r = some p) :
    v.frame.stack.state.env r.via = some p ∧ r.name < base ∧ r.via < base ∧
    v.frame.stack.state.env r.name = none ∧ v.frame.stack.state.table.live r.slot = false ∧
    p ∈ v.frame.stack.state.history.allocators ∧ v.capacity < r.size ∧ 0 < r.align := by
  obtain ⟨_,via,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp [guard] at gate
  obtain ⟨tmp,outer,free,dead,provider,more,align⟩ := gate
  exact ⟨via,tmp,outer,free,dead,provider,more,Nat.pos_of_ne_zero align⟩

-- 可用空间足够时静态准入条件保证 grow 一定能完成，旧绑定全部保留。
private theorem reserved {p : Slot} (ok : OK cfg base v) (pass : validate base v r = some p)
    (room : fits cfg v r p) :
    ∃ w, Handles.grow cfg base v.frame r = some w ∧
      w.stack.state.env (base + v.frame.stack.depth) = some r.slot ∧
      (∀ z, z < base + v.frame.stack.depth → w.stack.state.env z = v.frame.stack.state.env z) ∧
      (∀ s, s ≠ r.slot → w.saved s = v.frame.saved s) ∧
      ∃ b, w.saved r.slot = some b ∧ b.slot = r.slot ∧ b.provider = p ∧ b.block.size = r.size := by
  obtain ⟨via,tmp,outer,vacant,free,provider,bigger,align⟩ := rules pass
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) bigger
  have unused : (v.frame.pool p).store.table.live r.slot = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    have live := ok.frame.core.core.recorded.child ((ok.frame.agree _ _).mp on)
    simp [free] at live
  have can : (Arena.alloc (cfg p) (v.frame.pool p) r.slot r.initial r.size r.align).isSome = true :=
    Arena.alloc_iff.mpr ⟨align,unused,room⟩
  obtain ⟨a,alloc⟩ := Option.isSome_iff_exists.mp can
  have size := (Arena.alloc_sound (ok.frame.ready p) alloc).2.2.2.2.1
  have empty : v.frame.stack.state.env (base + v.frame.stack.depth) = none := by
    have full := ok.frame.core.dense (base + v.frame.stack.depth) (by omega)
    cases e : v.frame.stack.state.env (base + v.frame.stack.depth) <;> simp [e] at full ⊢
  have diff := Nat.ne_of_gt (Nat.lt_of_lt_of_le tmp (Nat.le_add_right base v.frame.stack.depth))
  have leaf : r.slot ∉ v.frame.stack.state.history.allocators := by
    intro listed
    have on := ok.frame.core.core.recorded.current _ listed
    simp [free] at on
  simp [Handles.grow,guard,tmp,outer,allocate,pos,via,Creation.step,Request.event,
    Creation.History.record,provider,evalWith,lower,resolve,Creation.Event.instr,vacant,
    execute,Table.step,free,alloc,Dynamic.push,Creation.History.add,leaf,put,diff,empty,
    transfer,swap,size]
  constructor
  · intro z hz
    by_cases e : z = r.name
    · simp [e,vacant,diff,empty]
    · simp [e,show z ≠ base + v.frame.stack.depth by omega]
  · intro s ne
    simp [ne]


-- 两个槽位都在栈内，换名不改变活动集合、分配器或世代。
theorem exchanged {w : Handles.Frame} {i : Nat} (ok : Handles.OK cfg base w)
    (inside : base ≤ i) (high : i+1 < base + w.stack.depth) :
    Handles.OK cfg base (exchange w i) := by
  have range (z) (lo : base ≤ z) :
      base ≤ swap i (i+1) z ∧ (swap i (i+1) z < base + w.stack.depth ↔
        z < base + w.stack.depth) := by
    by_cases a : z = i
    · subst z
      simp [swap,high,Nat.lt_of_succ_lt high]
      exact Nat.le.step inside
    by_cases b : z = i+1
    · subst z
      simp [swap,inside,high,Nat.lt_of_succ_lt high]
    · simp [swap,a,b,lo]
  have prior (s) : Dynamic.Member base (exchange w i).stack s → Dynamic.Member base w.stack s := by
    rintro ⟨z,lo,src⟩
    exact ⟨_,(range z lo).1,src⟩
  refine ⟨⟨⟨ok.core.core.owns.transfer i (i+1),ok.core.core.recorded⟩,?_,
    fun s mem => ok.core.leaf s (prior s mem)⟩,ok.ready,ok.agree,ok.tracked,
    fun s mem => ok.backed s (prior s mem),ok.heap⟩
  intro z lo
  exact (ok.core.dense _ (range z lo).1).trans (range z lo).2

-- trim 只撤销已移出区间的槽。其余活槽保留原先的句柄。
private theorem retained {w u : Handles.Frame} {k : Nat}
    (pass : Handles.trim release base w k = some u)
    {s : Slot} (on : u.stack.state.table.live s = true) : u.saved s = w.saved s := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ite_eq_left on

-- 成功路径上旧缓冲区恰好占据待清理区间的唯一位置。
private theorem single {w u : Handles.Frame} {k s : Nat} (ok : Handles.OK cfg base w)
    (depth : w.stack.depth = k+1) (src : w.stack.state.env (base+k) = some s)
    (lost : ∀ t, t ∈ Handles.removed w.stack u.stack ↔
      Dynamic.Member (base+k) (Handles.suffix w.stack k) t) :
    Handles.removed w.stack u.stack = [s] := by
  have one (t) : t ∈ Handles.removed w.stack u.stack ↔ t = s := by
    rw [lost]
    constructor
    · rintro ⟨z,lo,atZ⟩
      have hi := (ok.core.dense z (by omega)).mp (Option.isSome_iff_exists.mpr ⟨t,atZ⟩)
      have eq : z = base+k := by omega
      subst z
      exact Option.some.inj (atZ.symm.trans src)
    · rintro rfl
      exact ⟨_,Nat.le_refl _,src⟩
  have once : (Handles.removed w.stack u.stack).Nodup :=
    List.Pairwise.filter _ ok.core.core.recorded.once
  generalize Handles.removed w.stack u.stack = xs at *
  cases xs with
  | nil => simpa using (one s).mpr rfl
  | cons a xs =>
    have eq := (one a).mp List.mem_cons_self
    subst a
    cases xs with
    | nil => rfl
    | cons b ys =>
      have same := (one b).mp (by simp)
      subst b
      simp at once


-- 返回后的数据、分配依赖与清理责任。旧块只释放一次，元素本身没有被释放。
def Committed (cfg : Config) (base : Nat) (v : Vec) (r : Request) (p : Slot) (u : Vec) : Prop :=
  OK cfg base u ∧ u.cells = v.cells ∧ u.storage = r.slot ∧ u.capacity = r.size ∧
  (∀ z, z < base → u.frame.stack.state.env z = v.frame.stack.state.env z) ∧
  (∀ s ∈ v.cells, u.frame.saved s = v.frame.saved s) ∧
  (∃ b, u.frame.saved r.slot = some b ∧ b.slot = r.slot ∧ b.provider = p ∧
    Current u.frame.stack.state u.frame.pool b) ∧
  u.frame.saved v.storage = none ∧ (∀ q, (u.frame.pool q).store.table.live v.storage = false) ∧
  ∃ w, Handles.grow cfg base v.frame r = some w ∧
    Handles.trim checkedRelease base (exchange w (base + v.cells.length)) v.frame.stack.depth =
      some u.frame ∧
    Handles.removed (exchange w (base + v.cells.length)).stack u.frame.stack = [v.storage]

theorem success {p : Slot} (ok : OK cfg base v) (pass : validate base v r = some p)
    (room : fits cfg v r p) :
    ∃ u, resize cfg base v r = some (.ok,u) ∧ Committed cfg base v r p u := by
  obtain ⟨_,_,_,_,unused,_,bigger,_⟩ := rules pass
  obtain ⟨w,alloc,top,kept,handles,b,atNew,slot,via,size⟩ := reserved ok pass room
  obtain ⟨valid,depth,_,_⟩ := Handles.grown ok.frame alloc
  let i := base + v.cells.length
  let k := v.frame.stack.depth
  let mid := exchange w i
  have lim : base + k = i + 1 := by simp [k,i,ok.depth,Nat.add_assoc]
  have higher : i+1 < base + w.stack.depth := by rw [← lim,depth]; exact Nat.lt_succ_self _
  have both : Handles.OK cfg base mid := exchanged valid (Nat.le_add_right _ _) higher
  have old : mid.stack.state.env (base+k) = some v.storage := by
    have atOld := (kept i (show i < base+k by rw [lim]; exact Nat.lt_succ_self _)).trans ok.top
    simp [mid,exchange,transfer,lim,swap,atOld]
  have fresh : mid.stack.state.env i = some r.slot := by
    have atTop : w.stack.state.env (i+1) = some r.slot := by rw [← lim]; exact top
    simp [mid,exchange,transfer,swap,atTop]
  have before (z : Nat) (lo : z < i) :
      mid.stack.state.env z = v.frame.stack.state.env z := by
    have lt : z < base + k := by rw [lim]; exact Nat.lt_succ_of_lt lo
    simpa [mid,exchange,transfer,swap,Nat.ne_of_lt lo,Nat.ne_of_lt (Nat.lt_succ_of_lt lo)]
      using (kept z lt : w.stack.state.env z = _)
  have d : mid.stack.depth = k + 1 := depth
  obtain ⟨last,plain,checked,post,len,outer,lost,off,_⟩ :=
    Handles.trimmed both (keep := k) (by rw [d]; exact Nat.le_succ _)
  have freed := single both d old lost
  have gone := off v.storage (by rw [freed]; simp)
  have name : last.stack.state.env i = some r.slot :=
    (outer i (by rw [lim]; exact Nat.lt_succ_self _)).trans fresh
  have preserve (z : Nat) (lo : z < i) :
      last.stack.state.env z = v.frame.stack.state.env z :=
    (outer z (by rw [lim]; exact Nat.lt_succ_of_lt lo)).trans (before z lo)
  have live := (post.core.core.owns.cover r.slot).mpr ⟨i,name⟩
  have saved : last.saved r.slot = some b := (retained plain live).trans atNew
  have current : Current last.stack.state last.pool b := by
    obtain ⟨found,whereB,_,cur⟩ := Handles.member post (s := r.slot)
      ⟨i,Nat.le_add_right _ _,name⟩
    cases whereB.symm.trans saved
    exact cur
  have elements (j s) (hit : v.cells[j]? = some s) : last.stack.state.env (base+j) = some s :=
    (preserve _ (Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hit).choose base)).trans
      (ok.owner j s hit)
  let u : Vec := ⟨last,v.cells,r.slot,r.size⟩
  have result : OK cfg base u :=
    ⟨post,len.trans ok.depth,Nat.le_trans ok.bound (Nat.le_of_lt bigger),
      Nat.lt_trans ok.positive bigger,ok.unique,elements,name,b,saved,slot,size⟩
  refine ⟨u,?_,result,rfl,rfl,rfl,fun z lo => preserve z (Nat.lt_of_lt_of_le lo
    (Nat.le_add_right _ _)),?_,⟨b,saved,slot,via,current⟩,gone.1,gone.2,w,alloc,checked,freed⟩
  · change Handles.trim release base (exchange w (base + v.cells.length)) v.frame.stack.depth = some last at plain
    simp [resize,pass,room,alloc,moved,plain,u]
  · intro s mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    have on := (post.core.core.owns.cover s).mpr ⟨_,elements j s hit⟩
    have prior := (ok.frame.core.core.owns.cover s).mpr ⟨_,ok.owner j s hit⟩
    have ne : s ≠ r.slot := by
      intro eq
      rw [eq,unused] at prior
      contradiction
    exact (retained plain on).trans (handles s ne)


-- 审核通过的请求只有两种结果。没有“搬到一半失败”的第三条路径。
theorem sound {p : Slot} (ok : OK cfg base v) (pass : validate base v r = some p) :
    ∃ tag u, resize cfg base v r = some (tag,u) ∧ OK cfg base u ∧
      match tag with
      | .outOfMemory => ¬ fits cfg v r p ∧ u = v
      | .ok => fits cfg v r p ∧ Committed cfg base v r p u := by
  by_cases room : fits cfg v r p
  · obtain ⟨u,ran,result⟩ := success ok pass room
    exact ⟨.ok,u,ran,result.1,room,result⟩
  · exact ⟨.outOfMemory,v,(failed pass room).1,ok,room,rfl⟩

-- 连续扩容在第一次 OOM 处提前退出。返回最近一次提交的有效 Vec。
def rounds (cfg : Config) (base : Nat) (v : Vec) : List Request → Option (Tag × Vec)
  | [] => some (.ok,v)
  | r :: rs => do
    match ← resize cfg base v r with
    | (.ok,u) => rounds cfg base u rs
    | (.outOfMemory,u) => return (.outOfMemory,u)

theorem rounds_sound {rs : List Request} {u : Vec} {tag : Tag} (ok : OK cfg base v)
    (ran : rounds cfg base v rs = some (tag,u)) :
    OK cfg base u ∧ u.cells = v.cells ∧
    ∀ s ∈ v.cells, u.frame.saved s = v.frame.saved s := by
  induction rs generalizing v with
  | nil => cases ran; exact ⟨ok,rfl,fun _ _ => rfl⟩
  | cons r rs ih =>
    cases pass : validate base v r with
    | none => simp [rounds,resize,pass] at ran
    | some p =>
      obtain ⟨t,m,step,valid,result⟩ := sound ok pass
      cases t with
      | outOfMemory =>
        simp [rounds,step] at ran
        obtain ⟨_,rfl⟩ := ran
        have same : m = v := result.2
        exact ⟨valid,by rw [same],fun _ _ => by rw [same]⟩
      | ok =>
        simp [rounds,step] at ran
        obtain ⟨good,cells,kept⟩ := ih valid ran
        have commit : Committed cfg base v r p m := result.2
        have seq := commit.2.1
        exact ⟨good,cells.trans seq,fun s mem =>
          (kept s (by rwa [seq])).trans (commit.2.2.2.2.2.1 s mem)⟩

end SHITalgebra.Owner.Resize
