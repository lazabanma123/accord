import SHITalgebra.Core.E.DepPartial
import SHITalgebra.Core.Storage.SplitPins

/-! 整槽所有者与区间操作的交界。前段确定所有者表，区间段只持有词法视图。
存储变化逐次提供，不得改变整槽身份。退出后交还原帧并继续执行后段。 -/
namespace SHITalgebra.E.Dep.Flow.Views
open Owner
open Storage
open Renew (Cursor Cmd)
open Split (Event Bytes)

structure Layout where
  block : Slot → Block
  memory : Memory

structure Window where
  root : Name
  parts : Split.Pieces
  body : SharedView.Code
  updates : List Memory := []

structure Input where
  before : Code
  layout : Layout
  windows : List Window
  after : Code

def storage (p : Input) (s : Cursor) : Storage.State :=
  ⟨s.frame.table,Partial.collect s.frame.env (E.names p.before.program),
    p.layout.block,p.layout.memory⟩

def frame (s : Cursor) := ViewPins.start (LoanPins.start s.frame.env)

def changes (ms : List Memory) : List Proposal :=
  ms.map fun mem => ⟨.internal,mem⟩

def window (s : Cursor) (st : Storage.State) (w : Window) :=
  SplitPins.check (frame s) st w.root w.parts w.body (Protection.batch (changes w.updates))

-- 返回每个词法块的实际事件及最终存储，下一块只继承存储，不继承局部名字。
def walk (s : Cursor) (st : Storage.State) :
    List Window → Option (List (List Event) × Storage.State)
  | [] => some ([],st)
  | w :: ws => do
    let (es,mid) ← window s st w
    let (rest,last) ← walk s mid ws
    return (es :: rest,last)

structure Ready (s : Cursor) (st : Storage.State) : Prop where
  same : st.table = s.frame.table
  cover : Covers st
  valid : Valid st
  apart : Partition.Separate st

variable {p : Input} {s : Cursor} {st out : Storage.State} {w : Window}
  {es : List Event} {ws : List Window} {chunks : List (List Event)}

theorem covered (base : build emptyState p.before = some s) : Covers (storage p s) := by
  intro z
  simpa [storage] using (Partial.catalog base).2 z

def enter (p : Input) : Option Cursor := do
  let s ← build emptyState p.before
  guard (checkAll (storage p s) && Independent.separated (storage p s))
  return s

theorem entered (ok : enter p = some s) :
    build emptyState p.before = some s ∧ Ready s (storage p s) := by
  obtain ⟨_,base,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have cover := covered base
  have test : checkAll (storage p s) && Independent.separated (storage p s) := by
    simpa [guard] using gate
  obtain ⟨valid,sep⟩ := Bool.and_eq_true _ _ |>.mp test
  exact ⟨base,rfl,cover,(checkAll_iff cover).mp valid,(Independent.separated_iff cover).mp sep⟩

theorem fixed {ms : List Memory} (ran : Storage.run st (changes ms) = some out) :
    out.table = st.table ∧ out.block = st.block ∧ out.slots = st.slots := by
  induction ms generalizing st with
  | nil => cases ran; exact ⟨rfl,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp ran
    unfold Storage.step at step
    obtain ⟨_,table,eq⟩ := Option.bind_eq_some_iff.mp step
    cases table
    dsimp only at eq
    split at eq
    · cases eq; exact ih (st := update st ⟨.internal,m⟩ st.table) rest
    · contradiction

theorem resumed (ready : Ready s st) (ok : window s st w = some (es,out)) :
    Ready s out ∧ out.block = st.block ∧ out.slots = st.slots ∧
      Storage.run st (changes w.updates) = some out := by
  obtain ⟨_,plain,cover,valid,apart,_⟩ :=
    SplitPins.resume ready.cover ready.valid (ViewPins.start_ok _) ok
  have ran := Protection.replay plain
  rw [Protection.erase_batch] at ran
  obtain ⟨same,blocks,slots⟩ := fixed ran
  exact ⟨⟨same.trans ready.same,cover,valid,apart⟩,blocks,slots,ran⟩

-- 每次存储更新前后，所有实际访问都仍由同一个根槽支撑且不触及其他活槽。
theorem pinned {part : List Proposal} (ready : Ready s st) (ok : window s st w = some (es,out))
    (pre : part <+: changes w.updates) :
    ∃ r mid inner, s.frame.env w.root = some r ∧ Storage.run st part = some mid ∧
      mid.table.live r = true ∧ mid.block r = st.block r ∧
      Split.enter (Split.single w.root (st.block r)) w.root w.parts = some inner ∧
      inner w.root = .suspended ∧ Split.Exclusive inner ∧
      ∀ e ∈ es, Split.Contains (st.block r) e.addr ∧
        mid.memory e.addr = some (st.block r).backing ∧
        (∀ t, r ≠ t → mid.table.live t = true → ¬ Split.Contains (mid.block t) e.addr) ∧
        ∃ z, Split.Can inner z e.addr ∧ z ≠ w.root ∧
          Split.route (st.block r).base e.addr w.parts = some z ∧
          ∀ y, Split.Can inner y e.addr → z = y :=
  SplitPins.sound ready.cover ready.valid (ViewPins.start_ok _) ok
    (by rw [Protection.erase_batch]; exact pre)

theorem shared {x y lo hi body} {part : List Event} (initial : Bytes)
    (borrow : w.body = .share x y lo hi body) (ok : window s st w = some (es,out))
    (pre : part <+: es) :
    ∃ r inner b, s.frame.env w.root = some r ∧
      Split.enter (Split.single w.root (st.block r)) w.root w.parts = some inner ∧
      inner x = .active b ∧ ∀ addr, Split.Contains b addr →
        (part.foldl Split.apply initial).data addr = initial.data addr := by
  unfold window at ok
  rw [borrow] at ok
  exact SplitPins.shared_stable ok pre initial

-- 在任意块边界切开，取出处在该位置的存储与局部权限证明。
theorem walk_append {front tail : List Window} (ready : Ready s st)
    (ok : walk s st (front ++ tail) = some (chunks,out)) :
    ∃ first last mid, chunks = first ++ last ∧ first.length = front.length ∧
      walk s st front = some (first,mid) ∧ Ready s mid ∧ mid.block = st.block ∧
      walk s mid tail = some (last,out) := by
  induction front generalizing st chunks with
  | nil => exact ⟨[],chunks,st,rfl,rfl,rfl,ready,rfl,ok⟩
  | cons w rest ih =>
    obtain ⟨⟨es,u⟩,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨xs,_⟩,next,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨safe,blocks,_⟩ := resumed ready one
    obtain ⟨first,last,mid,rfl,size,built,valid,kept,done⟩ := ih safe next
    exact ⟨es :: first,last,mid,rfl,by simp [size],by simp [walk,one,built],
      valid,kept.trans blocks,done⟩

structure Plan where
  owner : Code
  bytes : List (List Event)
  last : Storage.State

def Plan.play (plan : Plan) (initial : Bytes) :=
  plan.bytes.flatten.foldl Split.apply initial

-- 视图期不开放整槽指令。后段在原 Cursor 上继续，整槽清理由 Partial.finish 生成。
def check (p : Input) : Option Plan := do
  let s ← enter p
  let (events,out) ← walk s (storage p s) p.windows
  let whole ← Partial.finish (.seq p.before p.after)
  return ⟨whole,events,out⟩

variable {plan : Plan}

theorem checked (pass : check p = some plan) :
    Flow.check plan.owner = some plan.owner.plan ∧
    E.Program.check plan.owner.program = some plan.owner.plan ∧
    ∃ s clean, enter p = some s ∧
      walk s (storage p s) p.windows = some (plan.bytes,plan.last) ∧
      Ready s plan.last ∧ plan.last.block = p.layout.block ∧
      plan.owner = .seq (.seq p.before p.after) (.block clean) ∧
      build s (.seq p.after (.block clean)) = some emptyState := by
  obtain ⟨s,init,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨events,out⟩,read,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,last,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨base,ready⟩ := entered init
  obtain ⟨good,_,clean,_,_,rfl⟩ := Partial.finished last
  obtain ⟨_,first,exit⟩ := seq_iff.mp (Partial.empty_exit.mp good)
  obtain ⟨_,head,tail⟩ := seq_iff.mp first
  cases Option.some.inj (base.symm.trans head)
  obtain ⟨_,_,_,_,_,_,valid,blocks,done⟩ := walk_append
    (front := p.windows) (tail := []) ready (by simpa using read : walk s _ _ = some (events,out))
  cases done
  exact ⟨good,(Flow.checked good).1,s,clean,init,read,valid,blocks,rfl,seq_iff.mpr ⟨_,tail,exit⟩⟩

-- 真正执行到区间入口时，任意分支、有限轮循环交出的堆都与布局中的表对齐。
theorem handoff {xs : List Instr} {entry : Heap} (wf : NoFuture entry)
    (start : project entry = emptyState.frame.table) (ok : check p = some plan)
    (seen : Observe p.before.plan xs true) :
    ∃ s h clean, enter p = some s ∧ Result emptyState s entry h xs ∧
      walk s (storage p s) p.windows = some (plan.bytes,plan.last) ∧
      plan.last.table = project h ∧
      plan.owner = .seq (.seq p.before p.after) (.block clean) ∧
      ∀ ys full, Observe (Code.seq p.after (.block clean)).plan ys full →
        ∃ u k, Result s u h k ys ∧ (full = true → u = emptyState) := by
  obtain ⟨_,_,s,clean,init,built,ready,_,shape,exit⟩ := checked ok
  obtain ⟨m,h,res,eq⟩ := Flow.sound empty_ok (entered init).1 wf start seen
  have same := eq rfl
  subst m
  exact ⟨s,h,clean,init,res,built,ready.same.trans res.proj.symm,shape,
    fun _ _ next => Flow.sound res.good exit res.safe res.proj next⟩

-- 任意选中一块。它读到前面写出的字节，并以相同的根布局和最新的存储映射继续。
theorem selected {front tail : List Window} (ok : check p = some plan)
    (atBlock : p.windows = front ++ w :: tail) (initial : Bytes) :
    ∃ s first last mid next events, enter p = some s ∧
      plan.bytes = first ++ events :: last ∧ first.length = front.length ∧
      Ready s mid ∧ mid.block = p.layout.block ∧
      window s mid w = some (events,next) ∧
      walk s next tail = some (last,plan.last) ∧
      plan.play initial = last.flatten.foldl Split.apply
        (events.foldl Split.apply (first.flatten.foldl Split.apply initial)) := by
  obtain ⟨_,_,s,_,init,built,_⟩ := checked ok
  rw [atBlock] at built
  obtain ⟨first,_,mid,shape,size,_,ready,blocks,rest⟩ :=
    walk_append (entered init).2 built
  obtain ⟨⟨events,next⟩,one,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨last,_⟩,done,eq⟩ := Option.bind_eq_some_iff.mp more
  injection eq with pair
  obtain ⟨rfl,same⟩ := Prod.mk.inj pair
  subst_vars
  refine ⟨s,first,last,mid,next,events,init,shape,size,ready,blocks,one,done,?_⟩
  simp [Plan.play,shape,List.foldl_append]

-- 整槽访问的对象是句柄，区间事件访问的是独立建模的字节存储。
-- 不把当前指向同一地址的新存储实例当成原实例。
theorem access {front tail : List Window} {xs : List Instr} {part : List Proposal}
    {entry : Heap} (wf : NoFuture entry) (start : project entry = emptyState.frame.table)
    (ok : check p = some plan) (seen : Observe p.before.plan xs true)
    (atBlock : p.windows = front ++ w :: tail) (pre : part <+: changes w.updates) :
    ∃ s h first events last mid u r, Result emptyState s entry h xs ∧
      plan.bytes = first ++ events :: last ∧ first.length = front.length ∧
      s.frame.env w.root = some r ∧ (h.data r).isSome = true ∧
      Storage.run mid part = some u ∧ u.table = project h ∧
      u.block r = p.layout.block r ∧
      ∀ e ∈ events, Split.Contains (p.layout.block r) e.addr ∧
        u.memory e.addr = some (p.layout.block r).backing ∧
        (∀ t, r ≠ t → (h.data t).isSome = true → ¬ Split.Contains (u.block t) e.addr) ∧
        ∃ z, z ≠ w.root ∧ Split.route (p.layout.block r).base e.addr w.parts = some z := by
  obtain ⟨s,h,_,init,res,_⟩ := handoff wf start ok seen
  obtain ⟨_,first,last,mid,_,events,entry,shape,size,ready,blocks,one,_⟩ :=
    selected ok atBlock {}
  cases Option.some.inj (init.symm.trans entry)
  obtain ⟨r,u,_,bind,ran,live,block,_,_,_,hits⟩ := pinned ready one pre
  have same : u.table = project h := by
    obtain ⟨more,cat⟩ := pre
    have eq : changes (part.map Proposal.after) = part := by
      rw [changes,List.map_map]
      have each : ∀ op ∈ part, ((fun mem => Proposal.mk .internal mem) ∘ Proposal.after) op = id op := by
        intro op hit
        have mem : op ∈ changes w.updates := cat ▸ List.mem_append_left more hit
        obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
        rfl
      exact (List.map_congr_left each).trans (List.map_id part)
    have run' : Storage.run mid (changes (part.map Proposal.after)) = some u := by rw [eq]; exact ran
    exact (fixed run').1.trans (ready.same.trans res.proj.symm)
  refine ⟨s,h,first,events,last,mid,u,r,res,shape,size,bind,?_,ran,same,
    block.trans (congrFun blocks r),?_⟩
  · rw [same] at live; exact live
  · intro e mem
    obtain ⟨inside,addr,apart,z,_,ne,route,_⟩ := hits e mem
    rw [blocks] at inside addr route
    rw [same] at apart
    exact ⟨inside,addr,apart,z,ne,route⟩

end SHITalgebra.E.Dep.Flow.Views
