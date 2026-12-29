import SHITalgebra.Core.Storage.ResizeView

/-! 共享一张资源表的两个容器。A 的元素及存储由外层名字持有，
B 在内层执行扩容。两者的分配器可以是同一实例。 -/
namespace SHITalgebra.Owner.Sibling
open Provider Resize

variable {cfg : Config} {base : Nat} {v u : Vec} {tag : Tag} {rs : List Request}

-- 保留全部外层名字和实际分配关系。允许分配器的游标发生变化。
structure Keeps (base : Nat) (v u : Vec) : Prop where
  names : ∀ z, z < base → u.frame.stack.state.env z = v.frame.stack.state.env z
  blocks : ∀ z, z < base → ∀ b : Buffer, v.frame.stack.state.env z = some b.slot →
    v.frame.saved b.slot = some b → Current v.frame.stack.state v.frame.pool b →
    u.frame.saved b.slot = some b ∧ Current u.frame.stack.state u.frame.pool b

theorem unchanged (base : Nat) (v : Vec) : Keeps base v v :=
  ⟨fun _ _ => rfl,fun _ _ _ _ saved cur => ⟨saved,cur⟩⟩

theorem compose {m : Vec} (first : Keeps base v m) (next : Keeps base m u) :
    Keeps base v u := by
  refine ⟨fun z hz => (next.names z hz).trans (first.names z hz),?_⟩
  intro z hz b bound saved cur
  obtain ⟨atM,here⟩ := first.blocks z hz b bound saved cur
  exact next.blocks z hz b ((first.names z hz).trans bound) atM here

theorem committed {r : Request} {p : Slot} (ok : OK cfg base v)
    (pass : validate base v r = some p) (done : Committed cfg base v r p u) :
    Keeps base v u := by
  obtain ⟨post,_,_,_,names,_,_,_,_,w,alloc,closed,_⟩ := done
  obtain ⟨_,_,_,fresh,_,_,_,_,links,others⟩ := Handles.grown ok.frame alloc
  refine ⟨names,?_⟩
  intro z hz b bound saved cur
  have ne : b.slot ≠ r.slot := by
    intro same
    have live := (ok.frame.core.core.owns.cover b.slot).mpr ⟨z,bound⟩
    rw [same] at live
    simp [validate,live,guard,failure] at pass
  have edge : (b.slot,b.provider) ∈ w.stack.state.history.links := by
    rw [links]
    exact List.mem_cons_of_mem _ cur.1
  have live := (post.frame.core.core.owns.cover b.slot).mpr ⟨z,(names z hz).trans bound⟩
  obtain ⟨after,atU⟩ := Handles.retained (b := b) closed live edge ((others _ ne).trans saved)
  obtain ⟨_,found,_,_,current⟩ := post.frame.tracked _ _ after
  cases found.symm.trans atU
  exact ⟨atU,current⟩

theorem across (ok : OK cfg base v) (ran : rounds cfg base v rs = some (tag,u)) :
    Keeps base v u := by
  induction rs generalizing v with
  | nil => cases ran; exact unchanged _ _
  | cons r tail ih =>
    cases pass : validate base v r with
    | none => simp [rounds,resize,pass] at ran
    | some p =>
      obtain ⟨t,m,step,valid,result⟩ := Resize.sound ok pass
      cases t with
      | outOfMemory =>
        simp [rounds,step] at ran
        obtain ⟨_,rfl⟩ := ran
        have same : m = v := result.2
        rw [same]
        exact unchanged _ _
      | ok =>
        simp [rounds,step] at ran
        exact compose (committed ok pass result.2) (ih valid ran)

-- A 使用连续的外层所有者名。元素名为 first+i，存储名紧随已初始化的元素。
structure View where
  first : Name
  len : Nat
  index : Nat
  aliasName : Name
  deriving Repr

def View.root (a : View) : Name := a.first + a.len
def View.cell (a : View) : Name := a.first + a.index

-- 只保留借到的块和该格持有的资源身份。借用名只在视图上下文中有效。
structure Loan where
  buffer : Buffer
  element : Slot
  deriving DecidableEq, Repr

def borrow (base : Nat) (v : Vec) (a : View) : Option Loan := do
  let s ← v.frame.stack.state.env a.root
  guard (s ≠ v.storage ∧ a.root < base ∧ a.index < a.len)
  let b ← v.frame.saved s
  guard (b.slot = s ∧ (s,b.provider) ∈ v.frame.stack.state.history.links ∧ a.len ≤ b.block.size)
  let t ← v.frame.stack.state.env a.cell
  let ctx := SharedView.start a.root {b.block with size := a.len}
  let _ ← SharedView.share ctx a.root a.aliasName a.index (a.index+1)
  return ⟨b,t⟩

def Held (base : Nat) (v : Vec) (a : View) (l : Loan) : Prop :=
  a.root < base ∧ a.index < a.len ∧ a.len ≤ l.buffer.block.size ∧
  v.frame.stack.state.env a.root = some l.buffer.slot ∧
  v.frame.stack.state.env a.cell = some l.element ∧
  v.frame.saved l.buffer.slot = some l.buffer ∧
  Current v.frame.stack.state v.frame.pool l.buffer

variable {a : View} {l : Loan}

theorem same_denied (aliasSlot : v.frame.stack.state.env a.root = some v.storage) :
    borrow base v a = none := by
  simp [borrow,aliasSlot,guard,failure]

theorem entered (ok : OK cfg base v) (pass : borrow base v a = some l) : Held base v a l := by
  obtain ⟨s,bound,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,saved,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,checked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,cell,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp [guard] at gate checked
  obtain ⟨_,lo,idx⟩ := gate
  obtain ⟨slot,edge,size⟩ := checked
  obtain ⟨_,found,_,_,cur⟩ := ok.frame.tracked _ _ edge
  cases found.symm.trans saved
  subst s
  exact ⟨lo,idx,size,bound,cell,saved,cur⟩

theorem kept (before : Held base v a l) (same : Keeps base v u) : Held base u a l := by
  obtain ⟨lo,idx,size,bound,cell,saved,cur⟩ := before
  have low : a.cell < base := Nat.lt_trans (Nat.add_lt_add_left idx a.first) lo
  exact ⟨lo,idx,size,(same.names _ lo).trans bound,(same.names _ low).trans cell,
    same.blocks _ lo _ bound saved cur⟩


def Loan.address (l : Loan) (a : View) := l.buffer.block.base + a.index

-- 在原借用上下文中读第零项。地址由原块和下标决定，不在 B 扩容后重新借用。
theorem original_read (pass : borrow base v a = some l) :
    let ctx := SharedView.start a.root {l.buffer.block with size := a.len}
    ∃ inner, SharedView.share ctx a.root a.aliasName a.index (a.index+1) = some inner ∧
      SharedView.compile inner (.access a.aliasName 0 .read) =
        some [⟨l.address a,.read⟩] := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨inner,share,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have src := (SharedView.share_paths (SharedView.start_ok a.root {b.block with size := a.len})
    (x := a.root) (b := {b.block with size := a.len})
    (by simp [SharedView.source,SharedView.start,Split.single,put]) share).2.1
  exact ⟨inner,share,by simp [SharedView.compile,src,SharedView.view,Loan.address]⟩

theorem backed (ok : OK cfg base v) (held : Held base v a l) :
    (v.frame.pool l.buffer.provider).store.memory (l.address a) = some l.buffer.block.backing ∧
    v.frame.stack.state.env a.cell = some l.element ∧
    v.frame.stack.state.table.live l.element = true := by
  obtain ⟨_,idx,len,_,cell,_,edge,location⟩ := held
  have on := (ok.frame.agree _ _).mpr edge
  have block := (ok.frame.ready _).valid _ on
  rw [location] at block
  exact ⟨block a.index (Nat.lt_of_lt_of_le idx len),cell,(ok.frame.core.core.owns.cover _).mpr ⟨_,cell⟩⟩

-- 即使 A 和 B 由同一实例提供，两个当前块也不相交。
theorem separate {b : Buffer} (ok : OK cfg base v) (held : Held base v a l)
    (storage : v.frame.saved v.storage = some b) (same : b.provider = l.buffer.provider) :
    Arena.Separate l.buffer.block b.block := by
  obtain ⟨lo,_,_,bound,_,_,edge,loc⟩ := held
  obtain ⟨_,found,slot,cur⟩ := Handles.member ok.frame (s := v.storage)
    ⟨_,Nat.le_add_right _ _,ok.top⟩
  cases found.symm.trans storage
  have ne : l.buffer.slot ≠ b.slot := by
    intro eq
    rw [eq,slot] at bound
    have equal := ok.frame.core.core.owns.unique bound ok.top
    exact Nat.not_lt_of_ge (Nat.le_add_right base v.cells.length) (equal ▸ lo)
  have right := (ok.frame.agree _ _).mpr cur.1
  have locB := cur.2
  rw [same] at right locB
  have disjoint := (ok.frame.ready _).separate _ _ ne ((ok.frame.agree _ _).mpr edge) right
  rwa [loc,locB] at disjoint

-- B 的代码仍由原有视图检查器验证。A 持有的借用跨过整个过程。
def run (cfg : Config) (base : Nat) (v : Vec) (a : View) (code : ResizeView.Code) :
    Option (Tag × Vec × Loan) := do
  let loan ← borrow base v a
  let (t,next) ← ResizeView.run cfg base v code
  return (t,next,loan)

variable {code : ResizeView.Code}

theorem permitted (src : borrow base v a = some l)
    (work : ResizeView.run cfg base v code = some (tag,u)) :
    run cfg base v a code = some (tag,u,l) := by simp [run,src,work]

theorem sound (ok : OK cfg base v) (pass : run cfg base v a code = some (tag,u,l)) :
    OK cfg base u ∧ ResizeView.Scoped code ∧ borrow base v a = some l ∧
    Held base v a l ∧ Held base u a l ∧
    (u.frame.pool l.buffer.provider).store.memory (l.address a) = some l.buffer.block.backing ∧
    u.frame.stack.state.env a.cell = some l.element ∧
    u.frame.stack.state.table.live l.element = true := by
  obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_,_⟩,work,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨safe,post,_,_,ran,_⟩ := ResizeView.sound ok work
  have before := entered ok src
  have after := kept before (across ok ran)
  exact ⟨post,safe,src,before,after,backed post after⟩

end SHITalgebra.Owner.Sibling
