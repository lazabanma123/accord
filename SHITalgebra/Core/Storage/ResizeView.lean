import SHITalgebra.Core.Storage.Resize
import SHITalgebra.Core.Storage.SharedView

/-! 在一个 Vec 的初始化区间上做词法视图检查。扩容保持元素数，故静态视图使用
相对下标。编译结果只投影分配请求，所有读操作单独由 SharedView 检查。 -/
namespace SHITalgebra.Owner.ResizeView
open Provider Resize

inductive Code where
  | read (x : Name) (offset : Nat)
  | grow (r : Request)
  | seq (a b : Code)
  | share (x y : Name) (lo hi : Nat) (body : Code)
  | split (x : Name) (pieces : Split.Pieces) (body : Code)

def requests : Code → List Request
  | .read .. => []
  | .grow r => [r]
  | .seq a b => requests a ++ requests b
  | .share _ _ _ _ body | .split _ _ body => requests body

def views : Code → SharedView.Code
  | .read x i => .access x i .read
  | .grow _ => .skip
  | .seq a b => .seq (views a) (views b)
  | .share x y lo hi body => .share x y lo hi (views body)
  | .split x ps body => .split x ps (views body)

-- 全块权限必须来自根本身。即使拆分后子视图覆盖全区间，也不能替换父存储。
def check (root : Name) (ctx : SharedView.Context) : Code → Option (List Request)
  | .read x i => do
    let _ ← SharedView.compile ctx (.access x i .read)
    return []
  | .grow r =>
    match ctx.writers root with
    | .active _ => some [r]
    | _ => none
  | .seq a b => do
    let xs ← check root ctx a
    let ys ← check root ctx b
    return xs ++ ys
  | .share x y lo hi body => do
    let inner ← SharedView.share ctx x y lo hi
    check root inner body
  | .split x ps body => do
    let inner ← Split.enter ctx.writers x ps
    check root {ctx with writers := inner} body

def start (root : Name) (v : Vec) : SharedView.Context :=
  SharedView.start root ⟨0,v.cells.length,0⟩

def run (cfg : Config) (base : Nat) (v : Vec) (code : Code) : Option (Tag × Vec) := do
  let root := base + v.cells.length
  let rs ← check root (start root v) code
  rounds cfg base v rs

variable {root x y : Name} {ctx : SharedView.Context} {lo hi : Nat} {c : Code}
  {rs : List Request} {v u : Vec} {base : Nat} {cfg : Config} {tag : Tag}

theorem projects (pass : check root ctx c = some rs) :
    rs = requests c ∧ ∃ es, SharedView.compile ctx (views c) = some es := by
  induction c generalizing ctx rs with
  | read x i =>
    obtain ⟨es,read,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    exact ⟨rfl,es,read⟩
  | grow r =>
    simp only [check] at pass
    split at pass <;> cases pass
    exact ⟨rfl,[],rfl⟩
  | seq a b left right =>
    obtain ⟨xs,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ys,second,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨rfl,us,p⟩ := left first
    obtain ⟨rfl,vs,q⟩ := right second
    exact ⟨rfl,us ++ vs,by simp [views,SharedView.compile,p,q]⟩
  | share x y lo hi body ih =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨rfl,es,p⟩ := ih inner
    exact ⟨rfl,es,by simp [views,SharedView.compile,enter,p]⟩
  | split x ps body ih =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨rfl,es,p⟩ := ih inner
    exact ⟨rfl,es,by simp [views,SharedView.compile,enter,p]⟩

-- 冻结一直传到任意深的再借用。子块退出时由 seq 恢复父上下文。
theorem frozen (off : ctx.writers root = .suspended) (pass : check root ctx c = some rs) :
    rs = [] := by
  induction c generalizing ctx rs with
  | read x i =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp pass
    exact (Option.some.inj eq).symm
  | grow r => simp [check,off] at pass
  | seq a b left right =>
    obtain ⟨xs,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ys,second,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [left off first,right off second]
    rfl
  | share x y lo hi body ih =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨b,_,_,_,_,rfl⟩ := SharedView.share_iff.mp enter
    apply ih _ inner
    by_cases a : root = x <;> by_cases d : root = y <;>
      simp [SharedView.freeze,put,a,d,off]
  | split x ps body ih =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,_,kept,_⟩ := Split.enter_spec enter
    exact ih (kept root off) inner

theorem shared_denied (change : requests c ≠ []) :
    check root ctx (.share root y lo hi c) = none := by
  cases h : check root ctx (.share root y lo hi c) with
  | none => rfl
  | some xs =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,_,_,_,rfl⟩ := SharedView.share_iff.mp enter
    have off := frozen (by simp [SharedView.freeze,put]) inner
    exact (change ((projects inner).1.symm.trans off)).elim

theorem split_denied {ps : Split.Pieces} (change : requests c ≠ []) :
    check root ctx (.split root ps c) = none := by
  cases h : check root ctx (.split root ps c) with
  | none => rfl
  | some xs =>
    obtain ⟨_,enter,inner⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,off,_⟩ := Split.enter_spec enter
    exact (change ((projects inner).1.symm.trans (frozen off inner))).elim


-- 语法侧独立陈述目标，包含提前结束的空借用、嵌套视图和多个顺序块。
def Scoped : Code → Prop
  | .read .. | .grow _ => True
  | .seq a b => Scoped a ∧ Scoped b
  | .share _ _ _ _ body | .split _ _ body => requests body = []

theorem scope_safe (pass : check root (start root v) c = some rs) : Scoped c := by
  induction c generalizing rs with
  | read | grow => trivial
  | seq a b left right =>
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,second,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨left first,right second⟩
  | share x y lo hi body _ =>
    by_cases e : x = root
    · subst x
      apply Classical.byContradiction
      intro change
      rw [shared_denied change] at pass
      contradiction
    · simp [check,start,SharedView.start,SharedView.share,SharedView.source,Split.single,put,e] at pass
  | split x ps body _ =>
    by_cases e : x = root
    · subst x
      apply Classical.byContradiction
      intro change
      rw [split_denied change] at pass
      contradiction
    · simp [check,start,SharedView.start,Split.enter,Split.single,put,e] at pass

theorem resume {r : Request}
    (borrow : check (base + v.cells.length) (start (base + v.cells.length) v)
      (.share (base + v.cells.length) y lo hi c) = some rs) :
    run cfg base v (.seq (.share (base + v.cells.length) y lo hi c) (.grow r)) =
      resize cfg base v r := by
  have nil : rs = [] := (projects borrow).1.trans (scope_safe borrow)
  subst rs
  have active : check (base + v.cells.length) (start (base + v.cells.length) v)
      (.grow r) = some [r] := by simp [check,start,SharedView.start,Split.single,put]
  simp only [run,check,Option.pure_def] at borrow active ⊢
  rw [borrow]
  simp [active,rounds]
  cases h : resize cfg base v r with
  | none => rfl
  | some pair => obtain ⟨_|_,_⟩ := pair <;> rfl

-- 任何前缀后，块外使用旧名仍须重新借用。新槽的编号不参与该判断。
theorem no_escape (other : y ≠ base + v.cells.length) (i : Nat) :
    run cfg base v (.seq c (.read y i)) = none := by
  simp [run,check,start,SharedView.compile,SharedView.start,SharedView.source,Split.single,put,other]

theorem sound (ok : OK cfg base v) (pass : run cfg base v c = some (tag,u)) :
    Scoped c ∧ OK cfg base u ∧ u.cells = v.cells ∧
    (∀ s ∈ v.cells, u.frame.saved s = v.frame.saved s) ∧
    rounds cfg base v (requests c) = some (tag,u) ∧
    ∃ es, SharedView.compile (start (base+v.cells.length) v) (views c) = some es ∧
      ∀ ev ∈ es, ev.addr < v.cells.length := by
  obtain ⟨xs,checked,ran⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨rfl,es,read⟩ := projects checked
  obtain ⟨good,cells,kept⟩ := rounds_sound ok ran
  refine ⟨scope_safe checked,good,cells,kept,ran,es,read,?_⟩
  intro ev mem
  have valid : Storage.Block.valid ⟨0,v.cells.length,0⟩ (fun _ => some 0) := fun _ _ => rfl
  have bounds := (SharedView.backed valid read ev mem).1
  simpa [Split.Contains] using bounds


-- 下面单独核验物理实例，避免把逻辑下标不变误解为存储地址不变。
private theorem monotone {w : Handles.Frame} {r : Request} (ok : OK cfg base v)
    (alloc : Handles.grow cfg base v.frame r = some w) (p : Slot) :
    (v.frame.pool p).cursor ≤ (w.pool p).cursor := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp alloc
  obtain ⟨⟨_,_,_⟩,made,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,created,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  by_cases same : p = q
  · simpa [put,same] using (Arena.alloc_sound (ok.frame.ready _) created).2.2.1
  · simp [put,same]

private theorem committed {r : Request} {p : Slot} (ok : OK cfg base v)
    (done : Committed cfg base v r p u) :
    (∀ q, (v.frame.pool q).cursor ≤ (u.frame.pool q).cursor) ∧
    ∀ b, Handles.Past cfg v.frame.pool b → Handles.Past cfg u.frame.pool b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w,alloc,closed,_⟩ := done
  obtain ⟨valid,depth,_⟩ := Handles.grown ok.frame alloc
  have both : Handles.OK cfg base (exchange w (base + v.cells.length)) :=
    exchanged valid (Nat.le_add_right _ _) (by rw [depth,ok.depth]; omega)
  obtain ⟨_,plain,checked,_,_,_,_,_,pos,_⟩ :=
    Handles.trimmed both (keep := v.frame.stack.depth)
      (show v.frame.stack.depth ≤ w.stack.depth by rw [depth]; exact Nat.le_succ _)
  cases checked.symm.trans closed
  constructor
  · intro q
    rw [pos]
    exact monotone ok alloc q
  · intro b old
    have next := Handles.preserve ok.frame old (a := .grow r) alloc
    exact Handles.preserve both (old := b) next (a := .trim v.frame.stack.depth) plain

private theorem carries {b : Buffer} (ok : OK cfg base v)
    (past : Handles.Past cfg v.frame.pool b) (ran : rounds cfg base v rs = some (tag,u)) :
    Handles.Past cfg u.frame.pool b := by
  induction rs generalizing v with
  | nil => cases ran; exact past
  | cons r rs ih =>
    cases gate : validate base v r with
    | none => simp [rounds,resize,gate] at ran
    | some p =>
      obtain ⟨t,m,step,valid,result⟩ := Resize.sound ok gate
      cases t with
      | outOfMemory =>
        simp [rounds,step] at ran
        obtain ⟨_,rfl⟩ := ran
        have same : m = v := result.2
        rwa [same]
      | ok =>
        simp [rounds,step] at ran
        exact ih valid ((committed ok result.2).2 b past) ran

-- 一次成功替换后，后续即使复用原 Arena 和原槽，也无法再验证旧缓冲区。
theorem stale {b : Buffer} {r : Request} {w : Vec} (ok : OK cfg base v)
    (old : v.frame.saved v.storage = some b)
    (changed : resize cfg base v r = some (.ok,w))
    (later : run cfg base w c = some (tag,u)) :
    ¬ Current u.frame.stack.state u.frame.pool b ∧
    ((u.frame.pool b.provider).store.table.live b.slot = true →
      b.block.base < ((u.frame.pool b.provider).store.block b.slot).base) := by
  obtain ⟨_,atTop,slot,size⟩ := ok.size
  cases atTop.symm.trans old
  obtain ⟨_,found,_,cur⟩ := Handles.member ok.frame (s := v.storage)
    ⟨_,Nat.le_add_right _ _,ok.top⟩
  cases found.symm.trans old
  have endBound := ((ok.frame.ready _).inside b.slot ((ok.frame.agree _ _).mpr cur.1)).2.1
  rw [cur.2] at endBound
  obtain ⟨p,gate,_⟩ := Option.bind_eq_some_iff.mp changed
  obtain ⟨t,m,step,_,result⟩ := Resize.sound ok gate
  cases step.symm.trans changed
  have done : Committed cfg base v r p w := result.2
  have mono := (committed ok done).1 b.provider
  have off := done.2.2.2.2.2.2.2.2.1 b.provider
  have past : Handles.Past cfg w.frame.pool b := by
    have pos := ok.positive
    exact ⟨by omega,by simp [slot,off]⟩
  obtain ⟨_,good,_,_,ran,_⟩ := sound done.1 later
  have final := carries done.1 past ran
  refine ⟨?_,final.2⟩
  intro still
  have diff := final.2 ((good.frame.agree _ _).mpr still.1)
  rw [still.2] at diff
  exact (Nat.lt_irrefl _ diff).elim

end SHITalgebra.Owner.ResizeView
