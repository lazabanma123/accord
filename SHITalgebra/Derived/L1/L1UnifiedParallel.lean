import SHITalgebra.Derived.L1.L1Resume
import SHITalgebra.Core.E.DepParallel
import SHITalgebra.Core.Concurrency.ForkTree

/-! 两臂只读写当前整槽，汇合时原样交回分出的权限。事件 addr 是所有者名。
    权限来自当前调用边界，交错只影响回放，不参与权限推导。 -/
namespace SHITalgebra.L1.UnifiedParallel
open Owner
open Split (Event)
open Storage Interleave
open Storage.SplitCommute (Tagged)
open Storage.Reactive (Rights)
open E.Dep E.Dep.Flow
open Unwind (Context cursor)

structure Arms where
  parent : List Event
  child : List Event

structure Site where
  arms : Arms
  trace : List Tagged
  order : Shuffle arms.parent arms.child trace

def Arms.serial (b : Arms) : Site :=
  ⟨b,Interleave.serial b.parent b.child,serial_ok _ _⟩

def Arms.schedule (b : Arms) (t : List Tagged) : Option Site :=
  if h : Shuffle b.parent b.child t then some ⟨b,t,h⟩ else none

def ops (t : List Tagged) := (Parallel.cmds t).map Renew.Cmd.instr

-- 只要子侧写过一次，就必须在整个并行段持有该名字的独占权限。
def Arms.cut (b : Arms) : ForkTree.Cut :=
  let moved := (b.child.filter fun e => e.action != .read).map Event.addr
  ⟨moved, (b.child.map Event.addr).filter fun x => !moved.contains x⟩

def rights (env : Env) (permit : Instr → Bool) (owned : Name → Bool) : Rights :=
  fun x => if (env x).isSome && permit (.read x) then
    some (if owned x then .excl else .shared)
  else none

def permits (r : Rights) (e : Event) : Bool :=
  match e.action with
  | .read => (r e.addr).isSome
  | .write _ => r e.addr == some .excl

def valid (env : Env) (permit : Instr → Bool) (owned : Name → Bool) (b : Arms) : Bool :=
  let r := rights env permit owned
  let k := b.cut
  k.ok r && b.parent.all (permits (k.parent r)) && b.child.all (permits (k.child r)) &&
    (b.parent ++ b.child).all (fun e => permit (Parallel.emit e).instr)

variable {st : Creation.State} {ns : List Name} {f : E.State}
  {permit : Instr → Bool} {owned : Name → Bool} {b : Arms} {t : List Tagged}

theorem divided (pass : valid st.env permit owned b = true) :
    let r := rights st.env permit owned
    b.cut.ok r = true ∧
    (∀ e ∈ b.parent, permits (b.cut.parent r) e = true) ∧
    (∀ e ∈ b.child, permits (b.cut.child r) e = true) ∧
    ∀ e ∈ b.parent ++ b.child, permit (Parallel.emit e).instr = true := by
  simpa only [valid,Bool.and_eq_true,List.all_eq_true,and_assoc] using pass

private theorem bound {r : Rights} {e : Event}
    (below : ForkTree.Below r (rights st.env permit owned)) (access : permits r e = true) :
    ∃ s, st.env e.addr = some s := by
  have live : r e.addr ≠ none := by
    intro h
    cases act : e.action <;> simp [permits,act,h] at access
  cases h : st.env e.addr with
  | some s => exact ⟨s,rfl⟩
  | none =>
    have bad := below e.addr
    simp [rights,h,live] at bad

-- 同名冲突由分叉权限排除。不同名解析到不同槽由入口所有权的单射保证。
theorem checked (ctx : Context st ns f) (pass : valid st.env permit owned b = true) :
    Parallel.allow (cursor st f) b.parent b.child = true := by
  obtain ⟨ok,l,r,_⟩ := divided pass
  obtain ⟨leftBound,rightBound,compat⟩ := ForkTree.split ok
  apply Parallel.allow_iff.mpr
  constructor
  · intro e mem
    change ∃ z, f.env e.addr = some z
    rw [ctx.env]
    rcases List.mem_append.mp mem with h | h
    · exact bound leftBound (l e h)
    · exact bound rightBound (r e h)
  · intro p hp q hq
    by_cases eq : p.addr = q.addr
    · right
      have both := compat p.addr
      have lp := l p hp
      have rq := r q hq
      unfold permits at lp rq
      rw [← eq] at rq
      cases a : p.action <;> cases d : q.action <;> simp [a,d] at lp rq ⊢ <;> grind
    · exact .inl eq

theorem advance (ctx : Context st ns f) (pass : valid st.env permit owned b = true)
    (order : Shuffle b.parent b.child t) : f.advance (ops t) = some f := by
  have ok := ctx.cursor_ok
  have same := Parallel.unchanged ok (checked ctx pass) order
  exact (Renew.advanced (xs := Parallel.cmds t) ok same).1

-- 子侧只借走一段独占访问，汇合时把其中全部名字显式交回。共享权限只恢复至入口。
def join (k : ForkTree.Cut) (r : Rights) : Rights := fun x =>
  if x ∈ k.moved then k.child r x else k.resume r (k.parent r) x

theorem returned (pass : valid st.env permit owned b = true) :
    join b.cut (rights st.env permit owned) = rights st.env permit owned := by
  obtain ⟨ok,_,_,_⟩ := divided pass
  funext x
  by_cases moved : x ∈ b.cut.moved
  · simp [join,ForkTree.Cut.child,moved]
  · by_cases shared : x ∈ b.cut.shared
    · simp [join,moved,shared,(ForkTree.grants ok).2.1 x shared,ForkTree.Cut.resume]
    · simp [join,moved,shared,ForkTree.Cut.resume,ForkTree.Cut.parent]

theorem authorized (pass : valid st.env permit owned b = true)
    (order : Shuffle b.parent b.child t) : (ops t).all permit = true := by
  apply List.all_eq_true.mpr
  intro i mem
  obtain ⟨cmd,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,here,rfl⟩ := List.mem_map.mp hit
  exact (divided pass).2.2.2 _ (Interleave.member order here)

theorem visible (t : List Tagged) : Resume.source (ops t) = ops t := by
  apply List.filter_eq_self.mpr
  intro i mem
  obtain ⟨cmd,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hit
  simp only [Parallel.emit]
  cases (SplitCommute.event e).action <;> rfl

-- 在同一个入口堆上，任意完整合法交错产生与先父后子相同的存储。
theorem joined (ctx : Context st ns f) (pass : valid st.env permit owned b = true)
    (order : Shuffle b.parent b.child t) {h : Heap} (wf : NoFuture h) (entry : project h = st.table) :
    ∃ k, Flow.Result (cursor st f) (cursor st f) h k (ops t) ∧
      (Parallel.values (cursor st f) k).data =
        ((b.parent ++ b.child).foldl Split.apply (Parallel.values (cursor st f) h)).data :=
  Parallel.serial_data ctx.cursor_ok (checked ctx pass) order wf (entry.trans ctx.table.symm)

theorem safe_prefix (ctx : Context st ns f) (pass : valid st.env permit owned b = true)
    (order : Shuffle b.parent b.child t) {h : Heap} (wf : NoFuture h) (entry : project h = st.table)
    {xs : List Instr} (pre : xs <+: ops t) :
    ∃ m k, Flow.Result (cursor st f) m h k xs ∧ Bundle.Valid m.links (project k) :=
  Parallel.safe_prefix ctx.cursor_ok (checked ctx pass) order wf (entry.trans ctx.table.symm) pre

theorem scheduled_iff : (b.schedule t).isSome = true ↔ Shuffle b.parent b.child t := by
  simp [Arms.schedule]

theorem disjoint (ctx : Context st ns f) (pass : valid st.env permit owned b = true)
    {p q : Event} (l : p ∈ b.parent) (r : q ∈ b.child)
    {x y : Slot} (one : st.env p.addr = some x) (two : st.env q.addr = some y) :
    x ≠ y ∨ (p.action = .read ∧ q.action = .read) :=
  Parallel.disjoint (checked ctx pass) l r (ctx.env ▸ one : f.env p.addr = some x)
    (ctx.env ▸ two : f.env q.addr = some y)

-- 顶层没有调用者附加的权限限制。由读写推导 Cut 不额外排除原 E 接受的两臂。
theorem unrestricted_iff (ctx : Context st ns f) :
    valid st.env (fun _ => true) (fun _ => true) b = true ↔
      Parallel.allow (cursor st f) b.parent b.child = true := by
  refine ⟨checked ctx,fun ok => ?_⟩
  obtain ⟨live,cross⟩ := Parallel.allow_iff.mp ok
  let r := rights st.env (fun _ => true) (fun _ => true)
  have full (e : Event) (h : e ∈ b.parent ++ b.child) : r e.addr = some .excl := by
    obtain ⟨s,found⟩ := live e h
    change f.env e.addr = some s at found
    rw [ctx.env] at found
    simp [r,rights,found]
  have moved (x : Name) : x ∈ b.cut.moved ↔
      ∃ e ∈ b.child, e.action ≠ .read ∧ e.addr = x := by
    simp [Arms.cut,List.mem_map,and_assoc]
  have shared (x : Name) : x ∈ b.cut.shared ↔
      (∃ e ∈ b.child, e.addr = x) ∧ x ∉ b.cut.moved := by
    change x ∈ (b.child.map Event.addr).filter (fun y => !b.cut.moved.contains y) ↔ _
    simp
  have gate : b.cut.ok r = true := by
    simp only [ForkTree.Cut.ok,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro x m
      obtain ⟨e,h,_,rfl⟩ := (moved x).mp m
      have no : e.addr ∉ b.cut.shared := fun s => ((shared _).mp s).2 m
      simp [no,full e (List.mem_append_right _ h)]
    · intro x s
      obtain ⟨⟨e,h,rfl⟩,_⟩ := (shared x).mp s
      simp [full e (List.mem_append_right _ h)]
  have l : ∀ e ∈ b.parent, permits (b.cut.parent r) e = true := by
    intro e h
    have reads (u : Event) (hu : u ∈ b.child) (eq : u.addr = e.addr) :=
      (cross e h u hu).resolve_left (fun ne => ne eq.symm)
    have no : e.addr ∉ b.cut.moved := by
      intro m
      obtain ⟨u,hu,w,eq⟩ := (moved _).mp m
      exact w (reads u hu eq).2
    by_cases s : e.addr ∈ b.cut.shared
    · obtain ⟨⟨u,hu,eq⟩,_⟩ := (shared _).mp s
      simp [permits,(reads u hu eq).1,(ForkTree.grants gate).2.1 _ s]
    · cases act : e.action <;> simp [permits,act,(ForkTree.grants gate).2.2 _ no s,
        full e (List.mem_append_left _ h)]
  have c : ∀ e ∈ b.child, permits (b.cut.child r) e = true := by
    intro e h
    by_cases m : e.addr ∈ b.cut.moved
    · cases act : e.action <;> simp [permits,act,(ForkTree.grants gate).1 _ m]
    · have s := (shared e.addr).mpr ⟨⟨e,h,rfl⟩,m⟩
      have read : e.action = .read :=
        Decidable.byContradiction (fun w => m ((moved _).mpr ⟨e,h,w,rfl⟩))
      simp [permits,read,(ForkTree.grants gate).2.1 _ s]
  simp only [valid,Bool.and_eq_true,List.all_eq_true,and_assoc]
  exact ⟨gate,l,c,fun _ _ => trivial⟩

end SHITalgebra.L1.UnifiedParallel
