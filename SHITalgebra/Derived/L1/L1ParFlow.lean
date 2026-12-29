import SHITalgebra.Derived.L1.L1UnifiedInputs
import SHITalgebra.Derived.L1.L1UnifiedRoute

/-! 并行臂的有限控制流投影。条件选择抽象为两种可能，读取仍在臂内原位置。
    return 结束本臂，之后按左右顺序交接。E 只需已有的分支和顺序组合。 -/
namespace SHITalgebra.L1.ParFlow
open Owner Unified
open Aggregate (Value)
open E.Capability (Key Trace)
open Unwind (Piece Handler)
open Storage.SplitCommute (Tagged)
open Storage.Interleave (Shuffle)

inductive Tree (α : Type) where
  | leaf (a : α)
  | fork (left right : Tree α)

variable {α β : Type}

def Tree.bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | .leaf a => f a
  | .fork l r => .fork (l.bind f) (r.bind f)

def Tree.has (t : Tree α) (x : α) : Prop :=
  match t with
  | .leaf a => x = a
  | .fork l r => l.has x ∨ r.has x

theorem Tree.has_bind (t : Tree α) (f : α → Tree β) (b : β) :
    (t.bind f).has b ↔ ∃ a, t.has a ∧ (f a).has b := by
  induction t with
  | leaf => simp [bind,has]
  | fork l r ih jh =>
    simp only [bind,has,ih,jh]
    grind

inductive Stmt where
  | step (events : List Split.Event)
  | ret (v : Value)
  | branch (test : Name) (yes no : Stmt)
  | seq (first rest : Stmt)

structure Path where
  events : List Split.Event
  result : Option Value

def Path.pre (xs : List Split.Event) (p : Path) : Path := ⟨xs ++ p.events,p.result⟩

-- none 表示还要继续执行。显式 return () 是 some .plain。
inductive Runs : Stmt → Path → Prop where
  | step : Runs (.step es) ⟨es,none⟩
  | ret : Runs (.ret v) ⟨[],some v⟩
  | left : Runs l p → Runs (.branch x l r) (p.pre [⟨x,.read⟩])
  | right : Runs r p → Runs (.branch x l r) (p.pre [⟨x,.read⟩])
  | early : Runs l ⟨es,some v⟩ → Runs (.seq l r) ⟨es,some v⟩
  | next : Runs l ⟨es,none⟩ → Runs r p → Runs (.seq l r) (p.pre es)

def Stmt.paths : Stmt → Tree Path
  | .step es => .leaf ⟨es,none⟩
  | .ret v => .leaf ⟨[],some v⟩
  | .branch x l r =>
    (Tree.fork l.paths r.paths).bind fun p => .leaf (p.pre [⟨x,.read⟩])
  | .seq l r => l.paths.bind fun p =>
    match p.result with
    | some _ => .leaf p
    | none => r.paths.bind fun q => .leaf (q.pre p.events)

theorem paths_iff {s : Stmt} {p : Path} : s.paths.has p ↔ Runs s p := by
  constructor
  · induction s generalizing p with
    | step | ret => simp only [Stmt.paths,Tree.has]; rintro rfl; constructor
    | branch x l r ih jh =>
      simp only [Stmt.paths,Tree.has_bind,Tree.has]
      rintro ⟨q,h|h,rfl⟩
      · exact .left (ih h)
      · exact .right (jh h)
    | seq l r ih jh =>
      rw [Stmt.paths,Tree.has_bind]
      rintro ⟨⟨es,_|v⟩,h,more⟩
      · obtain ⟨q,ran,eq⟩ := (Tree.has_bind r.paths (fun q => .leaf (q.pre es)) p).mp more
        change p = q.pre es at eq
        exact eq.symm ▸ Runs.next (ih h) (jh ran)
      · change p = ⟨es,some v⟩ at more
        exact more.symm ▸ Runs.early (ih h)
  · intro ran
    induction ran with
    | step | ret => rfl
    | left _ ih => exact (Tree.has_bind ..).mpr ⟨_,Or.inl ih,rfl⟩
    | right _ ih => exact (Tree.has_bind ..).mpr ⟨_,Or.inr ih,rfl⟩
    | early _ ih => exact (Tree.has_bind ..).mpr ⟨_,ih,rfl⟩
    | next _ _ ih jh => exact (Tree.has_bind ..).mpr ⟨_,ih,(Tree.has_bind ..).mpr ⟨_,jh,rfl⟩⟩

structure ArmF (α : Type) where
  shared : List Name := []
  owned : Value := .plain
  setup : List Creation.Event := []
  body : α
  into : Value := .plain

abbrev Arm := ArmF Stmt

def ArmF.site (a : ArmF α) (v : Value) : Direct.Site :=
  ⟨a.shared,a.owned,a.setup,v,a.into⟩

structure ProgramF (α : Type) where
  setup : List Creation.Event := []
  left : ArmF α
  right : ArmF α
  rest : Body

abbrev Program := ProgramF Stmt

def Program.paths (p : Program) : Tree (Path × Path) :=
  p.left.body.paths.bind fun l => p.right.body.paths.bind fun r => .leaf (l,r)

theorem pair_iff {p : Program} {l r : Path} :
    p.paths.has (l,r) ↔ Runs p.left.body l ∧ Runs p.right.body r := by
  simp [Program.paths,Tree.has_bind,Tree.has,paths_iff]

-- 调度仅用于具体回放。每个叶子的条件读与普通读写共同参与交错。
abbrev Schedule := (a b : List Split.Event) → {t : List Tagged // Shuffle a b t}

def serial : Schedule := fun a b =>
  let work : UnifiedParallel.Arms := ⟨a,b⟩
  ⟨work.serial.trace,work.serial.order⟩

def ProgramF.spec (p : ProgramF α) (l r : Path) (x y : Value) : UnifiedJoin.Spec :=
  ⟨p.left.site x,p.right.site y,⟨l.events,r.events⟩⟩

def Program.body (p : Program) (l r : Path) (x y : Value) (sched : Schedule) : Body :=
  let t := sched l.events r.events
  .step p.setup (.parReturn ⟨p.spec l r x y,t.val,t.property⟩ p.rest)

-- 不允许任何可达路径落出臂尾。不同路径可以交回不同的本臂名字。
def Program.one (p : Program) (host : List Key) (hs : Dispatch.Cases Handler)
    (sched : Schedule) (pair : Path × Path) : Option Piece := do
  let x ← pair.1.result
  let y ← pair.2.result
  Unified.lower host hs (p.body pair.1 pair.2 x y sched)

def Tree.compile (t : Tree α) (build : α → Option Piece) : Option Piece :=
  match t with
  | .leaf a => build a
  | .fork l r => do
    let yes ← l.compile build
    let no ← r.compile build
    return yes.branch no

def lower (host : List Key) (hs : Dispatch.Cases Handler) (p : Program)
    (sched : Schedule := serial) := p.paths.compile (p.one host hs sched)

variable {host : List Key} {hs : Dispatch.Cases Handler} {p : Program} {sched : Schedule}
  {t : Tree α} {build : α → Option Piece} {piece : Piece} {l r : Path}

theorem Tree.accepts :
    (t.compile build).isSome = true ↔ ∀ a, t.has a → (build a).isSome = true := by
  induction t with
  | leaf => simp [compile,has]
  | fork u v ih jh =>
    simp only [compile,has,or_imp,forall_and,← ih,← jh]
    cases u.compile build <;> cases v.compile build <;> simp

theorem accepts_iff :
    (lower host hs p sched).isSome = true ↔
      ∀ a b, Runs p.left.body a → Runs p.right.body b →
        ∃ x y, a.result = some x ∧ b.result = some y ∧
          acceptsStatic host hs (p.body a b x y serial) = true := by
  have one (a b : Path) (x y : Value) :
      (Unified.lower host hs (p.body a b x y sched)).isSome =
        acceptsStatic host hs (p.body a b x y serial) := by
    rw [input_independent]
    rfl
  rw [lower,Tree.accepts]
  simp only [Prod.forall,pair_iff,and_imp]
  apply forall_congr'; intro a
  apply forall_congr'; intro b
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  cases ha : a.result <;> cases hb : b.result <;> simp [Program.one,ha,hb,one]

theorem all_orders (pass : (lower host hs p).isSome = true) (order : Schedule) :
    (lower host hs p order).isSome = true :=
  accepts_iff.mpr (accepts_iff.mp pass)

theorem Tree.verified (pass : t.compile build = some piece)
    (ok : ∀ a q, build a = some q →
      Result.Checked host Frame.start Frame.start q.code q.plan) :
    Result.Checked host Frame.start Frame.start piece.code piece.plan := by
  induction t generalizing piece with
  | leaf a => exact ok a _ pass
  | fork l r ih jh =>
    rw [compile] at pass
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact (ih left).branch (jh right)

theorem checked (pass : lower host hs p sched = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  have ok := Tree.verified (host := host) pass (by
    intro a q ran
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨resource,grants⟩ := E.Capability.checked.mp (Unified.checked built)
    exact ⟨E.Program.check_iff.mp resource,grants⟩)
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

-- 提早返回的一臂不会截断另一臂。整条路径的前缀和能力请求也可以提升到分支计划。
theorem Tree.includes {a : α} (pass : t.compile build = some piece) (hit : t.has a) :
    ∃ q, build a = some q ∧ ∀ xs ks full, Trace q.code q.plan xs ks full →
      Trace piece.code piece.plan xs ks full := by
  induction t generalizing piece with
  | leaf b =>
    change a = b at hit
    subst b
    exact ⟨piece,pass,fun _ _ _ h => h⟩
  | fork u v ih jh =>
    rw [compile] at pass
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases hit with
    | inl m =>
      obtain ⟨_,built,all⟩ := ih left m
      exact ⟨_,built,fun _ _ _ h => .left (all _ _ _ h)⟩
    | inr m =>
      obtain ⟨_,built,all⟩ := jh right m
      exact ⟨_,built,fun _ _ _ h => .right (all _ _ _ h)⟩

-- 任一左右返回组合都能接上父任务的路径。自动清理不出现在源投影里。
theorem coverage {x y v : Value} {tag : Dispatch.Tag} {xs ys : List Instr} {ks js : List Key}
    (pass : lower host hs p sched = some piece)
    (left : Runs p.left.body l) (right : Runs p.right.body r)
    (lx : l.result = some x) (ry : r.result = some y)
    (rest : Route p.rest xs ks (.ret tag v)) (use : Run (hs.get tag).body ys js) :
    ∃ ops handoff cleanup,
      Resume.source ops = p.setup.map Creation.Event.instr ++
        (UnifiedJoin.source (p.spec l r x y) (sched l.events r.events).val ++ xs) ∧
      let all := ops ++ (handoff ++ (ys ++ cleanup))
      Trace piece.code piece.plan all (ks ++ js) true ∧
      (∀ key ∈ ks ++ js, key ∈ host) ∧
      (∀ cut, List.IsPrefix cut all →
        Owner.SafeRun cut) ∧
      Owner.ClosedRun all := by
  obtain ⟨q,hit,lift⟩ := Tree.includes pass (pair_iff.mpr ⟨left,right⟩)
  have leaf : Unified.lower host hs (p.body l r x y sched) = some q := by
    simpa [Program.one,lx,ry] using hit
  have path : Route (p.body l r x y sched) _ ks (.ret tag v) :=
    .step (.parReturn rest)
  obtain ⟨ops,first,last,src,seen,auth,pre,closed⟩ := Unified.coverage leaf path use
  exact ⟨ops,first,last,src,lift _ _ _ seen,auth,pre,closed⟩

end SHITalgebra.L1.ParFlow
