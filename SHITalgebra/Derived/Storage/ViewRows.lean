import SHITalgebra.Derived.Borrow.SharedRows
import SHITalgebra.Core.Storage.SplitPins

/-! 区间按名字定位，写权限由当前具名段的共享行推导。
拆分暂停来源，读者再借用仍冻结原来那一段。这里不改变根槽的释放保护。 -/
namespace SHITalgebra.Owner.ViewRows
open SharedRows (Rows WellFormed free root)
open Storage (Block)
open SharedView (Code)

structure State where
  paths : Split.Env
  rows : Rows := []

def start (x : Name) (b : Block) : State := ⟨Split.single x b, []⟩

def source (s : State) (x : Name) : Option Block :=
  match s.paths x with
  | .active b => some b
  | _ => none

-- 已暂停的父名不可复用。被冻结的段和读者只能提供读路径。
def writers (s : State) : Split.Env := fun x =>
  if free s.rows x then s.paths x else .suspended

def decode (s : State) : SharedView.Context :=
  ⟨writers s, fun x => if free s.rows x then none else source s x⟩

def extend (s : State) (x y : Name) (b : Block) (lo hi : Nat) : State :=
  ⟨put s.paths y (.active (SharedView.view b lo hi)), SharedRows.add s.rows (root s.rows x) y⟩

-- Split.enter 只能改动可拆分的段及空名。保留其余段和读者原有的范围。
def resumePaths (s : State) (next : Split.Env) : State :=
  ⟨fun x => if free s.rows x then next x else s.paths x, s.rows⟩

def compile (s : State) : Code → Option (List Split.Event)
  | .skip => some []
  | .access x i .read => do
    let b ← source s x
    if i < b.size then some [⟨b.base + i,.read⟩] else none
  | .access x i (.write v) => Split.compile (writers s) (.access x i (.write v))
  | .seq u v => do
    let left ← compile s u
    let right ← compile s v
    return left ++ right
  | .share x y lo hi body => do
    let b ← source s x
    if writers s y = .vacant ∧ lo ≤ hi ∧ hi ≤ b.size then
      compile (extend s x y b lo hi) body
    else none
  | .split x ps body => do
    let next ← Split.enter (writers s) x ps
    compile (resumePaths s next) body

variable {s : State} {x y : Name} {b : Block}

theorem source_eq (s : State) (z : Name) : SharedView.source (decode s) z = source s z := by
  cases f : free s.rows z <;> cases h : s.paths z <;>
    simp [SharedView.source, decode, writers, source, f, h]

private theorem vacant_source (fresh : writers s y = .vacant) :
    SharedRows.source s.rows y = none := by
  cases h : SharedRows.source s.rows y with
  | none => rfl
  | some r => simp [writers, free, h] at fresh

-- 从已有读者继续借出时，原段早已冻结。无关行的写权限不受影响。
private theorem free_add (ok : WellFormed s.rows) (fresh : writers s y = .vacant)
    (x z : Name) :
    free (SharedRows.add s.rows (root s.rows x) y) z =
      if z = y ∨ z = x then false else free s.rows z := by
  have vacant := vacant_source fresh
  simp only [free, SharedRows.row, SharedRows.source_add vacant, SharedRows.readers_add]
  by_cases eq : z = y
  · simp [eq]
  cases old : SharedRows.source s.rows x with
  | none =>
    by_cases same : z = x
    · simp [same, root, old]
    · simp [root, old, eq, same, Ne.symm same]
  | some r =>
    have nonempty : (SharedRows.readers s.rows r).isEmpty = false := by
      have mem := (ok.inverse r x).mpr old
      cases h : SharedRows.readers s.rows r <;> simp [h] at mem ⊢
    by_cases same : z = x
    · simp [same, root, old]
    · by_cases hit : r = z
      · subst z; simp [root, old, eq, same, nonempty]
      · simp [root, old, eq, same, hit]

private theorem extend_eq (ok : WellFormed s.rows) (src : source s x = some b)
    (fresh : writers s y = .vacant) (lo hi : Nat) :
    decode (extend s x y b lo hi) = SharedView.freeze (decode s) x y b lo hi := by
  simp only [decode, extend, SharedView.freeze]
  congr 1 <;> funext z
  · by_cases zy : z = y <;> by_cases zx : z = x <;>
      simp only [writers, put, free_add ok fresh, zy, zx] <;> grind
  · unfold source at src
    by_cases zy : z = y <;> by_cases zx : z = x <;>
      simp only [source, put, free_add ok fresh, zy, zx] <;> grind

private theorem split_eq {ps : Split.Pieces} {next : Split.Env}
    (entry : Split.enter (writers s) x ps = some next) :
    decode (resumePaths s next) = {decode s with writers := next} := by
  have kept := (Split.enter_spec entry).choose_spec.2.2.1
  simp only [decode, resumePaths]
  congr 1 <;> funext z
  · cases h : free s.rows z
    · have suspended := kept z (by simp [writers, h])
      simp [writers, h, suspended]
    · simp [writers, h]
  · by_cases h : free s.rows z = true <;> simp [source, h]

theorem simulate (ok : WellFormed s.rows) (c : Code) :
    compile s c = SharedView.compile (decode s) c := by
  induction c generalizing s with
  | skip => rfl
  | access x i act =>
    cases act
    · simp only [compile, SharedView.compile, source_eq]
    · rfl
  | seq u v left right => simp only [compile, SharedView.compile, left ok, right ok]
  | share x y lo hi body ih =>
    simp only [compile, SharedView.compile, SharedView.share, source_eq]
    rw [show (decode s).writers = writers s from rfl]
    cases src : source s x with
    | none => rfl
    | some b =>
      by_cases h : writers s y = .vacant ∧ lo ≤ hi ∧ hi ≤ b.size
      · have fresh := vacant_source h.1
        have wf : WellFormed (extend s x y b lo hi).rows := ok.extend fresh _
        simp [h, ih wf, extend_eq ok src h.1]
      · simp [h]
  | split x ps body ih =>
    simp only [compile, SharedView.compile]
    cases step : Split.enter (writers s) x ps with
    | none => simp [decode, step]
    | some next =>
      have wf : WellFormed (resumePaths s next).rows := ok
      rw [show (decode s).writers = writers s from rfl, step]
      exact (ih wf).trans (congrArg (fun f => SharedView.compile f body) (split_eq step))

theorem equivalent (x : Name) (b : Block) (c : Code) :
    compile (start x b) c = SharedView.compile (SharedView.start x b) c := by
  have same : decode (start x b) = SharedView.start x b := rfl
  rw [simulate (s := start x b) SharedRows.empty_rows, same]

variable {env : Env} {f : Storage.ViewPins.Frame env} {st out : Storage.State}
  {ps : Split.Pieces} {body : Code} {plan : Storage.Protection.Code} {evs : List Split.Event}

theorem check_iff :
    Storage.SplitPins.check f st x ps body plan = some (evs,out) ↔
    ∃ slot, env (f.owner.loans.root x) = some slot ∧
      Storage.SplitPins.writable f x = true ∧ Storage.SplitPins.fresh f (.split x ps body) = true ∧
      Storage.Independent.separated st = true ∧
      compile (start x (st.block slot)) (.split x ps body) = some evs ∧
      Storage.ViewPins.check f st (.scope slot plan) = some out := by
  simp only [equivalent, Storage.SplitPins.check_iff]

-- 读者按段登记，但任意存储计划前缀都必须保住原来的整块。
theorem pinned {part : List Storage.Proposal} (cover : Storage.Covers st) (valid : Storage.Valid st)
    (ok : Storage.ViewPins.OK st f)
    (pass : Storage.SplitPins.check f st x ps body plan = some (evs,out))
    (pre : part <+: Storage.Protection.erase plan) :
    ∃ slot mid, env (f.owner.loans.root x) = some slot ∧
      compile (start x (st.block slot)) (.split x ps body) = some evs ∧
      Storage.run st part = some mid ∧ mid.table.live slot = true ∧
      mid.block slot = st.block slot ∧
      ∀ ev ∈ evs, Split.Contains (st.block slot) ev.addr ∧
        mid.memory ev.addr = some (st.block slot).backing := by
  obtain ⟨s, mid, bind, ran, _, _, _, held⟩ := Storage.SplitPins.every_prefix cover valid ok pass pre
  obtain ⟨t, eq, _, _, _, built, _⟩ := check_iff.mp pass
  rw [bind] at eq
  cases eq
  obtain ⟨live,same,backing⟩ := held s List.mem_cons_self
  refine ⟨s,mid,bind,built,ran,live,same,?_⟩
  rw [equivalent] at built
  exact SharedView.backed backing built

end SHITalgebra.Owner.ViewRows
