import SHITalgebra.Derived.Borrow.SharedAlias

/-! 整槽 Own 与 Shared。所有者环境负责定位，额外只存有读者的行。
列表表示有限集合，读者名不重复。没有单独的独占位或借用计数。 -/
namespace SHITalgebra.Owner.SharedRows
open Borrow (Code)

structure Row where
  own : Name
  shared : List Name
  deriving Repr, DecidableEq

abbrev Rows := List Row

def readers : Rows → Name → List Name
  | [], _ => []
  | q :: qs, x => if q.own = x then q.shared else readers qs x

def source : Rows → Name → Option Name
  | [], _ => none
  | q :: qs, x => if x ∈ q.shared then some q.own else source qs x

def add : Rows → Name → Name → Rows
  | [], x, y => [⟨x,[y]⟩]
  | q :: qs, x, y =>
    if q.own = x then {q with shared := y :: q.shared} :: qs else q :: add qs x y

def row (rs : Rows) (x : Name) : Row := ⟨x, readers rs x⟩

-- 一旦整槽入口满足 OwnOK，每个活槽恰有一行。空槽没有行。
def AtSlot (e : Env) (rs : Rows) (s : Slot) (q : Row) : Prop :=
  e q.own = some s ∧ q.shared = readers rs q.own

theorem one_row {e : Env} {t : Table} (ok : OwnOK e t) (rs : Rows) (s : Slot) :
    t.live s = true ↔ ∃ q, AtSlot e rs s q ∧ ∀ q', AtSlot e rs s q' → q' = q := by
  rw [ok.cover]
  constructor
  · rintro ⟨x, bound⟩
    refine ⟨row rs x, ⟨bound, rfl⟩, ?_⟩
    rintro ⟨y, ys⟩ ⟨other, eq⟩
    have same : y = x := ok.unique other bound
    change ys = readers rs y at eq
    subst y ys
    rfl
  · rintro ⟨q, h, _⟩
    exact ⟨q.own, h.1⟩

variable {rs : Rows} {x y : Name}

theorem readers_add (rs : Rows) (x y z : Name) :
    readers (add rs x y) z = if x = z then y :: readers rs z else readers rs z := by
  induction rs with
  | nil => simp [readers, add]
  | cons q qs ih =>
    by_cases h : q.own = x
    · simp [add, readers, h]; split <;> rfl
    · by_cases g : q.own = z
      · subst z; simp [add, readers, h, Ne.symm h]
      · simp [add, readers, h, g, ih]

theorem source_add (fresh : source rs y = none) (x z : Name) :
    source (add rs x y) z = if z = y then some x else source rs z := by
  induction rs with
  | nil => simp [add, source]
  | cons q qs ih =>
    have absent : y ∉ q.shared := by
      intro h
      simp [source, h] at fresh
    simp [source, absent] at fresh
    by_cases eq : z = y
    · subst z
      by_cases h : q.own = x <;> simp [add, source, absent, h, ih fresh]
    · by_cases h : q.own = x <;> simp [add, source, eq, h, ih fresh]

-- 从空表只用新的名字扩展，正向和反向查找始终一致。
structure WellFormed (rs : Rows) : Prop where
  owners : (rs.map Row.own).Nodup
  unique : ∀ r, (readers rs r).Nodup
  inverse : ∀ r z, z ∈ readers rs r ↔ source rs z = some r

theorem empty_rows : WellFormed [] := by
  constructor <;> simp [readers, source]

private theorem keys (rs : Rows) (x y z : Name) :
    z ∈ (add rs x y).map Row.own ↔ z = x ∨ z ∈ rs.map Row.own := by
  induction rs with
  | nil => simp [add]
  | cons q qs ih => by_cases h : q.own = x <;> simp [add, h, ih] <;> grind

private theorem owners_add (h : (rs.map Row.own).Nodup) (x y : Name) :
    ((add rs x y).map Row.own).Nodup := by
  induction rs with
  | nil => simp [add]
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases eq : q.own = x
    · subst x; simp [add, h]
    · simp [add, eq, keys, h.1, ih h.2]

theorem WellFormed.extend (ok : WellFormed rs) (fresh : source rs y = none) (x : Name) :
    WellFormed (add rs x y) := by
  refine ⟨owners_add ok.owners x y, ?_, ?_⟩
  · intro r
    rw [readers_add]
    split
    · simp [ok.inverse, fresh, ok.unique]
    · exact ok.unique r
  · intro r z
    rw [readers_add, source_add fresh]
    by_cases h : z = y <;> by_cases g : x = r <;> simp [h, g, ok.inverse, fresh]

def root (rs : Rows) (x : Name) := (source rs x).getD x

-- 这里只判断名字有没有被借用占用。是否已绑定或目标为空由 resolve 核对。
def free (rs : Rows) (x : Name) : Bool :=
  (source rs x).isNone && (row rs x).shared.isEmpty

def rewrite (rs : Rows) : Instr → Option Instr
  | .read x => some (.read (root rs x))
  | .write x v => if free rs x then some (.write x v) else none
  | i => if (touched i).all (free rs) then some i else none

-- 对确实有绑定且不是临时名的所有者，写权限恰好等价于读者集合为空。
theorem owner_write {e : Env} {s : Slot} (bound : e x = some s)
    (owner : source rs x = none) (v : Nat) :
    ((rewrite rs (.write x v)).bind (resolve e)).isSome = true ↔
      (row rs x).shared = [] := by
  cases eq : (row rs x).shared <;> simp [rewrite, free, owner, eq, resolve, bound]

-- 退出时复用父层的读者集合，保留块内无关资源的新绑定。
def expand (rs : Rows) (e : Env) : Code → Option (Env × List Instr)
  | .atom i => do
    let j ← rewrite rs i
    let (out, _) ← resolve e j
    return (out, [j])
  | .seq u v => do
    let (mid, xs) ← expand rs e u
    let (out, ys) ← expand rs mid v
    return (out, xs ++ ys)
  | .borrow .shared x y body => do
    let r := root rs x
    let _ ← e r
    guard (e y == none && source rs y == none)
    expand (add rs r y) e body
  | .borrow .excl .. => none

variable {links : SharedAlias.Links}

private structure Same (rs : Rows) (links : SharedAlias.Links) : Prop where
  wf : WellFormed rs
  src : ∀ z, source rs z = links.lookup z
  empty : ∀ z, (readers rs z).isEmpty = links.all (fun edge => !(z == edge.2))

private theorem Same.extend (ok : Same rs links) (fresh : source rs y = none) (r : Name) :
    Same (add rs r y) ((y,r) :: links) := by
  refine ⟨ok.wf.extend fresh r, ?_, ?_⟩
  · intro z
    rw [source_add fresh, ok.src]
    by_cases h : z = y
    · simp [h]
    · simp [List.lookup_cons, h, beq_eq_false_iff_ne.mpr h]
  · intro z
    rw [readers_add]
    by_cases h : r = z
    · simp [h]
    · simp [h, Ne.symm h, ok.empty]

private theorem Same.root_eq (ok : Same rs links) (z : Name) :
    root rs z = SharedAlias.root links z := by simp [root, SharedAlias.root, ok.src]

private theorem Same.free_eq (ok : Same rs links) (z : Name) :
    free rs z = SharedAlias.free links z := by simp [free, row, SharedAlias.free, ok.src, ok.empty]

private theorem same_expand (ok : Same rs links) (e : Env) (b : Code) :
    expand rs e b = SharedAlias.expand links e b := by
  induction b generalizing rs links e with
  | atom i =>
    have eq : rewrite rs i = SharedAlias.rewrite links i := by
      cases i <;> simp [rewrite, SharedAlias.rewrite, ok.root_eq, ok.free_eq, touched]
    simp [expand, SharedAlias.expand, eq]
  | seq u v left right =>
    simp [expand, SharedAlias.expand, left ok e, right ok]
  | borrow m x y body ih =>
    cases m with
    | excl => rfl
    | shared =>
      simp only [expand, SharedAlias.expand, ok.root_eq, ← ok.src]
      cases h : source rs y with
      | none => simp [ih (ok.extend h _) e]
      | some z => simp [guard, failure]

theorem equivalent (e : Env) (b : Code) (shared : SharedAlias.onlyShared b) :
    expand [] e b = Borrow.compile {} e b := by
  have ok : Same [] [] := ⟨empty_rows, fun _ => rfl, fun _ => rfl⟩
  exact (same_expand ok e b).trans (SharedAlias.equivalent e b shared)

end SHITalgebra.Owner.SharedRows
