import SHITalgebra.Core.Borrow.Borrow

/-! 纯共享块的实验。只保存当前词法路径上的临时名到根名字的映射。 -/
namespace SHITalgebra.Owner.SharedAlias
open Borrow

abbrev Links := List (Name × Name)

def root (links : Links) (x : Name) : Name := (links.lookup x).getD x

-- 既不是临时名，也没有借出。这里可以直接从有限别名表算出。
def free (links : Links) (x : Name) : Bool :=
  (links.lookup x).isNone && links.all fun edge => !(x == edge.2)

def rewrite (links : Links) : Instr → Option Instr
  | .read x => some (.read (root links x))
  | .write x n => if free links x then some (.write x n) else none
  | i => if (touched i).all (free links) then some i else none

def onlyShared : Code → Prop
  | .atom _ => True
  | .seq u v => onlyShared u ∧ onlyShared v
  | .borrow m _ _ body => m = .shared ∧ onlyShared body

-- 块结束后，续段沿用外层别名表和实际出口环境。
def expand (links : Links) (e : Env) : Code → Option (Env × List Instr)
  | .atom i => do
    let j ← rewrite links i
    let (out, _) ← resolve e j
    return (out, [j])
  | .seq u v => do
    let (mid, xs) ← expand links e u
    let (out, ys) ← expand links mid v
    return (out, xs ++ ys)
  | .borrow .shared x y body => do
    let r := root links x
    let _ ← e r
    guard (e y == none && links.lookup y == none)
    expand ((y, r) :: links) e body
  | .borrow .excl .. => none

variable {links : Links} {l : Loans} {x y : Name}

structure Matches (links : Links) (l : Loans) : Prop where
  alias : ∀ z, l.alias z = links.lookup z
  openOwner : ∀ z, (l.gate z).openOwner = links.all (fun edge => !(z == edge.2))
  read : ∀ z, (l.gate (l.root z)).allows (l.root z) z .shared = true
  write : ∀ z, (l.gate (l.root z)).allows (l.root z) z .excl = l.available z

theorem Matches.root_eq (ok : Matches links l) (z : Name) : l.root z = root links z := by
  simp [Loans.root, root, ok.alias]

private theorem Matches.free_eq (ok : Matches links l) (z : Name) :
    l.available z = free links z := by
  simp [Loans.available, free, ok.alias, ok.openOwner]

theorem Matches.extend (ok : Matches links l) (r y : Name) :
    Matches ((y, r) :: links) (l.extend r y .shared) := by
  constructor
  · intro z
    by_cases h : z = y
    · simp [Loans.extend, put, h]
    simp [Loans.extend, put, h, List.lookup_cons, beq_eq_false_iff_ne.mpr h, ok.alias]
  · intro z
    by_cases h : z = r
    · simp [Loans.extend, put, h, Gate.openOwner]
    simp [Loans.extend, put, h, ok.openOwner, beq_eq_false_iff_ne.mpr h]
  · intro z
    by_cases h : z = y
    · simp [Loans.extend, Loans.root, put, h, Gate.allows]
    have keep : (l.extend r y .shared).root z = l.root z := by
      simp [Loans.extend, Loans.root, put, h]
    rw [keep]
    by_cases hr : l.root z = r
    · subst r
      have hz := ok.read z
      simp [Loans.extend, put, Gate.allows, h] at hz ⊢
      exact hz
    simp [Loans.extend, put, hr, ok.read]
  · intro z
    by_cases h : z = y
    · simp [Loans.extend, Loans.root, put, h, Gate.allows, Loans.available]
    have keep : (l.extend r y .shared).root z = l.root z := by
      simp [Loans.extend, Loans.root, put, h]
    rw [keep]
    by_cases hr : l.root z = r
    · subst r
      cases ha : l.alias z <;>
        simp [Loans.extend, put, h, Loans.available, Loans.root, ha, Gate.openOwner, Gate.allows]
    have same : (l.extend r y .shared).gate (l.root z) = l.gate (l.root z) := by
      simp [Loans.extend, put, hr]
    rw [same, ok.write]
    cases ha : l.alias z <;> simp [Loans.root, ha] at hr <;>
      simp [Loans.available, Loans.extend, put, h, ha, hr]

theorem Matches.atom (ok : Matches links l) (i : Instr) :
    authorize l i = rewrite links i := by
  cases i with
  | read x => simp only [authorize, rewrite, ok.read, ite_true]; rw [ok.root_eq]
  | write x n =>
    simp only [authorize, rewrite, ok.write, ← ok.free_eq]
    by_cases h : l.available x
    · have no : l.alias x = none := by simp [Loans.available] at h; exact h.1
      simp [h, Loans.root, no]
    simp [h]
  | create _ _ _ | free _ | move _ _ => simp [authorize, rewrite, ok.free_eq, touched]

private theorem simulate (ok : Matches links l) (e : Env) (b : Code) (shared : onlyShared b) :
    expand links e b = compile l e b := by
  induction b generalizing links l e with
  | atom i => simp [expand, compile, ok.atom]
  | seq u v left right =>
    obtain ⟨hu, hv⟩ := shared
    simp [expand, compile, left ok e hu, right ok _ hv]
  | borrow m x y body ih =>
    obtain ⟨rfl, sub⟩ := shared
    simp only [expand, compile, enter, ok.read, Bool.and_true]
    simp only [ok.alias, ok.root_eq]
    cases src : e (root links x) with
    | none => rfl
    | some s =>
      cases test : (e y == none && links.lookup y == none)
      · simp [guard]; rfl
      simp [guard, ih (ok.extend _ y) e sub]

theorem Matches.empty : Matches [] {} := by
  constructor <;> intro z <;> simp [Loans.root, Gate.openOwner, Gate.allows, Loans.available]

-- 比较整个编译结果，包含拒绝、出口所有者环境以及尚未降到槽位的指令序列。
theorem equivalent (e : Env) (b : Code) (shared : onlyShared b) :
    expand [] e b = compile {} e b := by
  exact simulate Matches.empty e b shared

end SHITalgebra.Owner.SharedAlias
