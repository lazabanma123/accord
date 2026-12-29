import Std.Data.TreeMap.Lemmas
import SHITalgebra.Core.Base.Composition

/-! 整槽所有权。名字只在本层出现，槽位编号只在创建时由程序指定。
移动交接同一实例的责任，不分配、不复制、不释放。 -/
namespace SHITalgebra.Owner

abbrev Name := Nat
abbrev Env := Name → Option Slot

inductive Instr where
  | create (x : Name) (s : Slot) (initial : Nat)
  | move (src dst : Name)
  | read (x : Name)
  | write (x : Name) (value : Nat)
  | free (x : Name)
  deriving Repr

-- 目标名必须为空。此时交换两个名字恰好把原名字清空。
def swap (x y z : Name) : Name :=
  if z = x then y else if z = y then x else z

def transfer (env : Env) (x y : Name) : Env :=
  fun z => env (swap x y z)

def resolve (env : Env) : Instr → Option (Env × List Op)
  | .create x s n =>
    if env x = none then some (put env x (some s), [.create s n]) else none
  | .move x y => do
    let _ ← env x
    if env y = none then some (transfer env x y, []) else none
  | .read x => do
    let s ← env x
    return (env, [.use (.slot s) .read])
  | .write x n => do
    let s ← env x
    return (env, [.use (.slot s) (.write n)])
  | .free x => do
    let s ← env x
    return (put env x none, [.use (.slot s) .free])

def lower (env : Env) : List Instr → Option (Env × List Op)
  | [] => some (env, [])
  | i :: rest => do
    let (next, ops) ← resolve env i
    let (last, tail) ← lower next rest
    return (last, ops ++ tail)

namespace Indexed

-- 缺键时才读入段环境。已移走、已释放的名字必须保留显式的 none。
private abbrev Delta := Std.TreeMap Name (Option Slot)

private def view (base : Env) (d : Delta) : Env := fun x =>
  match d[x]? with
  | some s => s
  | none => base x

private theorem view_insert (base : Env) (d : Delta) (x : Name) (s : Option Slot) :
    view base (d.insert x s) = put (view base d) x s := by
  funext z
  by_cases h : z = x <;> simp [view, put, Std.TreeMap.getElem?_insert, h, Ne.symm]

-- 只在 resolve 成功后更新索引。名字检查、槽号和操作序列沿用原实现。
private def update (base : Env) (d : Delta) : Instr → Delta
  | .create x s _ => d.insert x (some s)
  | .move x y => (d.insert x none).insert y (view base d x)
  | .free x => d.insert x none
  | .read _ | .write .. => d

private theorem view_update (base : Env) (d : Delta) (i : Instr) {next : Env} {ops : List Op}
    (ok : resolve (view base d) i = some (next, ops)) :
    view base (update base d i) = next := by
  cases i with
  | move x y =>
    cases src : view base d x with
    | none => simp [resolve, src] at ok
    | some s =>
      cases dst : view base d y with
      | some => simp [resolve, src, dst] at ok
      | none =>
        simp [resolve, src, dst] at ok
        have ne : x ≠ y := by intro h; subst y; simp [src] at dst
        rw [← ok.1, update, view_insert, view_insert]
        funext z
        by_cases hx : z = x
        · simp [hx, put, transfer, swap, ne, dst]
        · by_cases hy : z = y <;> simp [put, transfer, swap, hx, hy, Ne.symm ne]
  | create x s n =>
    cases a : view base d x <;> simp [resolve, a] at ok
    rw [← ok.1, update, view_insert]
  | free x =>
    cases a : view base d x <;> simp [resolve, a] at ok
    rw [← ok.1, update, view_insert]
  | read x | write x _ =>
    cases a : view base d x <;> simp [resolve, a] at ok
    exact ok.1

-- 纯读写段沿用入段环境，避免串接多段时堆积空索引。
private def finish (base : Env) (d : Delta) : Env :=
  if d.isEmpty then base else view base d

private theorem finish_eq (base : Env) (d : Delta) : finish base d = view base d := by
  by_cases empty : d.isEmpty
  · funext z
    simp [finish, empty, view, Std.TreeMap.getElem?_eq_none (Std.TreeMap.not_mem_of_isEmpty empty)]
  · simp [finish, empty]

private def go (base : Env) (d : Delta) (rev : List Op) : List Instr → Option (Env × List Op)
  | [] => some (finish base d, rev.reverse)
  | i :: rest => do
    let (_, ops) ← resolve (view base d) i
    go base (update base d i) (ops.reverseAux rev) rest

private theorem go_eq (base : Env) (d : Delta) (rev : List Op) (xs : List Instr) :
    go base d rev xs = (Owner.lower (view base d) xs).map fun (e, ops) => (e, rev.reverse ++ ops) := by
  induction xs generalizing d rev with
  | nil => simp [go, Owner.lower, finish_eq]
  | cons i xs ih =>
    rw [go, Owner.lower]
    cases h : resolve (view base d) i with
    | none => rfl
    | some pair =>
      obtain ⟨next, ops⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some, ih, view_update base d i h]
      cases Owner.lower next xs <;> simp [List.reverseAux_eq]

-- 短段保留原路径。只查看前八条，遇到长段不先扫描整条链。
def lower (base : Env) (xs : List Instr) : Option (Env × List Op) :=
  if (xs.drop 8).isEmpty then Owner.lower base xs else go base ∅ [] xs

@[csimp] theorem lower_eq : @Owner.lower = @lower := by
  funext base xs
  have empty : view base ∅ = base := by funext z; simp [view]
  simp [lower, go_eq, empty]

end Indexed

-- 名字冲突在 resolve 检查，槽位冲突由原来的 Table.step / Heap.step 检查。
def evalWith {α : Type} (step : α → Op → Option α) (env : Env) (state : α)
    (code : List Instr) : Option (Env × α) := do
  let (last, ops) ← lower env code
  let final ← execute step state ops
  return (last, final)

def empty : Env := fun _ => none
def check (code : List Instr) : Bool := (evalWith Table.step empty {} code).isSome
def run (code : List Instr) := evalWith Heap.step empty {} code

-- 覆盖性排除无主资源和指向空槽的名字，单射性排除双重责任。
structure OwnOK (env : Env) (t : Table) : Prop where
  cover : ∀ s, t.live s = true ↔ ∃ x, env x = some s
  unique : ∀ {x y s}, env x = some s → env y = some s → x = y

-- 只在已绑定的名字上要求单射。多个空名字都返回 none。
theorem ownOK_iff_injective_and_cover {env : Env} {t : Table} :
    OwnOK env t ↔
      Function.Injective (fun x : {n // (env n).isSome = true} => env x.val) ∧
      (∀ s, t.live s = true ↔ ∃ x, env x = some s) := by
  constructor
  · intro ok
    refine ⟨?_, ok.cover⟩
    intro x y eq
    obtain ⟨s, hx⟩ := Option.isSome_iff_exists.mp x.property
    exact Subtype.ext (ok.unique hx (eq.symm.trans hx))
  · rintro ⟨inj, cover⟩
    refine ⟨cover, ?_⟩
    intro x y s hx hy
    exact congrArg Subtype.val (inj (a₁ := ⟨x, by simp [hx]⟩)
      (a₂ := ⟨y, by simp [hy]⟩) (hx.trans hy.symm))

theorem OwnOK.vacant_iff {env : Env} {t : Table} (ok : OwnOK env t) (s : Slot) :
    t.live s = false ↔ ∀ x, env x ≠ some s := by
  rw [Bool.eq_false_iff, ne_eq, ok.cover, not_exists]

-- 创建的两项条件只涉及入口所有者映射，不需要枚举名字来执行判定。
theorem OwnOK.create_iff {env : Env} {t : Table} (ok : OwnOK env t)
    (x : Name) (s : Slot) (n : Nat) :
    (evalWith Table.step env t [.create x s n]).isSome = true ↔
      env x = none ∧ ∀ y, env y ≠ some s := by
  rw [← ok.vacant_iff]
  cases hx : env x <;> cases hs : t.live s <;>
    simp [evalWith, lower, resolve, execute, Table.step, hx, hs]

theorem empty_ok : OwnOK empty {} where
  cover := by simp [empty]
  unique := by simp [empty]

theorem swap_twice (x y z : Name) : swap x y (swap x y z) = z := by
  by_cases h : x = y
  · subst y; by_cases hz : z = x <;> simp [swap, hz]
  by_cases hx : z = x
  · subst z; simp [swap, Ne.symm h]
  by_cases hy : z = y
  · subst z; simp [swap, Ne.symm h]
  simp [swap, hx, hy]

theorem OwnOK.same_live {env : Env} {t u : Table} (first : OwnOK env t)
    (second : OwnOK env u) : t.live = u.live := by
  funext s
  exact Bool.eq_iff_iff.mpr ((first.cover s).trans (second.cover s).symm)

-- 任意名字双射都保留整槽所有权。p 把新名字映回原名字。
theorem OwnOK.reindex {env : Env} {t : Table} (ok : OwnOK env t)
    {p inv : Name → Name} (left : Function.LeftInverse inv p)
    (right : Function.LeftInverse p inv) : OwnOK (env ∘ p) t where
  cover s := by
    rw [ok.cover]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨inv x, by simp [Function.comp, right x, hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨p x, hx⟩
  unique := fun ha hb => left.injective (ok.unique ha hb)

theorem OwnOK.transfer {env : Env} {t : Table} (ok : OwnOK env t) (x y : Name) :
    OwnOK (Owner.transfer env x y) t :=
  ok.reindex (p := swap x y) (inv := swap x y) (swap_twice x y) (swap_twice x y)

-- 交换的恒等式不要求任何名字空闲。实际 Move 仍须经过 resolve。
theorem transfer_self (e : Env) (a : Name) : transfer e a a = e := by
  funext z
  by_cases h : z = a <;> simp [transfer, swap, h]

theorem transfer_back (e : Env) (a q : Name) : transfer (transfer e a q) q a = e := by
  have symm : swap q a = swap a q := by
    funext z
    simp only [swap]
    grind
  funext z
  simp only [transfer, symm, swap_twice]

theorem move_back {e : Env} {a q : Name} {s : Slot}
    (src : e a = some s) (tmp : e q = none) :
    resolve (transfer e a q) (.move q a) = some (e, []) := by
  have ne : q ≠ a := by grind
  have owner : transfer e a q q = some s := by simp [transfer, swap, ne, src]
  have vac : transfer e a q a = none := by simp [transfer, swap, tmp]
  simp [resolve, owner, vac, transfer_back]

-- 两次经由中转名的移动。允许归还源名。
theorem relay_move (e : Env) (a q b : Name) :
    lower e [.move a q, .move q b] =
      if (e a).isSome ∧ e q = none ∧ q ≠ b ∧ (a = b ∨ e b = none)
      then some (transfer e a b, []) else none := by
  cases ha : e a with
  | none => simp [lower, resolve, ha]
  | some s =>
    by_cases hq : e q = none
    · have qa : q ≠ a := by grind
      have owner : transfer e a q q = some s := by simp [transfer, swap, qa, ha]
      have empty : transfer e a q b = none ↔ q ≠ b ∧ (a = b ∨ e b = none) := by
        simp only [transfer, swap]
        grind
      simp [lower, resolve, ha, hq, owner, empty]
      split
      · have eq : transfer (transfer e a q) q b = transfer e a b := by
          funext z
          simp only [transfer, swap]
          grind
        simp [eq]
      · rfl
    · simp [lower, resolve, ha, hq]

theorem round_trip {e : Env} {a q : Name} {s : Slot}
    (src : e a = some s) (tmp : e q = none) :
    lower e [.move a q, .move q a] = some (e, []) := by
  have ne : q ≠ a := by grind
  simp [relay_move, src, tmp, ne, transfer_self]

theorem move_iff (env : Env) (x y : Name) :
    (resolve env (.move x y)).isSome = true ↔ (∃ s, env x = some s) ∧ env y = none := by
  cases hx : env x <;> cases hy : env y <;> simp [resolve, hx, hy]

theorem move_spec {env : Env} {t : Table} {x y : Name} {s : Slot}
    (ok : OwnOK env t) (src : env x = some s) (dst : env y = none) :
    resolve env (.move x y) = some (transfer env x y, []) ∧
    OwnOK (transfer env x y) t ∧
    transfer env x y x = none ∧ transfer env x y y = some s ∧
    (∀ z, z ≠ x → z ≠ y → transfer env x y z = env z) := by
  have ne : y ≠ x := by rintro rfl; simp [src] at dst
  refine ⟨by simp [resolve, src, dst], ok.transfer x y, ?_, ?_, ?_⟩
  · simp [transfer, swap, dst]
  · simp [transfer, swap, ne, src]
  · intro z zx zy
    simp [transfer, swap, zx, zy]

-- 无论底层状态是检查表还是参考堆，移动不改变它的任何字段。
theorem move_unchanged {α : Type} (step : α → Op → Option α) (state : α)
    {env : Env} {x y : Name} {s : Slot} (src : env x = some s) (dst : env y = none) :
    evalWith step env state [.move x y] = some (transfer env x y, state) := by
  simp [evalWith, lower, resolve, src, dst, execute]

theorem old_name_rejected {env : Env} {x y : Name} (dst : env y = none) (n : Nat) (z : Name) :
    let after := transfer env x y
    resolve after (.read x) = none ∧ resolve after (.write x n) = none ∧
    resolve after (.free x) = none ∧ resolve after (.move x z) = none := by
  simp [resolve, transfer, swap, dst]

end SHITalgebra.Owner
