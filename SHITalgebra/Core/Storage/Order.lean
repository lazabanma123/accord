import Std.Data.HashMap.Lemmas
import SHITalgebra.Core.Storage.Bundle

/-! 创建顺序何时足以决定清理顺序？本节使用资源实例的槽位顺序，
不把移动产生的新名字当作新的分配。 -/
namespace SHITalgebra.Owner.Bundle

def frees (slots : List Slot) : List Op :=
  slots.map fun s => .use (.slot s) .free

variable {links : Links} {t u : Table} {slots : List Slot}

private theorem free_cons {s : Slot} (ran : Fragment t (frees (s :: slots)) u) :
    t.live s = true ∧ Fragment (t.applyAt s .free) (frees slots) u := by
  change execute Table.step t (.use (.slot s) .free :: frees slots) = some u at ran
  cases live : t.live s <;> simp [execute, Table.step, Table.lookup, live] at ran
  exact ⟨rfl, ran⟩

theorem after_frees (ran : Fragment t (frees slots) u) (s : Slot) :
    u.live s = true ↔ t.live s = true ∧ s ∉ slots := by
  induction slots generalizing t with
  | nil => cases ran; simp
  | cons x rest ih =>
    rw [ih (free_cons ran).2]
    by_cases eq : s = x <;> simp [Table.applyAt, put, eq]

-- 若尾部释放了某个仍存活的子槽，就不能现在释放它的父槽。
-- 若尾部不释放它，出口条件保证它的父槽也会一直存活。
private theorem ordered (order : slots.Pairwise (fun p c => (c, p) ∉ links))
    (start : Valid links t) (finish : Valid links u) (ran : Fragment t (frees slots) u) :
    execute (release links) t (frees slots) = some u := by
  induction slots generalizing t with
  | nil => exact ran
  | cons x rest ih =>
    obtain ⟨live, tail⟩ := free_cons ran
    obtain ⟨first, more⟩ := List.pairwise_cons.mp order
    have safe : Valid links (t.applyAt x .free) := by
      intro c p edge alive
      have old : t.live c = true := by
        by_cases eq : c = x <;> simp [Table.applyAt, put, eq] at alive
        exact alive
      by_cases eq : p = x
      · subst p
        have kept := (after_frees tail c).mpr ⟨alive, fun mem => first c mem edge⟩
        have bad := (after_frees tail x).mp (finish edge kept)
        simp [Table.applyAt, put] at bad
      · simpa [Table.applyAt, put, eq] using start edge old
    change execute (release links) t (.use (.slot x) .free :: frees rest) = _
    simpa [execute, release, Table.step, Table.lookup, live, (valid_iff _ _).mpr safe]
      using ih more safe tail

-- 创建时父先于子。退出时，从逆序中跳过已交接或不归本次清理的资源。
theorem reverse_creation_iff {created : List Slot}
    (age : created.Pairwise (fun c p => (c, p) ∉ links))
    (sub : slots.Sublist created.reverse) (start : Valid links t)
    (ran : Fragment t (frees slots) u) :
    execute (release links) t (frees slots) = some u ↔ Valid links u := by
  exact ⟨fun pass => (release_sound pass start).2,
    fun finish => ordered (List.Pairwise.sublist sub (List.pairwise_reverse.mpr age))
      start finish ran⟩

-- 逆序遍历资源实例，用当前环境找到各自的局部所有者。跳过外层资源。
def owners (env : Env) (locals : List Name) (order : List Slot) : List Name :=
  order.filterMap fun s => locals.find? (fun z => env z == some s)

-- 从右向左插入，重复命中时保留原列表的第一个名字。
private def indexOwners (env : Env) (ids : List Name) : Std.HashMap Slot Name :=
  ids.foldr (fun x m => match env x with
    | none => m
    | some s => m.insert s x) ∅

def indexedOwners (env : Env) (ids : List Name) (order : List Slot) :=
  let m := indexOwners env ids
  order.filterMap fun s => m[s]?

theorem indexedOwners_eq (env : Env) (ids : List Name) (order : List Slot) :
    indexedOwners env ids order = owners env ids order := by
  simp only [indexedOwners, owners]
  congr 1
  funext s
  induction ids with
  | nil => simp [indexOwners]
  | cons x xs ih =>
    unfold indexOwners at *
    cases h : env x with
    | none => simp [h, ih]
    | some k =>
      by_cases eq : k = s <;> simp [h, eq, ih, Std.HashMap.getElem?_insert]

-- 空作用域和单个局部名字无需建表。单名只求一次环境，仍保留重复槽。
def lookupOwners (env : Env) (ids : List Name) (order : List Slot) :=
  match ids with
  | [] => []
  | [x] =>
    let slot := env x
    order.filterMap fun s => if slot == some s then some x else none
  | _ => indexedOwners env ids order

@[csimp] theorem owners_eq_lookup : @owners = @lookupOwners := by
  funext env ids order
  match ids with
  | [] => simp [owners, lookupOwners]
  | [x] =>
    simp only [owners, lookupOwners]
    congr 1
    funext s
    cases h : env x == some s <;> simp [h]
  | a :: b :: rest => exact (indexedOwners_eq env _ order).symm

-- 移走的字段在 mid 中已为空。cleanup 实际发出的每个 free 都保留输入顺序。
private theorem cleanup_order {env mid last : Env} {locals : List Name} {ops : List Op}
    (unchanged : ∀ z ∈ locals, ∀ s, env z = some s → ∀ r, mid z = some r → r = s)
    (lo : lower mid (cleanup mid (owners env locals slots)) = some (last, ops)) :
    ∃ released, released.Sublist slots ∧ ops = frees released := by
  induction slots generalizing mid ops with
  | nil => cases lo; exact ⟨[], .slnil, rfl⟩
  | cons s rest ih =>
    cases found : locals.find? (fun z => env z == some s) with
    | none =>
      simp only [owners, List.filterMap_cons, found] at lo
      obtain ⟨xs, sub, eq⟩ := ih unchanged lo
      exact ⟨xs, sub.cons _, eq⟩
    | some z =>
      have mem := List.mem_of_find?_eq_some found
      have atZ : env z = some s := by simpa using List.find?_some found
      simp only [owners, List.filterMap_cons, found, cleanup] at lo
      cases live : mid z with
      | none =>
        rw [live] at lo
        obtain ⟨xs, sub, eq⟩ := ih unchanged lo
        exact ⟨xs, sub.cons _, eq⟩
      | some r =>
        have eq := unchanged z mem s atZ r live
        cases eq
        have keep : ∀ y ∈ locals, ∀ p, env y = some p → ∀ q, put mid z none y = some q → q = p := by
          intro y hy p orig q hp
          by_cases same : y = z
          · simp [put, same] at hp
          exact unchanged y hy p orig q (by simpa [put, same] using hp)
        simp [live, lower, resolve] at lo
        obtain ⟨⟨_, _⟩, tail, done⟩ := Option.bind_eq_some_iff.mp lo
        cases done
        obtain ⟨xs, sub, rfl⟩ := ih keep tail
        exact ⟨_ :: xs, sub.cons_cons _, rfl⟩

-- 原型只收创建记录、待退出的局部名和返回字段，清理次序由生成器决定。
-- 入口检查创建记录覆盖了活的局部名。出生先后来自外部记录，禁止槽位复用。
def generate (links : Links) (env : Env) (t : Table) (created : List Slot)
    (locals : List Name) (fields : Fields) : Option (Env × List Op) := do
  let names := owners env locals created.reverse
  if created.Nodup ∧ created.Pairwise (fun c p => (c, p) ∉ links) ∧
      (∀ z ∈ locals, env z = none ∨ z ∈ names) ∧
      (∀ f ∈ fields, f.2 ∉ locals) ∧ valid links t = true then
    let mid ← moveAll env names fields
    let (last, ops) ← lower mid (cleanup mid names)
    let u ← execute Table.step t ops
    if valid links u then some (last, ops) else none
  else none

theorem generate_sound {env last : Env} {created : List Slot} {fields : Fields}
    {locals : List Name} {ops : List Op} (ok : OwnOK env t)
    (pass : generate links env t created locals fields = some (last, ops)) :
    let names := owners env locals created.reverse
    handoff links env t names fields = some (last, ops) ∧
    (∀ z ∈ locals, env z = none ∨ z ∈ names) ∧
    ∃ released, released.Sublist created.reverse ∧ ops = frees released := by
  simp only [generate] at pass
  split at pass
  case isFalse => contradiction
  rename_i entry
  obtain ⟨_, age, cover, _, start⟩ := entry
  obtain ⟨mid, moved, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨u, ran, gate⟩ := Option.bind_eq_some_iff.mp rest
  split at gate
  case isFalse => contradiction
  rename_i finish
  cases gate
  obtain ⟨_, _, _, names, _⟩ := moveAll_sound ok moved
  have same : ∀ z ∈ locals, ∀ s, env z = some s → ∀ r, mid z = some r → r = s := by
    intro z mem s bound r hz
    have found := (cover z mem).resolve_left (by simp [bound])
    rw [names z found, bound] at hz
    split at hz <;> cases hz
    rfl
  obtain ⟨xs, sub, rfl⟩ := cleanup_order same lo
  have safe := (reverse_creation_iff age sub ((valid_iff _ _).mp start)
    (show Fragment t (frees xs) u from ran)).mpr ((valid_iff _ _).mp finish)
  exact ⟨by simp [handoff, moved, lo, safe, start], cover, xs, sub, rfl⟩

end SHITalgebra.Owner.Bundle
