import SHITalgebra.Core.Borrow.Borrow

/-! 混合借用。表内只存当前可见的名字到槽号的映射，临时别名不承担所有权。
绑定限制和写限制均从当前词法路径得到。 -/
namespace SHITalgebra.Owner.MixedBorrow
open Borrow

-- 两个掩码描述当前路径。共享限制写入，两种借用都限制重新绑定。
structure Limits where
  free : Name → Bool := fun _ => true
  write : Name → Bool := fun _ => true

private def lock (free : Name → Bool) (x y z : Name) :=
  free z && !(z == x) && !(z == y)

def Limits.push (p : Limits) (m : Mode) (x y : Name) : Limits :=
  ⟨lock p.free x y, if m = .shared then lock p.write x y else p.write⟩

def Limits.permit (p : Limits) : Instr → Bool
  | .write x _ => p.write x
  | i => (touched i).all p.free

private def into (m : Mode) (v : Env) (x y : Name) : Env :=
  match m with
  | .shared => put v y (v x)
  | .excl => transfer v x y

private def leave (m : Mode) (v : Env) (x y : Name) : Env :=
  match m with
  | .shared => put v y none
  | .excl => transfer v y x

private def ready (p : Limits) (v : Env) (m : Mode) (x y : Name) : Bool :=
  p.free y && (v y).isNone && (v x).isSome && (m == .shared || p.write x)

private def chain (p : Option (Env × List Op)) (k : Env → Option (Env × List Op)) := do
  let (mid, xs) ← p
  let (out, ys) ← k mid
  return (out, xs ++ ys)

-- 共享只复制可读路径。退出使用实际出口表，不能还原整个入口。
def lowerBlock (p : Limits) (v : Env) : Code → Option (Env × List Op)
  | .atom i => if p.permit i then resolve v i else none
  | .seq u w => chain (lowerBlock p v u) (fun mid => lowerBlock p mid w)
  | .borrow m x y body =>
    if ready p v m x y then
      (lowerBlock (p.push m x y) (into m v x y) body).map fun (out, ops) =>
        (leave m out x y, ops)
    else none

variable {l : Loans} {e f : Env} {x y z r : Name} {s : Slot} {b : Code} {ops : List Instr}

variable {p : Limits} {m : Mode}

private def allows (l : Loans) (z : Name) (m : Mode) :=
  (l.gate (l.root z)).allows (l.root z) z m

private def view (l : Loans) (e : Env) : Env := fun z =>
  if allows l z .shared then e (l.root z) else none

private structure Good (l : Loans) (e : Env) (p : Limits) : Prop where
  access : ∀ z, allows l z .excl = (allows l z .shared && p.write z)
  openName : l.available = p.free
  fresh : ∀ z, p.free z → p.write z
  target : ∀ z r, l.alias z = some r → l.available r = false
  vacant : ∀ z, e z = none → l.alias z = none → l.available z = true

private theorem available (h : l.available z) :
    l.alias z = none ∧ l.gate z = .owned := by
  cases hg : l.gate z <;> simp [Loans.available, hg, Gate.openOwner] at h ⊢
  exact h

private theorem plain (h : l.available z) : view l e z = e z := by
  obtain ⟨a, g⟩ := available h
  simp [view, allows, Loans.root, a, g, Gate.allows]

private theorem locked (ok : Good l e p) :
    (l.extend (l.root x) y m).available = lock l.available x y := by
  funext z
  by_cases zy : z = y
  · simp [lock, Loans.extend, Loans.available, put, zy]
  by_cases hr : z = l.root x
  · have off : (l.extend (l.root x) y m).available z = false := by
      cases m <;> simp [Loans.available, Loans.extend, put, hr, Gate.openOwner]
    rw [off]
    cases h : l.alias x with
    | none => simp [Loans.root, h] at hr; simp [lock, hr]
    | some r => simp [Loans.root, h] at hr; simp [lock, hr, ok.target _ _ h]
  · have keep : (l.extend (l.root x) y m).available z = l.available z := by
      simp [Loans.available, Loans.extend, put, hr, zy]
    rw [keep]
    by_cases zx : z = x
    · cases h : l.alias x <;> simp_all [Loans.root, lock, Loans.available]
    simp [lock, beq_eq_false_iff_ne.mpr zy, beq_eq_false_iff_ne.mpr zx]


@[local simp] private theorem modes : (Mode.excl == Mode.shared) = false := by rfl

private theorem newName (m k : Mode) (l : Loans) (r y : Name) :
    allows (l.extend r y m) y k = (m == .excl || k == .shared) := by
  cases m <;> cases k <;> simp [allows, Loans.root, Loans.extend, put, Gate.allows]

-- 再借用只改变来源名和新名字的访问。其他共享读者保持原状。
private theorem other (yes : allows l x m) (neq : z ≠ y) (k : Mode) :
    allows (l.extend (l.root x) y m) z k =
      (allows l z k && (!(z == x) || (m == .shared && k == .shared))) := by
  have keep : (l.extend (l.root x) y m).root z = l.root z := by
    simp [Loans.root, Loans.extend, put, neq]
  unfold allows at *
  rw [keep]
  by_cases hr : l.root z = l.root x
  · rw [hr]
    cases m with
    | excl =>
      have off : z ≠ x → (l.gate (l.root x)).allows (l.root x) z k = false :=
        fun h => Bool.eq_false_iff.mpr fun g => h (exclusive_unique yes g).symm
      by_cases eq : z = x
      · subst z; cases k <;> simp [Loans.extend, put, Gate.allows, beq_eq_false_iff_ne.mpr neq]
      rw [off eq]
      simp [Loans.extend, put, Gate.allows, neq]
    | shared =>
      cases k with
      | shared => simp [Loans.extend, put, Gate.allows, neq]
      | excl =>
        have off : z ≠ x → (l.gate (l.root x)).allows (l.root x) z .excl = false :=
          fun h => Bool.eq_false_iff.mpr fun g => h (exclusive_unique g yes)
        by_cases eq : z = x
        · subst z; simp [Loans.extend, put, Gate.allows]
        rw [off eq]
        simp [Loans.extend, put, Gate.allows]
  have ne : z ≠ x := by rintro rfl; contradiction
  simp [Loans.extend, put, hr, beq_eq_false_iff_ne.mpr ne]

private theorem extend (ok : Good l e p) (src : e (l.root x) = some s)
    (fresh : l.available y) (yes : allows l x m) :
    Good (l.extend (l.root x) y m) e (p.push m x y) := by
  refine ⟨fun z => ?_, ?_, fun z h => ?_, fun z r edge => ?_, fun z empty clear => ?_⟩
  · by_cases eq : z = y
    · subst z
      have write := ok.fresh _ (ok.openName ▸ fresh)
      cases m <;> simp [newName, Limits.push, lock, write]
    rw [other yes eq, other yes eq, ok.access]
    cases m <;> simp [Limits.push, lock, beq_eq_false_iff_ne.mpr eq, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · rw [locked ok, ok.openName]; rfl
  · simp [Limits.push, lock] at h
    have write := ok.fresh _ h.1.1
    cases m <;> simp [Limits.push, lock, write, h.1.2, h.2]
  · by_cases h : z = y
    · simp [Loans.extend, put, h] at edge
      subst r
      cases m <;> simp [Loans.extend, Loans.available, put, Gate.openOwner]
    · simp [Loans.extend, put, h] at edge
      simp [locked ok, lock, ok.target _ _ edge]
  · have ne : z ≠ l.root x := by grind
    simp only [Loans.extend, put] at clear
    split at clear
    · contradiction
    simpa [Loans.available, Loans.extend, put, ne, *] using ok.vacant z empty clear

private theorem visible (ok : Good l e p) (yes : allows l x m) : allows l x .shared := by
  cases m with
  | shared => exact yes
  | excl => rw [ok.access, Bool.and_eq_true] at yes; exact yes.1

private theorem projected (ok : Good l e p) (yes : allows l x m)
    (dst : e y = none) (fresh : l.available y) (ne : x ≠ y) :
    view (l.extend (l.root x) y m) e = into m (view l e) x y := by
  have miss : view l e y = none := (plain fresh).trans dst
  funext z
  by_cases h : z = y
  · subst z
    have r : (l.extend (l.root x) y m).root y = l.root x := by simp [Loans.extend, Loans.root, put]
    unfold view
    rw [newName, r]
    cases m <;> simp [into, put, transfer, swap, Ne.symm ne, visible ok yes]
  have keep : (l.extend (l.root x) y m).root z = l.root z := by
    simp [Loans.root, Loans.extend, put, h]
  simp only [view, other yes h, keep]
  cases m with
  | shared => simp [into, put, h, view]
  | excl =>
    by_cases eq : z = x
    · subst z; simp [into, transfer, swap, miss]
    simp [into, transfer, swap, view, h, eq, beq_eq_false_iff_ne.mpr eq]

private theorem stable (pass : compile l e b = some (f, ops)) (held : l.available z = false) :
    f z = e z := by
  obtain ⟨raw, ran⟩ := replay pass
  have safe := protected_ops pass held
  clear pass
  induction ops generalizing e raw with
  | nil => cases ran; rfl
  | cons i rest ih =>
    obtain ⟨⟨mid, _⟩, first, after⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp after
    cases eq
    rw [ih _ tail (fun j mem => safe j (List.mem_cons_of_mem i mem))]
    have protect := safe i (by simp)
    cases i <;> simp [Protect] at protect <;> simp [resolve, Option.bind_eq_some_iff] at first
    case create => rw [← first.2.1]; simp only [put]; grind
    case move => rw [← first.2.2.1]; simp only [transfer, swap]; grind
    case free => obtain ⟨_, _, rfl, _⟩ := first; simp only [put]; grind
    case read => obtain ⟨_, _, rfl, _⟩ := first; rfl
    case write => obtain ⟨_, _, rfl, _⟩ := first; rfl

private theorem after (ok : Good l e p) (pass : compile l e b = some (f, ops)) : Good l f p := by
  refine { ok with vacant := ?_ }
  intro z empty clear
  cases held : l.available z
  · rw [stable pass held] at empty
    exact held.symm.trans (ok.vacant z empty clear)
  rfl

private theorem apart (ok : Good l e p) (free : l.available x) (ne : z ≠ x) : l.root z ≠ x := by
  cases h : l.alias z with
  | none => simpa [Loans.root, h]
  | some r =>
    have blocked := ok.target _ _ h
    simp [Loans.root, h]
    grind

private theorem put_view (ok : Good l e p) (free : l.available x) (v : Option Slot) :
    view l (put e x v) = put (view l e) x v := by
  funext z
  by_cases h : z = x
  · subst z; simp [plain free, put]
  simp [view, put, h, apart ok free h]

private theorem move_view (ok : Good l e p) (hx : l.available x) (hy : l.available y) :
    view l (transfer e x y) = transfer (view l e) x y := by
  funext z
  by_cases h : z = x
  · subst z; rw [plain hx]; simp [transfer, swap, plain hy]
  by_cases k : z = y
  · subst z; rw [plain hy]; simp [transfer, swap, h, plain hx]
  simp [view, transfer, swap, h, k, apart ok hx h, apart ok hy k]

private def original (l : Loans) (e : Env) (b : Code) := do
  let (_, code) ← compile l e b
  lower e code

private def projectOut (l : Loans) (p : Env × List Op) := (view l p.1, p.2)

private theorem atom (ok : Good l e p) (i : Instr) :
    lowerBlock p (view l e) (.atom i) = (original l e (.atom i)).map (projectOut l) := by
  cases i with
  | create x a n | free x =>
    cases h : l.available x
    · simp [lowerBlock, Limits.permit, ← ok.openName, touched, original, compile, authorize, h]
    cases v : e x <;>
      simp [lowerBlock, Limits.permit, ← ok.openName, touched, original, compile, authorize, h, lower, resolve, plain h, v,
        projectOut, put_view ok h]
  | move x y =>
    cases hx : l.available x <;> cases hy : l.available y <;>
      simp [lowerBlock, Limits.permit, ← ok.openName, touched, original, compile, authorize, hx, hy]
    cases u : e x <;> cases v : e y <;>
      simp [lower, resolve, plain hx, plain hy, u, v, projectOut, move_view ok hx hy]
  | read x =>
    cases h : allows l x .shared <;> cases v : e (l.root x) <;>
      simp [lowerBlock, Limits.permit, touched, original, compile, authorize, ← allows.eq_def,
        h, lower, resolve, v, projectOut, view]
  | write x n =>
    cases h : allows l x .shared <;> cases k : p.write x <;> cases v : e (l.root x) <;>
      simp [lowerBlock, Limits.permit, original, compile, authorize, ← allows.eq_def, ok.access,
        k, h, lower, resolve, v, projectOut, view]

private theorem original_seq (l : Loans) (e : Env) (u v : Code) :
    original l e (.seq u v) = chain (original l e u) (fun f => original l f v) := by
  unfold original
  cases h : compile l e u with
  | none => simp [compile, chain, h]
  | some pair =>
    obtain ⟨f, xs⟩ := pair
    obtain ⟨raw, ran⟩ := replay h
    cases k : compile l f v <;> simp [compile, chain, h, ran, k, lower_append]

private theorem entered (ok : Good l e p) :
    (∃ inner, enter l e m x y = some inner) ↔ ready p (view l e) m x y = true := by
  simp only [ready, Bool.and_eq_true, Option.isNone_iff_eq_none, ← ok.openName]
  constructor
  · rintro ⟨_, pass⟩
    obtain ⟨⟨s, src⟩, dst, clear, yes, _⟩ := enter_iff.mp pass
    have h := ok.vacant _ dst clear
    change allows l x m = true at yes
    refine ⟨⟨⟨h, (plain h).trans dst⟩, by simp [view, visible ok yes, src]⟩, ?_⟩
    cases m with
    | shared => rfl
    | excl => rw [ok.access, Bool.and_eq_true] at yes; simp [yes.2]
  · rintro ⟨⟨⟨fresh, dst⟩, hit⟩, write⟩
    rw [plain fresh] at dst
    unfold view at hit
    split at hit
    next read =>
      refine ⟨_, enter_iff.mpr ⟨Option.isSome_iff_exists.mp hit, dst,
        (available fresh).1, ?_, rfl⟩⟩
      change allows l x m = true
      cases m with
      | shared => exact read
      | excl => simpa [ok.access, read] using write
    next => contradiction

-- 借用期间只保护这一层相关的名字。其他资源的改动留在实际出口中。
private theorem restore (ok : Good l e p) {inner : Loans}
    (entry : enter l e m x y = some inner) (pass : compile inner e b = some (f, ops)) :
    leave m (view inner f) x y = view l f := by
  have outer := after ok (b := .borrow m x y b) (f := f) (ops := ops)
    (by simp [compile, entry, pass])
  obtain ⟨⟨s, src⟩, dst, clear, yes, rfl⟩ := enter_iff.mp entry
  have fresh := ok.vacant _ dst clear
  have vacant : f y = none :=
    (stable pass (by simp [Loans.extend, Loans.available, put])).trans dst
  have miss : view l f y = none := (plain fresh).trans vacant
  have hit : view l e x = some s := by simp [view, visible ok (m := m) yes, src]
  have nx : view l e y = none := (plain fresh).trans dst
  have ne : x ≠ y := by grind
  rw [projected outer (m := m) yes vacant fresh ne]
  cases m with
  | excl => exact transfer_back (view l f) x y
  | shared =>
    funext z
    by_cases h : z = y <;> simp [leave, into, put, h, miss]

private theorem simulate (ok : Good l e p) (b : Code) :
    lowerBlock p (view l e) b = (original l e b).map (projectOut l) := by
  induction b generalizing p l e with
  | atom i => exact atom ok i
  | seq u v left right =>
    rw [lowerBlock, original_seq, left ok]
    cases first : compile l e u with
    | none => simp [chain, original, first]
    | some pair =>
      obtain ⟨mid, xs⟩ := pair
      obtain ⟨raw, ran⟩ := replay first
      have eq := right (after ok first)
      simp only [chain, show original l e u = some (mid, raw) by simp [original, first, ran]]
      cases h : original l mid v <;> simp [projectOut, h] at eq ⊢ <;> simp [eq]
  | borrow m x y body ih =>
    rw [lowerBlock]
    cases entry : enter l e m x y with
    | none =>
      have no := mt (entered (m := m) (x := x) (y := y) ok).mpr (by simp [entry])
      simp [no, original, compile, entry]
    | some inner =>
      have yes := (entered ok).mp ⟨_, entry⟩
      obtain ⟨⟨s, src⟩, dst, clear, allow, rfl⟩ := enter_iff.mp entry
      have fresh := ok.vacant _ dst clear
      have hit : view l e x = some s := by simp [view, visible ok (m := m) allow, src]
      have miss : view l e y = none := (plain fresh).trans dst
      have ne : x ≠ y := by grind
      have eq := ih (extend ok src fresh (m := m) allow)
      rw [projected ok (m := m) allow dst fresh ne] at eq
      simp [yes, eq, original, compile, entry]
      cases pass : compile (l.extend (l.root x) y m) e body with
      | none => rfl
      | some pair =>
        obtain ⟨f, xs⟩ := pair
        obtain ⟨raw, ran⟩ := replay pass
        simp [ran, projectOut, restore ok entry pass]

-- 不对两种借用的嵌套顺序或深度加限制。失败、实际出口与顺序槽位指令均一致。
theorem equivalent (e : Env) (b : Code) :
    lowerBlock {} e b = (do
      let (_, code) ← compile {} e b
      lower e code) := by
  have ok : Good {} e {} := by
    constructor <;> intros <;> simp_all [allows, Loans.root, Loans.available,
      Gate.allows, Gate.openOwner]
    rfl
  have same (f : Env) : view {} f = f := by funext z; exact plain (by rfl)
  have idOut : projectOut {} = id := by funext ⟨f, xs⟩; simp [projectOut, same]
  have h := simulate ok b
  rw [same, idOut, Option.map_id] at h
  exact h

def CRWF : Op → Prop
  | .create .. | .use (.slot _) .read | .use (.slot _) (.write _) | .use (.slot _) .free => True
  | _ => False

private theorem one {i : Instr} {raw : List Op} (pass : resolve e i = some (f, raw)) :
    ∀ op ∈ raw, CRWF op := by
  cases i with
  | create x _ _ | read x | write x _ | free x =>
    cases h : e x <;> simp [resolve, h] at pass
    all_goals obtain ⟨_, rfl⟩ := pass; simp [CRWF]
  | move x y =>
    cases h : e x <;> cases k : e y <;> simp [resolve, h, k] at pass
    obtain ⟨_, rfl⟩ := pass
    simp

theorem lower_crwf {raw : List Op} (pass : lower e ops = some (f, raw)) :
    ∀ op ∈ raw, CRWF op := by
  induction ops generalizing e raw with
  | nil => cases pass; simp
  | cons i rest ih =>
    obtain ⟨⟨mid, xs⟩, first, tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, ys⟩, last, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    intro op mem
    exact (List.mem_append.mp mem).elim (one first op) (ih last op)

theorem crwf {raw : List Op} (pass : lowerBlock {} e b = some (f, raw)) :
    ∀ op ∈ raw, CRWF op := by
  rw [equivalent] at pass
  obtain ⟨⟨_, _⟩, _, lowered⟩ := Option.bind_eq_some_iff.mp pass
  exact lower_crwf lowered

end SHITalgebra.Owner.MixedBorrow
