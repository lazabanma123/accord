import SHITalgebra.Derived.Borrow.ExclMove

/-! 仅含独占借用的块。对原始指令检查绑定限制，块边界生成的 Move 不再按用户指令检查。 -/
namespace SHITalgebra.Owner.NestedExcl
open Borrow

def onlyExcl : Code → Prop
  | .atom _ => True
  | .seq u v => onlyExcl u ∧ onlyExcl v
  | .borrow m _ _ body => m = .excl ∧ onlyExcl body

private def lock (free : Name → Bool) (x y z : Name) :=
  free z && !(z == x) && !(z == y)

-- free 只记录允许改变绑定的名字。再借用时，源由 Move 验证，目标还必须未被保留。
def expand (free : Name → Bool) : Code → Option (List Instr)
  | .atom i => if (touched i).all free then some [i] else none
  | .seq u v => do
    let a ← expand free u
    let b ← expand free v
    return a ++ b
  | .borrow .excl x y body => do
    guard (free y)
    let code ← expand (lock free x y) body
    return ExclMove.wrap x y code
  | .borrow .shared .. => none

variable {l : Loans} {e f : Env} {x y z r : Name} {s : Slot} {b : Code} {ops : List Instr}

-- 仅证明使用。把词法环境投影成当前可访问的名字到槽的映射。
private def view (l : Loans) (e : Env) : Env := fun x =>
  if (l.gate (l.root x)).allows (l.root x) x .excl then e (l.root x) else none

private structure Good (l : Loans) (e : Env) : Prop where
  write : ∀ r, (l.gate r).frozen = false
  target : ∀ z r, l.alias z = some r → l.available r = false
  vacant : ∀ z, e z = none → l.alias z = none → l.available z = true

private theorem available (h : l.available z) :
    l.alias z = none ∧ l.gate z = .owned := by
  cases hg : l.gate z <;> simp [Loans.available, hg, Gate.openOwner] at h ⊢
  exact h

private theorem plain (h : l.available z) : view l e z = e z := by
  obtain ⟨a, g⟩ := available h
  simp [view, Loans.root, a, g, Gate.allows]

private theorem locked (ok : Good l e) :
    (l.extend (l.root x) y .excl).available = lock l.available x y := by
  funext z
  by_cases zy : z = y
  · simp [lock, Loans.extend, Loans.available, put, zy]
  by_cases hr : z = l.root x
  · have off : (l.extend (l.root x) y .excl).available z = false := by
      simp [Loans.available, Loans.extend, put, hr, Gate.openOwner]
    rw [off]
    cases h : l.alias x with
    | none => simp [Loans.root, h] at hr; simp [lock, hr]
    | some r => simp [Loans.root, h] at hr; simp [lock, hr, ok.target _ _ h]
  · have keep : (l.extend (l.root x) y .excl).available z = l.available z := by
      simp [Loans.available, Loans.extend, put, hr, zy]
    rw [keep]
    by_cases zx : z = x
    · cases h : l.alias x <;> simp_all [Loans.root, lock, Loans.available]
    simp [lock, beq_eq_false_iff_ne.mpr zy, beq_eq_false_iff_ne.mpr zx]

private theorem extend (ok : Good l e) (src : e (l.root x) = some s)
    : Good (l.extend (l.root x) y .excl) e := by
  refine ⟨fun r => ?_, fun z r edge => ?_, fun z empty clear => ?_⟩
  · by_cases hr : r = l.root x <;> simp [Loans.extend, put, hr, ok.write]
    rfl
  · by_cases h : z = y
    · simp [Loans.extend, put, h] at edge
      subst r
      simp [Loans.extend, Loans.available, put, Gate.openOwner]
    · simp [Loans.extend, put, h] at edge
      simp [locked ok, lock, ok.target _ _ edge]
  · have ne : z ≠ l.root x := by grind
    simp only [Loans.extend, put] at clear
    split at clear
    · contradiction
    simpa [Loans.available, Loans.extend, put, ne, *] using ok.vacant z empty clear

private theorem transferred (src : view l e x = some s) (fresh : l.available y)
    (dst : e y = none) : view (l.extend (l.root x) y .excl) e = transfer (view l e) x y := by
  have ne : y ≠ x := by
    rintro rfl
    rw [plain fresh, dst] at src
    contradiction
  unfold view at src
  split at src
  next allow =>
    funext z
    by_cases hy : z = y
    · subst z
      simp [transfer, swap, ne]
      simp only [view, allow, ite_true]
      simp [Loans.extend, Loans.root, put, Gate.allows]
    by_cases hx : z = x
    · subst z
      simp [transfer, swap, plain fresh, dst]
      simp [view, Loans.extend, Loans.root, put, Ne.symm ne, Gate.allows]
    by_cases hr : l.root z = l.root x
    · have deny : (l.gate (l.root x)).allows (l.root x) z .excl = false := by
        exact Bool.eq_false_iff.mpr fun h => hx (exclusive_unique allow h).symm
      simp only [Loans.root] at hr deny
      simp [view, transfer, swap, hx, hy, Loans.extend, Loans.root, put, hr, deny]
      simp [Gate.allows, hy]
    · simp only [Loans.root] at hr
      simp [view, transfer, swap, hx, hy, Loans.extend, Loans.root, put, hr]
  next => contradiction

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

private theorem after (ok : Good l e) (pass : compile l e b = some (f, ops)) : Good l f := by
  refine { ok with vacant := ?_ }
  intro z empty clear
  cases held : l.available z
  · rw [stable pass held] at empty
    exact held.symm.trans (ok.vacant z empty clear)
  rfl

private theorem apart (ok : Good l e) (free : l.available x) (ne : z ≠ x) : l.root z ≠ x := by
  cases h : l.alias z with
  | none => simpa [Loans.root, h]
  | some r =>
    have blocked := ok.target _ _ h
    simp [Loans.root, h]
    grind

private theorem put_view (ok : Good l e) (free : l.available x) (v : Option Slot) :
    view l (put e x v) = put (view l e) x v := by
  funext z
  by_cases h : z = x
  · subst z; simp [plain free, put]
  simp [view, put, h, apart ok free h]

private theorem move_view (ok : Good l e) (hx : l.available x) (hy : l.available y) :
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

private def moved (free : Name → Bool) (e : Env) (b : Code) := do
  let code ← expand free b
  lower e code

private def projectOut (l : Loans) (p : Env × List Op) := (view l p.1, p.2)

private theorem atom (ok : Good l e) (i : Instr) :
    moved l.available (view l e) (.atom i) = (original l e (.atom i)).map (projectOut l) := by
  cases i with
  | create x a n | free x =>
    cases h : l.available x
    · simp [moved, expand, touched, original, compile, authorize, h]
    cases v : e x <;>
      simp [moved, expand, touched, original, compile, authorize, h, lower, resolve, plain h, v,
        projectOut, put_view ok h]
  | move x y =>
    cases hx : l.available x <;> cases hy : l.available y <;>
      simp [moved, expand, touched, original, compile, authorize, hx, hy]
    cases u : e x <;> cases v : e y <;>
      simp [lower, resolve, plain hx, plain hy, u, v, projectOut, move_view ok hx hy]
  | read x | write x _ =>
    have same : (l.gate (l.root x)).allows (l.root x) x .shared =
        (l.gate (l.root x)).allows (l.root x) x .excl := by
      have g := ok.write (l.root x)
      cases h : l.gate (l.root x) <;> simp [Gate.allows, Gate.frozen, h] at g ⊢
    cases h : (l.gate (l.root x)).allows (l.root x) x .excl <;> cases v : e (l.root x) <;>
      simp [moved, expand, touched, original, compile, authorize, same, h, lower, resolve, v,
        projectOut, view]

private def chain (p : Option (Env × List Op)) (k : Env → Option (Env × List Op)) := do
  let (mid, xs) ← p
  let (out, ys) ← k mid
  return (out, xs ++ ys)

private theorem moved_seq (free : Name → Bool) (e : Env) (u v : Code) :
    moved free e (.seq u v) = chain (moved free e u) (fun f => moved free f v) := by
  unfold moved
  cases h : expand free u with
  | none => simp [expand, chain,h]
  | some xs =>
    cases k : expand free v <;> cases hl : lower e xs <;> simp [expand, chain, lower_append, *]

private theorem original_seq (l : Loans) (e : Env) (u v : Code) :
    original l e (.seq u v) = chain (original l e u) (fun f => original l f v) := by
  unfold original
  cases h : compile l e u with
  | none => simp [compile, chain, h]
  | some pair =>
    obtain ⟨f, xs⟩ := pair
    obtain ⟨raw, ran⟩ := replay h
    cases k : compile l f v <;> simp [compile, chain, h, ran, k, lower_append]

private theorem moved_block (free : Name → Bool) (e : Env) (x y : Name) (b : Code) :
    moved free e (.borrow .excl x y b) =
      (do
        guard (free y)
        let (mid, _) ← resolve e (.move x y)
        let (out, raw) ← moved (lock free x y) mid b
        let (last, _) ← resolve out (.move y x)
        return (last, raw)) := by
  cases g : free y
  · simp [moved, expand, g, guard]; rfl
  cases src : e x with
  | none => cases ex : expand (lock free x y) b <;>
      simp [moved, expand, guard, resolve, ExclMove.wrap, lower, *]
  | some s =>
    cases dst : e y <;> cases ex : expand (lock free x y) b <;>
      simp [moved, expand, guard, resolve, ExclMove.wrap, lower, lower_append, *]
    rename_i code
    cases lower (transfer e x y) code with
    | none => rfl
    | some p =>
      obtain ⟨out, raw⟩ := p
      cases h : out y <;> cases k : out x <;> simp [h, k]

private theorem entered (ok : Good l e) :
    (∃ inner, enter l e .excl x y = some inner) ↔
      l.available y = true ∧ (view l e x).isSome ∧ view l e y = none := by
  constructor
  · rintro ⟨_, pass⟩
    obtain ⟨⟨s, src⟩, dst, clear, yes, _⟩ := enter_iff.mp pass
    have h := ok.vacant _ dst clear
    exact ⟨h, by simp [view, yes, src], (plain h).trans dst⟩
  · rintro ⟨free, src, dst⟩
    rw [plain free] at dst
    unfold view at src
    split at src
    next yes => exact ⟨_, enter_iff.mpr ⟨Option.isSome_iff_exists.mp src, dst,
      (available free).1, yes, rfl⟩⟩
    next => contradiction

-- 返回时仅撤销这次交换，保留借用体对其他资源的改动。
private theorem giveBack (ok : Good l e) {inner : Loans}
    (entry : enter l e .excl x y = some inner) (pass : compile inner e b = some (f, ops)) :
    resolve (view inner f) (.move y x) = some (view l f, []) := by
  obtain ⟨⟨s, src⟩, dst, clear, allow, rfl⟩ := enter_iff.mp entry
  have fresh := ok.vacant _ dst clear
  have root : f (l.root x) = some s :=
    (stable pass (by simp [Loans.extend, Loans.available, put, Gate.openOwner])).trans src
  have vacant : f y = none :=
    (stable pass (by simp [Loans.extend, Loans.available, put])).trans dst
  have hit : view l f x = some s := by simp [view, allow, root]
  have miss : view l f y = none := (plain fresh).trans vacant
  rw [transferred hit fresh vacant]
  exact move_back hit miss

private theorem simulate (ok : Good l e) (pure : onlyExcl b) :
    moved l.available (view l e) b = (original l e b).map (projectOut l) := by
  induction b generalizing l e with
  | atom i => exact atom ok i
  | seq u v left right =>
    obtain ⟨a,b⟩ := pure
    rw [moved_seq, original_seq, left ok a]
    cases first : compile l e u with
    | none => simp [chain, original, first]
    | some pair =>
      obtain ⟨mid, xs⟩ := pair
      obtain ⟨raw, ran⟩ := replay first
      have eq := right (after ok first) b
      simp only [chain, show original l e u = some (mid, raw) by simp [original, first, ran]]
      cases h : original l mid v <;> simp [projectOut, h] at eq ⊢ <;> simp [eq]
  | borrow m x y body ih =>
    obtain ⟨rfl, sub⟩ := pure
    rw [moved_block]
    cases entry : enter l e .excl x y with
    | none =>
      have no := mt (entered (x := x) (y := y) ok).mpr (by simp [entry])
      cases g : l.available y
      · simp [guard, original, compile, entry]
      cases src : view l e x <;> cases dst : view l e y <;>
        simp [g, src, dst, guard, resolve, original, compile, entry] at no ⊢
    | some inner =>
      have ⟨free, someX, miss⟩ := (entered ok).mp ⟨_, entry⟩
      obtain ⟨s, hit⟩ := Option.isSome_iff_exists.mp someX
      obtain ⟨⟨_, src⟩, dst, _, _, rfl⟩ := enter_iff.mp entry
      have eq := ih (extend (y := y) ok src) sub
      rw [locked ok, transferred hit free dst] at eq
      have first : resolve (view l e) (.move x y) = some (transfer (view l e) x y, []) := by
        simp [resolve, hit, miss]
      simp [free, guard, first, eq, original, compile, entry]
      cases pass : compile (l.extend (l.root x) y .excl) e body with
      | none => rfl
      | some pair =>
        obtain ⟨f, xs⟩ := pair
        obtain ⟨raw, ran⟩ := replay pass
        have back := giveBack ok entry pass
        simp [ran, projectOut, back]

-- 两侧同时拒绝，或给出相同的出口环境和相同的槽位指令。
theorem equivalent (e : Env) (b : Code) (pure : onlyExcl b) :
    (do
      let code ← expand (fun _ => true) b
      lower e code) =
    (do
      let (_, code) ← compile {} e b
      lower e code) := by
  have ok : Good {} e := ⟨fun _ => rfl, by simp, by intros; rfl⟩
  have same (f : Env) : view {} f = f := by funext z; exact plain (by rfl)
  have idOut : projectOut {} = id := by funext ⟨f, xs⟩; simp [projectOut, same]
  have h := simulate ok pure
  rw [same, idOut, Option.map_id] at h
  exact h

end SHITalgebra.Owner.NestedExcl
