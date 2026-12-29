import SHITalgebra.Derived.Concurrency.ChannelMoves
import SHITalgebra.Derived.Borrow.SharedRows

/-! 并存帧的同名绑定。实例号由上层分配，局部名在同一个有限范围内编号。
对每个已解析的资源键，比较现有 Move / Shared 与 ForkTree 的入口权限。 -/
namespace SHITalgebra.ScopeKeys
open Owner (Name Env OwnOK resolve transfer)
open Owner.SharedRows (Rows free source readers root add)
open ForkTree (Cut)
open Storage.Reactive (Rights)

-- 配对只用来复用已有的自然数名字表。并存实例不能仅靠栈深区分。
def key {w : Nat} (frame : Nat) (x : Fin w) : Name := w * frame + x.val

theorem key_eq {w a b : Nat} {x y : Fin w} :
    key a x = key b y ↔ a = b ∧ x = y := by
  constructor
  · intro eq
    have d := congrArg (· / w) eq
    have m := congrArg (· % w) eq
    have pos : w > 0 := Nat.zero_lt_of_lt x.isLt
    simp [key, Nat.mul_add_div pos, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt] at d
    simp [key, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at m
    exact ⟨d,Fin.ext m⟩
  · rintro ⟨rfl,rfl⟩; rfl

def access (e : Env) (rs : Rows) (x : Name) : Option Owner.Borrow.Mode :=
  if (e (root rs x)).isSome then some (if free rs x then .excl else .shared)
  else none

-- 一次只观察一个资源键 s。x 和 y 是父子帧中为该键解析出的名字。
def init (k : Cut) (s : Nat) (e : Env) (rs : Rows) (x y : Name) : Option (Env × Rows) :=
  if s ∈ k.moved then do
    guard (s ∉ k.shared)
    let op ← Owner.SharedRows.rewrite rs (.move x y)
    let (next,_) ← resolve e op
    return (next,rs)
  else if s ∈ k.shared then do
    let _ ← e (root rs x)
    guard (e y = none ∧ source rs y = none)
    return (e,add rs (root rs x) y)
  else some (e,rs)

variable {e : Env} {rs : Rows} {x y : Name} {k : Cut} {s : Nat}

def Fresh (e : Env) (rs : Rows) (y : Name) : Prop := e y = none ∧ free rs y = true

private theorem plain (h : free rs x = true) : source rs x = none := by
  simp [free] at h
  exact h.1

private theorem moved (fresh : Fresh e rs y) (ne : x ≠ y) (allowed : free rs x = true)
    (bound : (e x).isSome) :
    access (transfer e x y) rs x = none ∧
    access (transfer e x y) rs y = some .excl := by
  simp [access, root, plain allowed, plain fresh.2, transfer, Owner.swap, Ne.symm ne,
    fresh.1, bound, fresh.2]

private theorem shared (fresh : Fresh e rs y) (ne : x ≠ y)
    (bound : (e (root rs x)).isSome) :
    let out := add rs (root rs x) y
    access e out x = some .shared ∧ access e out y = some .shared := by
  have fy := plain fresh.2
  simp only [access, root, free, Owner.SharedRows.row, Owner.SharedRows.source_add fy,
    Owner.SharedRows.readers_add, ne, ↓reduceIte, Option.getD_some]
  unfold root at bound
  cases h : source rs x <;> simp [h] at bound ⊢ <;> grind

-- 成功时给出两帧的权限，失败时返回 none。父子使用不同的名字，s 是共同的资源键。
def localOK (k : Cut) (p : Rights) (s : Nat) : Prop :=
  (s ∈ k.moved → p s = some .excl ∧ s ∉ k.shared) ∧
  (s ∈ k.shared → (p s).isSome = true)

theorem init_iff {p : Rights} (entry : access e rs x = p s) (fresh : Fresh e rs y) :
    (init k s e rs x y).isSome = true ↔ localOK k p s := by
  have fy := plain fresh.2
  by_cases m : s ∈ k.moved
  · by_cases sh : s ∈ k.shared
    · simp [init, m, sh, guard, failure, localOK]
    · by_cases f : free rs x = true
      · cases src : e x <;>
          simp [localOK, ← entry, access, f, root, plain f, init, m, sh, Owner.SharedRows.rewrite,
            Owner.touched, fresh.2, fresh.1, resolve, guard, src]
      · simp [localOK, ← entry, access, f, init, m, sh, Owner.SharedRows.rewrite, Owner.touched, guard]
  · by_cases sh : s ∈ k.shared <;> cases src : e (root rs x) <;>
      simp [localOK, ← entry, access, init, m, sh, fresh.1, fy, guard, src]

theorem rights {p : Rights} {e' : Env} {rs' : Rows} (entry : access e rs x = p s)
    (fresh : Fresh e rs y) (ne : x ≠ y) (pass : init k s e rs x y = some (e',rs')) :
    access e' rs' x = k.parent p s ∧ access e' rs' y = k.child p s := by
  have ok := (init_iff entry fresh).mp (by rw [pass]; rfl)
  by_cases m : s ∈ k.moved
  · obtain ⟨excl,no⟩ := ok.1 m
    have f : free rs x = true := by
      rw [← entry] at excl
      unfold access at excl
      grind
    have bound : (e x).isSome := by
      cases src : e x <;> simp [← entry, access, root, plain f, src] at excl ⊢
    obtain ⟨slot,src⟩ := Option.isSome_iff_exists.mp bound
    simp [init, m, no, guard, Owner.SharedRows.rewrite, Owner.touched, f, fresh.2,
      resolve, src, fresh.1] at pass
    obtain ⟨rfl,rfl⟩ := pass
    simpa [Cut.parent, Cut.child, m, excl] using moved fresh ne f bound
  · by_cases sh : s ∈ k.shared
    · have bound : (e (root rs x)).isSome := by
        have h := ok.2 sh
        rw [← entry] at h
        unfold access at h
        grind
      obtain ⟨slot,src⟩ := Option.isSome_iff_exists.mp bound
      simp [init, m, sh, src, fresh.1, plain fresh.2, guard] at pass
      obtain ⟨rfl,rfl⟩ := pass
      simpa [Cut.parent, Cut.child, m, sh] using shared fresh ne bound
    · simp [init, m, sh] at pass
      obtain ⟨rfl,rfl⟩ := pass
      simp [Cut.parent, Cut.child, m, sh, ← entry, access, root, plain fresh.2, fresh.1]

-- 在入口有效时，单次初始化既不会增加所有者，也不会造出一个有两个来源的读者。
theorem preserves {t : Table} {e' : Env} {rs' : Rows}
    (own : OwnOK e t) (wf : Owner.SharedRows.WellFormed rs)
    (pass : init k s e rs x y = some (e',rs')) : OwnOK e' t ∧ Owner.SharedRows.WellFormed rs' := by
  by_cases m : s ∈ k.moved
  · by_cases sh : s ∈ k.shared
    · simp [init, m, sh, guard, failure] at pass
    by_cases avail : free rs x = true ∧ free rs y = true
    · cases src : e x <;> cases dst : e y <;>
        simp [init, m, sh, guard, Owner.SharedRows.rewrite, Owner.touched,
          avail.1, avail.2, resolve, src, dst] at pass
      obtain ⟨rfl,rfl⟩ := pass
      exact ⟨own.transfer x y,wf⟩
    · simp [init, m, sh, guard, Owner.SharedRows.rewrite, Owner.touched, avail] at pass
  · by_cases sh : s ∈ k.shared
    · simp [init, m, sh, guard, failure, Option.bind_eq_some_iff] at pass
      grind [Owner.SharedRows.WellFormed.extend]
    · simp [init, m, sh] at pass
      obtain ⟨rfl,rfl⟩ := pass
      exact ⟨own,wf⟩

-- 逐键比较，依赖入口已按身份消除别名。这里不把多次 init 顺序写回同一张表。
theorem fork_iff {p : Rights} {src dst : Nat → Name}
    (entry : ∀ i, access e rs (src i) = p i) (fresh : ∀ i, Fresh e rs (dst i)) :
    k.ok p = true ↔ ∀ i, (init k i e rs (src i) (dst i)).isSome = true := by
  simp only [init_iff (entry _) (fresh _), Cut.ok, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.not_eq_true', localOK]
  grind

-- 只观察消息所在槽。实例 0 保留给队列，任务 i 的实例为 i+1。
def only (x : Name) (slot : Slot) : Env := put Owner.empty x (some slot)

def localName {w : Nat} (i : Nat) (x : Fin w) := key (i+1) x

theorem relay {w : Nat} (sender receiver : Nat) (x : Fin w) (slot : Slot) :
    Owner.lower (only (localName sender x) slot)
      [.move (localName sender x) (key 0 x), .move (key 0 x) (localName receiver x)] =
      some (only (localName receiver x) slot, []) := by
  have left : key 0 x ≠ localName sender x := by simp [localName, key_eq]
  have right : key 0 x ≠ localName receiver x := by simp [localName, key_eq]
  rw [Owner.relay_move, ite_eq_left]
  · congr 2
    funext z
    simp only [transfer, Owner.swap, only, put, Owner.empty]
    grind
  · simp [only, put, Owner.empty, left, right]
    grind

open ForkTree.Task in
theorem handoff {w q sender receiver port : Nat} {x : Fin w}
    {a b c : Owner.Senders.State q} {f g : ForkTree.Task.Frame q} {l r : Owner.Borrow.Loans}
    (ok : a.Valid) (own : OwnOK a.box.env (project a.box.heap))
    (send : trySend a f sender l port x.val = (true,b))
    (take : receive b f receiver r x.val = some (c,g)) :
    ∃ slot, a.box.env x.val = some slot ∧ b.box.env q = some slot ∧ c.box.env x.val = some slot ∧
      Owner.lower (only (localName sender x) slot)
        [.move (localName sender x) (key 0 x), .move (key 0 x) (localName receiver x)] =
        some (only (localName receiver x) slot, []) ∧
      ∀ j, canGive c g j x.val = true ↔
        only (localName receiver x) slot (localName j x) = some slot := by
  obtain ⟨_,_,_,slot,before,queued,after,_,_,give,_⟩ :=
    ForkTree.Task.handoff ok own send take
  refine ⟨slot,before,queued,after,relay sender receiver x slot,?_⟩
  intro j
  simp [give, only, put, Owner.empty, localName, key_eq]

end SHITalgebra.ScopeKeys
