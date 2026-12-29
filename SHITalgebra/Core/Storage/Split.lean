import SHITalgebra.Core.Storage.Partition

/-! 一块已独占的普通存储。只有当前可用的名字才能读写或继续拆分。
每段按相对长度依次切出，匿名段没有访问入口。 -/
namespace SHITalgebra.Owner.Split
open Storage (Block)
open Storage.Partition (left right Inside)

inductive Path where
  | vacant
  | suspended
  | active (r : Block)
  deriving DecidableEq, Repr

abbrev Env := Name → Path
abbrev Pieces := List (Option Name × Nat)

def single (x : Name) (r : Block) : Env := put (fun _ => .vacant) x (.active r)

def add (e : Env) (r : Block) : Option Name → Option Env
  | none => some e
  | some x => if e x = .vacant then some (put e x (.active r)) else none

def install (e : Env) (r : Block) : Pieces → Option Env
  | [] => if r.size = 0 then some e else none
  | (x, n) :: tail => do
    if n > r.size then none else
      let next ← add e (left r n) x
      install next (right r n) tail

def enter (e : Env) (x : Name) (pieces : Pieces) : Option Env :=
  match e x with
  | .active r => install (put e x .suspended) r pieces
  | _ => none

-- 单个视图也用同一套拆分规则。长度总和检查会拒绝倒置和越界的端点。
def middle (size lo hi : Nat) (x : Name) : Pieces :=
  [(none, lo), (some x, hi - lo), (none, size - hi)]

-- 用绝对地址独立描述分段后该由哪个名字访问字节。
def route (base : Nat) (a : Nat) : Pieces → Option Name
  | [] => none
  | (x, n) :: tail =>
    if base ≤ a ∧ a < base + n then x else route (base + n) a tail

def Contains (r : Block) (a : Nat) : Prop := r.base ≤ a ∧ a < r.base + r.size

def Can (e : Env) (x : Name) (a : Nat) : Prop :=
  ∃ r, e x = .active r ∧ Contains r a

def Exclusive (e : Env) : Prop :=
  ∀ ⦃x y a⦄, Can e x a → Can e y a → x = y

variable {e f : Env} {r : Block} {x y : Name} {ps : Pieces}

theorem single_exclusive (x : Name) (r : Block) : Exclusive (single x r) := by
  rintro i j _ ⟨_, hi, _⟩ ⟨_, hj, _⟩
  simp [single, put] at hi hj
  split at hi <;> split at hj <;> grind

private theorem head_spec {name : Option Name} (pass : add e r name = some f) (z a : Nat) :
    Can f z a ↔ Can e z a ∨ (Contains r a ∧ name = some z) := by
  cases name with
  | none => cases pass; simp
  | some w =>
    simp [add] at pass
    obtain ⟨vacant, rfl⟩ := pass
    by_cases eq : z = w
    · subst z
      simp [Can, put, vacant]
    · simp [Can, put, eq, Ne.symm eq]

theorem install_spec (pass : install e r ps = some f) (z a : Nat) :
    Can f z a ↔ Can e z a ∨ (Contains r a ∧ route r.base a ps = some z) := by
  induction ps generalizing e r with
  | nil =>
    simp [install] at pass
    obtain ⟨_, rfl⟩ := pass
    simp [route]
  | cons piece tail ih =>
    obtain ⟨name, n⟩ := piece
    rw [install] at pass
    split at pass
    · contradiction
    rename_i fits
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp pass
    rw [ih more, head_spec first]
    simp only [left, right, Contains, route]
    split <;> grind

private theorem kept (pass : install e r ps = some f) (used : e x ≠ .vacant) :
    f x = e x := by
  induction ps generalizing e r with
  | nil => simp [install] at pass; exact congrFun pass.2.symm x
  | cons piece tail ih =>
    obtain ⟨name, n⟩ := piece
    rw [install] at pass
    split at pass
    · contradiction
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp pass
    have eq : mid x = e x := by
      cases name with
      | none => cases first; rfl
      | some z =>
        simp [add] at first
        obtain ⟨fresh, rfl⟩ := first
        have ne : x ≠ z := by rintro rfl; contradiction
        simp [put, ne]
    exact (ih more (by rw [eq]; exact used)).trans eq

theorem occupied (pass : enter e x ps = some f) (used : e y ≠ .vacant) :
    f y ≠ .vacant := by
  unfold enter at pass
  split at pass <;> try contradiction
  have h : put e x Path.suspended y ≠ .vacant := by
    unfold put
    split <;> simp [used]
  rw [kept pass h]
  exact h

theorem enter_spec (pass : enter e x ps = some f) :
    ∃ p, e x = .active p ∧ f x = .suspended ∧
      (∀ z, e z = .suspended → f z = .suspended) ∧
      ∀ z a, Can f z a ↔ (z ≠ x ∧ Can e z a) ∨
        (Contains p a ∧ route p.base a ps = some z) := by
  unfold enter at pass
  split at pass <;> try contradiction
  rename_i p active
  have suspend : (put e x Path.suspended) x = .suspended := by simp [put]
  refine ⟨p, active, (kept pass (by simp [put])).trans suspend, ?_, ?_⟩
  · intro z blocked
    have old : put e x Path.suspended z = .suspended := by simp [put, blocked]
    exact (kept pass (by rw [old]; simp)).trans old
  · intro z a
    rw [install_spec pass]
    by_cases eq : z = x <;> simp [Can, put, eq]

theorem enter_exclusive (before : Exclusive e) (pass : enter e x ps = some f) :
    Exclusive f := by
  obtain ⟨p, active, _, _, spec⟩ := enter_spec pass
  intro u v a hu hv
  have parent (inside : Contains p a) : Can e x a := ⟨p, active, inside⟩
  rcases (spec u a).mp hu with ⟨ne, old⟩ | ⟨inside, here⟩ <;>
    rcases (spec v a).mp hv with ⟨ne', old'⟩ | ⟨inside', here'⟩
  · exact before old old'
  · exact False.elim (ne (before old (parent inside')))
  · exact False.elim (ne' (before old' (parent inside)))
  · exact Option.some.inj (here.symm.trans here')

-- 同一条词法嵌套路径上，已暂停的名字不能借由重名重新启用。
inductive Descends (start : Env) : Env → Prop where
  | here : Descends start start
  | down {outer inner z pieces} : Descends start outer →
      enter outer z pieces = some inner → Descends start inner

theorem nested (ok : Exclusive e) (first : enter e x ps = some f)
    {inner : Env} (depth : Descends f inner) : Exclusive inner ∧ inner x = .suspended := by
  induction depth with
  | here => exact ⟨enter_exclusive ok first, (enter_spec first).choose_spec.2.1⟩
  | down _ step ih =>
    obtain ⟨_, _, _, kept, _⟩ := enter_spec step
    exact ⟨enter_exclusive ih.1 step, kept x ih.2⟩

-- 无论是否为空，派生视图都使用原存储实例，不能跑到父区间外。
private theorem install_inside (pass : install e r ps = some f)
    {z : Name} {b : Block} (active : f z = .active b) : e z = .active b ∨ Inside b r := by
  induction ps generalizing e r with
  | nil =>
    simp [install] at pass
    exact .inl (pass.2.symm ▸ active)
  | cons piece tail ih =>
    obtain ⟨name, n⟩ := piece
    rw [install] at pass
    split at pass
    · contradiction
    rename_i fits
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp pass
    rcases ih more with prior | sub
    · cases name with
      | none => cases first; exact .inl prior
      | some w =>
        simp [add] at first
        obtain ⟨_, rfl⟩ := first
        by_cases eq : z = w
        · simp [put, eq] at prior
          subst b
          right
          simp [Inside, left]
          omega
        · exact .inl (by simpa [put, eq] using prior)
    · right
      simp only [Inside, right] at sub ⊢
      exact ⟨sub.1, by omega, by omega⟩

theorem child_inside (pass : enter e x ps = some f) (parent : e x = .active r)
    {z : Name} {b : Block} (fresh : e z = .vacant) (active : f z = .active b) :
    Inside b r := by
  simp only [enter, parent] at pass
  exact (install_inside pass active).resolve_left (by unfold put; split <;> simp [fresh])

theorem middle_iff (parent : e x = .active r) (fresh : e y = .vacant) (lo hi : Nat) :
    (enter e x (middle r.size lo hi y)).isSome = true ↔ lo ≤ hi ∧ hi ≤ r.size := by
  have ne : y ≠ x := by rintro rfl; simp [parent] at fresh
  simp [enter, parent, middle, install, add, right, put, ne, fresh]
  grind

theorem middle_route {lo hi : Nat} (bounds : lo ≤ hi ∧ hi ≤ r.size)
    (a : Nat) (inRange : Contains r a) :
    route r.base a (middle r.size lo hi y) =
      if r.base + lo ≤ a ∧ a < r.base + hi then some y else none := by
  simp only [middle, route, Contains] at *
  grind

-- 在固定的独占存储内仅有读写。发射结果只含绝对地址和动作。
inductive Action where
  | read
  | write (v : Nat)
  deriving Repr, DecidableEq

structure Event where
  addr : Nat
  action : Action
  deriving Repr, DecidableEq

inductive Code where
  | access (x : Name) (offset : Nat) (action : Action)
  | seq (first rest : Code)
  | split (x : Name) (pieces : Pieces) (body : Code)
  deriving Repr

def compile (e : Env) : Code → Option (List Event)
  | .access z i act =>
    match e z with
    | .active b => if i < b.size then some [⟨b.base + i, act⟩] else none
    | _ => none
  | .seq a b => do
    let first ← compile e a
    let rest ← compile e b
    return first ++ rest
  | .split z pieces body => do
    let inner ← enter e z pieces
    compile inner body

variable {body tail : Code} {events : List Event}

theorem suspended_rejected (off : e x = .suspended) (i : Nat) (act : Action) (pieces : Pieces) :
    compile e (.access x i act) = none ∧ enter e x pieces = none := by
  simp [compile, enter, off]

-- 子块内每次访问都可追溯到入口时的某个可用名字，包含任意深度的再拆分。
theorem confined (pass : compile e body = some events) :
    ∀ event ∈ events, ∃ z, Can e z event.addr := by
  induction body generalizing e events with
  | access z i act =>
    rw [compile] at pass
    split at pass <;> try contradiction
    rename_i b active
    split at pass <;> try contradiction
    rename_i bound
    cases pass
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨z, b, active, by unfold Contains; dsimp; omega⟩
  | seq a b h₁ h₂ =>
    obtain ⟨xs, first, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ys, second, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    intro event member
    exact (List.mem_append.mp member).elim (h₁ first event) (h₂ second event)
  | split z pieces body ih =>
    obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨parent, active, _, _, spec⟩ := enter_spec entered
    intro event member
    obtain ⟨w, can⟩ := ih lowered event member
    rcases (spec w _).mp can with ⟨_, old⟩ | ⟨inside, _⟩
    · exact ⟨w, old⟩
    · exact ⟨z, parent, active, inside⟩

theorem backed {mem : Storage.Memory} (valid : r.valid mem)
    (pass : compile (single x r) body = some events) (event : Event) (member : event ∈ events) :
    Contains r event.addr ∧ mem event.addr = some r.backing := by
  obtain ⟨w, b, active, inside⟩ := confined pass event member
  simp [single, put] at active
  split at active <;> try contradiction
  cases active
  refine ⟨inside, ?_⟩
  unfold Contains at inside
  have found := valid (event.addr - r.base) (by omega)
  rwa [Nat.add_sub_of_le inside.1] at found

theorem anonymous_untouched (ok : Exclusive e) (active : e x = .active r)
    (pass : compile e (.split x ps body) = some events)
    {a : Nat} (inside : Contains r a) (hidden : route r.base a ps = none) :
    ∀ event ∈ events, event.addr ≠ a := by
  obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨p, parent, _, _, spec⟩ := enter_spec entered
  rw [active] at parent
  cases parent
  intro event member eq
  obtain ⟨w, can⟩ := confined lowered event member
  rw [eq] at can
  rcases (spec w a).mp can with ⟨ne, old⟩ | ⟨_, named⟩
  · exact ne (ok old ⟨r, active, inside⟩)
  · simp [hidden] at named

-- 退出使用入口的整棵权限树，执行的写入仍按顺序传给后缀。
theorem resume (entered : enter e x ps = some f) (pass : compile f body = some events) :
    compile e (.seq (.split x ps body) tail) = (compile e tail).map (events ++ ·) := by
  simp [compile, entered, pass]
  cases compile e tail <;> rfl

structure Bytes where
  data : Nat → Nat := fun _ => 0
  acc : Nat := 0

def apply (st : Bytes) (event : Event) : Bytes :=
  match event.action with
  | .read => { st with acc := st.data event.addr }
  | .write v => { st with data := put st.data event.addr v }

def run (e : Env) (code : Code) (start : Bytes := {}) : Option Bytes := do
  let ops ← compile e code
  return ops.foldl apply start

theorem hidden_value (ok : Exclusive e) (active : e x = .active r)
    (pass : compile e (.split x ps body) = some events)
    {a : Nat} (inside : Contains r a) (hidden : route r.base a ps = none)
    (start : Bytes) :
    (events.foldl apply start).data a = start.data a := by
  have avoid := anonymous_untouched ok active pass inside hidden
  clear pass
  induction events generalizing start with
  | nil => rfl
  | cons first rest ih =>
    have ne := avoid first (by simp)
    rw [List.foldl_cons, ih _ (fun ev mem => avoid ev (List.mem_cons_of_mem _ mem))]
    cases act : first.action <;> simp [apply, act, put, Ne.symm ne]

end SHITalgebra.Owner.Split
