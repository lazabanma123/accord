import SHITalgebra.Core.Storage.Split

/-! 同一独占存储上的共享视图。冻结当前来源的写路径，保留原读路径。
既有只读视图之间不比较区间。独占拆分仍由 Split.enter 检查。 -/
namespace SHITalgebra.Owner.SharedView
open Split (Can Contains Exclusive Pieces Event Bytes)
open Storage (Block)

structure Context where
  writers : Split.Env
  readers : Name → Option Block := fun _ => none

def start (x : Name) (r : Block) : Context := ⟨Split.single x r, fun _ => none⟩

def source (e : Context) (x : Name) : Option Block :=
  match e.writers x with
  | .active b => some b
  | _ => e.readers x

def view (b : Block) (lo hi : Nat) : Block :=
  ⟨b.base + lo, hi - lo, b.backing⟩

def freeze (e : Context) (x y : Name) (b : Block) (lo hi : Nat) : Context :=
  ⟨put (put e.writers x .suspended) y .suspended,
   put (put e.readers x (some b)) y (some (view b lo hi))⟩

def share (e : Context) (x y : Name) (lo hi : Nat) : Option Context := do
  let b ← source e x
  if e.writers y = .vacant ∧ lo ≤ hi ∧ hi ≤ b.size then
    some (freeze e x y b lo hi)
  else none

def Writable (e : Context) (a : Nat) := ∃ z, Can e.writers z a

structure OK (e : Context) : Prop where
  unique : Exclusive e.writers
  reserved : ∀ ⦃z b⦄, e.readers z = some b → e.writers z = .suspended
  frozen : ∀ ⦃z b a⦄, e.readers z = some b → Contains b a → ¬ Writable e a

theorem start_ok (x : Name) (r : Block) : OK (start x r) where
  unique := Split.single_exclusive x r
  reserved := by simp [start]
  frozen := by simp [start]

variable {e f : Context} {x y : Name} {b : Block} {lo hi a : Nat}

-- 本次申请只看来源、目标名字和本地上下界。
theorem share_iff : share e x y lo hi = some f ↔
    ∃ r, source e x = some r ∧ e.writers y = .vacant ∧ lo ≤ hi ∧ hi ≤ r.size ∧
      f = freeze e x y r lo hi := by
  cases h : source e x <;> simp [share, h, and_assoc, eq_comm]

theorem view_inside (bounds : lo ≤ hi ∧ hi ≤ b.size) :
    Storage.Partition.Inside (view b lo hi) b ∧
    (Contains (view b lo hi) a ↔ b.base + lo ≤ a ∧ a < b.base + hi) := by
  simp [Storage.Partition.Inside, view, Contains]
  omega

private theorem source_cases (src : source e x = some b) :
    e.writers x = .active b ∨ e.readers x = some b := by
  unfold source at src
  split at src <;> grind

private theorem fresh_ne (ok : OK e) (src : source e x = some b)
    (fresh : e.writers y = .vacant) : y ≠ x := by
  rintro rfl
  rcases source_cases src with active | read
  · rw [active] at fresh; contradiction
  · rw [ok.reserved read] at fresh; contradiction

theorem share_paths (ok : OK e) (src : source e x = some b)
    (pass : share e x y lo hi = some f) :
    source f x = some b ∧ source f y = some (view b lo hi) ∧
    f.writers x = .suspended ∧ f.writers y = .suspended ∧
    ∀ z, z ≠ x → z ≠ y → f.writers z = e.writers z ∧ source f z = source e z := by
  obtain ⟨r, origin, fresh, _, _, rfl⟩ := share_iff.mp pass
  rw [src] at origin
  cases origin
  have ne := (fresh_ne ok src fresh).symm
  refine ⟨?_, ?_, ?_, ?_, fun z zx zy => ?_⟩ <;> simp_all [source, freeze, put]

-- 两段可以部分重叠、完全相同或互不相交。这里刻意不要求任何区间关系。
theorem two_views (ok : OK e) (src : source e x = some b)
    {z : Name} (freshY : e.writers y = .vacant) (freshZ : e.writers z = .vacant)
    (distinct : y ≠ z) (first : lo ≤ hi ∧ hi ≤ b.size)
    {i j : Nat} (second : i ≤ j ∧ j ≤ b.size) :
    ∃ mid last, share e x y lo hi = some mid ∧ share mid x z i j = some last ∧
      source last y = some (view b lo hi) ∧ source last z = some (view b i j) ∧
      source last x = some b := by
  have pass : share e x y lo hi = some (freeze e x y b lo hi) :=
    share_iff.mpr ⟨b, src, freshY, first.1, first.2, rfl⟩
  obtain ⟨parent, _, _, _, keep⟩ := share_paths ok src pass
  have zx := fresh_ne ok src freshZ
  have yx := fresh_ne ok src freshY
  have next : share (freeze e x y b lo hi) x z i j =
      some (freeze (freeze e x y b lo hi) x z b i j) :=
    share_iff.mpr ⟨b, parent, (keep z zx distinct.symm).1.trans freshZ, second.1, second.2, rfl⟩
  refine ⟨_, _, pass, next, ?_, ?_, ?_⟩
  · simp [source, freeze, put, distinct, yx]
  · simp [source, freeze, put]
  · simp [source, freeze, put, zx.symm]

private theorem writer_before {z : Name} (after : Can (freeze e x y b lo hi).writers z a) :
    z ≠ x ∧ Can e.writers z a := by
  obtain ⟨r, active, inside⟩ := after
  simp only [freeze, put] at active
  split at active <;> try contradiction
  split at active <;> try contradiction
  exact ⟨by assumption, r, active, inside⟩

theorem share_ok (ok : OK e) (pass : share e x y lo hi = some f) : OK f := by
  obtain ⟨r, src, _, ordered, fits, rfl⟩ := share_iff.mp pass
  have still {addr : Nat} (inside : Contains r addr) :
      ¬ Writable (freeze e x y r lo hi) addr := by
    rintro ⟨z, w⟩
    obtain ⟨other, prev⟩ := writer_before w
    rcases source_cases src with owner | reader
    · exact other (ok.unique prev ⟨r, owner, inside⟩)
    · exact ok.frozen reader inside ⟨z, prev⟩
  constructor
  · intro u v addr left right
    exact ok.unique (writer_before left).2 (writer_before right).2
  · intro z block rd
    simp only [freeze, put] at rd ⊢
    split <;> try rfl
    split <;> try rfl
    exact ok.reserved (by simpa [*] using rd)
  · intro z block addr rd inside
    simp only [freeze, put] at rd
    split at rd
    · cases rd
      apply still
      simp only [Contains, view] at inside ⊢
      omega
    split at rd
    · cases rd
      exact still inside
    rintro ⟨w, path⟩
    exact ok.frozen rd inside ⟨w, (writer_before path).2⟩

private theorem split_before {ps : Pieces} {inner : Split.Env}
    (pass : Split.enter e.writers x ps = some inner) {z : Name} (can : Can inner z a) :
    Writable e a := by
  obtain ⟨r, active, _, _, spec⟩ := Split.enter_spec pass
  rcases (spec z a).mp can with ⟨_, old⟩ | ⟨inside, _⟩
  · exact ⟨z, old⟩
  · exact ⟨x, r, active, inside⟩

theorem split_ok {ps : Pieces} {inner : Split.Env} (ok : OK e)
    (pass : Split.enter e.writers x ps = some inner) : OK {e with writers := inner} where
  unique := Split.enter_exclusive ok.unique pass
  reserved := by
    intro z r rd
    obtain ⟨_, _, _, kept, _⟩ := Split.enter_spec pass
    exact kept z (ok.reserved rd)
  frozen := by
    rintro z r addr rd inside ⟨_, path⟩
    exact ok.frozen rd inside (split_before pass path)

-- 共享与独占分段可以交错嵌套，写操作只能走 Split 的可写路径。
inductive Code where
  | skip
  | access (x : Name) (offset : Nat) (act : Split.Action)
  | seq (first rest : Code)
  | share (x y : Name) (lo hi : Nat) (body : Code)
  | split (x : Name) (ps : Pieces) (body : Code)
  deriving Repr

def compile (e : Context) : Code → Option (List Event)
  | .skip => some []
  | .access z i .read => do
    let r ← source e z
    if i < r.size then some [⟨r.base + i, .read⟩] else none
  | .access z i (.write v) => Split.compile e.writers (.access z i (.write v))
  | .seq c d => do
    let first ← compile e c
    let rest ← compile e d
    return first ++ rest
  | .share z w start stop body => do
    let inner ← share e z w start stop
    compile inner body
  | .split z ps body => do
    let inner ← Split.enter e.writers z ps
    compile {e with writers := inner} body

def run (e : Context) (c : Code) (initial : Bytes := {}) : Option Bytes := do
  let events ← compile e c
  return events.foldl Split.apply initial

def Readable (e : Context) (addr : Nat) : Prop :=
  Writable e addr ∨ ∃ z r, e.readers z = some r ∧ Contains r addr

def Allowed (e : Context) (ev : Event) : Prop :=
  match ev.action with
  | .read => Readable e ev.addr
  | .write _ => Writable e ev.addr

private theorem readable (src : source e x = some b) (inside : Contains b a) :
    Readable e a := by
  rcases source_cases src with active | rd
  · exact .inl ⟨x, b, active, inside⟩
  · exact .inr ⟨x, b, rd, inside⟩

private theorem share_before {ev : Event} (pass : share e x y lo hi = some f)
    (permitted : Allowed f ev) : Allowed e ev := by
  obtain ⟨r, src, _, ordered, fits, rfl⟩ := share_iff.mp pass
  have old : Writable (freeze e x y r lo hi) ev.addr → Writable e ev.addr := by
    rintro ⟨z, w⟩
    exact ⟨z, (writer_before w).2⟩
  unfold Allowed at *
  cases act : ev.action <;> rw [act] at permitted
  · rcases permitted with w | ⟨z, block, rd, inside⟩
    · exact .inl (old w)
    simp only [freeze, put] at rd
    split at rd
    · cases rd
      apply readable src
      simp only [Contains, view] at inside ⊢
      omega
    split at rd
    · cases rd; exact readable src inside
    exact .inr ⟨z, block, rd, inside⟩
  · exact old permitted

variable {body tail : Code} {events : List Event}

-- 任意深度都不会凭空获得读写权限。
theorem confined (pass : compile e body = some events) :
    ∀ ev ∈ events, Allowed e ev := by
  induction body generalizing e events with
  | skip => cases pass; simp
  | access z i act =>
    cases act with
    | read =>
      obtain ⟨r, src, result⟩ := Option.bind_eq_some_iff.mp pass
      split at result <;> try contradiction
      rename_i bound
      cases result
      intro ev member
      obtain rfl := List.mem_singleton.mp member
      exact readable src (a := r.base + i) (by unfold Contains; omega)
    | write v =>
      change Split.compile e.writers (.access z i (.write v)) = some events at pass
      have legal := Split.confined pass
      unfold Split.compile at pass
      split at pass <;> try contradiction
      split at pass <;> try contradiction
      cases pass
      intro ev member
      obtain rfl := List.mem_singleton.mp member
      exact legal _ (by simp)
  | seq c d first rest =>
    obtain ⟨xs, front, later⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ys, back, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    intro ev member
    exact (List.mem_append.mp member).elim (first front ev) (rest back ev)
  | share z w fromPos toPos c ih =>
    obtain ⟨_, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    exact fun ev mem => share_before entered (ih lowered ev mem)
  | split z ps c ih =>
    obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
    intro ev mem
    have allowed := ih lowered ev mem
    have old : Writable {e with writers := inner} ev.addr → Writable e ev.addr := by
      rintro ⟨_, w⟩
      exact split_before entered w
    unfold Allowed at *
    cases act : ev.action <;> rw [act] at allowed
    · exact Or.imp old id allowed
    · exact old allowed

theorem backed {mem : Storage.Memory} (valid : b.valid mem)
    (pass : compile (start x b) body = some events) (ev : Event) (member : ev ∈ events) :
    Contains b ev.addr ∧ mem ev.addr = some b.backing := by
  have h := confined pass ev member
  have write : Writable (start x b) ev.addr := by
    unfold Allowed at h
    split at h
    · simpa [Readable, start] using h
    · exact h
  obtain ⟨w, r, active, inside⟩ := write
  simp [start, Split.single, put] at active
  split at active <;> try contradiction
  cases active
  refine ⟨inside, ?_⟩
  unfold Contains at inside
  have found := valid (ev.addr - b.base) (by omega)
  rwa [Nat.add_sub_of_le inside.1] at found

theorem frozen_read_only (ok : OK e) (src : source e x = some b)
    (pass : compile e (.share x y lo hi body) = some events)
    (ev : Event) (member : ev ∈ events) (inside : Contains b ev.addr) :
    ev.action = .read := by
  obtain ⟨inner, entered, lowered⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨reader, _, off, _, _⟩ := share_paths ok src entered
  simp [source, off] at reader
  have allowed := confined lowered ev member
  cases act : ev.action with
  | read => rfl
  | write v =>
    simp [Allowed, act] at allowed
    exact False.elim ((share_ok ok entered).frozen reader inside allowed)

-- 共享的整个来源均稳定，包含未出借的字节和两次读取之间的每个执行前缀。
theorem stable_prefix (ok : OK e) (src : source e x = some b)
    (pass : compile e (.share x y lo hi body) = some events)
    {part : List Event} (pre : part <+: events) (inside : Contains b a) (initial : Bytes) :
    (part.foldl Split.apply initial).data a = initial.data a := by
  have only : ∀ ev ∈ part, ev.addr = a → ev.action = .read := by
    intro ev mem eq
    exact frozen_read_only ok src pass ev (pre.subset mem) (eq.symm ▸ inside)
  clear pre
  induction part generalizing initial with
  | nil => rfl
  | cons ev rest ih =>
    rw [List.foldl_cons, ih _ (fun z mem => only z (List.mem_cons_of_mem _ mem))]
    by_cases eq : ev.addr = a
    · simp [Split.apply, only ev (by simp) eq]
    · cases act : ev.action <;> simp [Split.apply, act, put, Ne.symm eq]

theorem resume (entered : share e x y lo hi = some f) (pass : compile f body = some events) :
    compile e (.seq (.share x y lo hi body) tail) = (compile e tail).map (events ++ ·) := by
  simp [compile, entered, pass]
  cases compile e tail <;> rfl

end SHITalgebra.Owner.SharedView
