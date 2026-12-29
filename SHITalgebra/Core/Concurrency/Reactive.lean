import SHITalgebra.Core.Concurrency.Interleave

/-! 用本侧读到的值决定下一步。调度只选一侧，不能替它指定读值或分支。 -/
namespace SHITalgebra.Storage.Reactive

open Owner.Split (Event Bytes)
open SplitCommute (Tagged Observed)
open Interleave (Shuffle Cross)

abbrev Data := Nat → Nat

-- 读把实际值给后续，写的后续只得到固定的 0。局部计算可以保留此前的读值。
inductive Program where
  | done
  | act (e : Event) (next : Nat → Program)

def advance (d : Data) (e : Event) : Bytes := Owner.Split.apply {data := d} e

def solo (d : Data) : Program → List Event
  | .done => []
  | .act e k => e :: solo (advance d e).data (k (advance d e).acc)

inductive Turn where
  | left | right

-- 选择已经结束的一侧或在双方完成前截断都不能产生完整执行。
def play (d : Data) (a b : Program) : List Turn → Option (List Tagged)
  | [] => match a,b with
    | .done,.done => some []
    | _,_ => none
  | .left :: rest => match a with
    | .done => none
    | .act p k =>
      let m := advance d p
      (play m.data (k m.acc) b rest).map (.inl p :: ·)
  | .right :: rest => match b with
    | .done => none
    | .act q k =>
      let m := advance d q
      (play m.data a (k m.acc) rest).map (.inr q :: ·)

variable {d : Data} {p q : Event} {a b : Program} {turns : List Turn} {t : List Tagged}

theorem symmetric (h : SplitCommute.Independent p q) : SplitCommute.Independent q p :=
  h.imp Ne.symm And.symm

-- 另一侧先走一步，不影响本次读值。两步之后的存储由已证明的相邻交换律给出。
theorem square (h : SplitCommute.Independent p q) (d : Data) :
    (advance (advance d q).data p).acc = (advance d p).acc ∧
    (advance (advance d q).data p).data = (advance (advance d p).data q).data := by
  constructor
  · obtain ⟨x,u⟩ := p
    obtain ⟨y,v⟩ := q
    cases u <;> cases v <;> try rfl
    simp [SplitCommute.Independent] at h
    simp [advance,Owner.Split.apply,put,h]
  · have eq := congrArg Observed.data (SplitCommute.commute h {data := d}).symm
    obtain ⟨_,u⟩ := p
    obtain ⟨_,v⟩ := q
    cases u <;> cases v <;> exact eq

-- 用本次单独执行的实际轨迹作归纳假设，无需枚举所有可能的读取值。
theorem unchanged (safe : ∀ e ∈ solo d a, SplitCommute.Independent e q) :
    solo (advance d q).data a = solo d a := by
  induction a generalizing d with
  | done => rfl
  | act p k ih =>
    rw [solo] at safe
    obtain ⟨value,data⟩ := square (safe p List.mem_cons_self) d
    simp only [solo,value,data]
    exact congrArg (p :: ·) (ih _ (fun e he => safe e (List.mem_cons_of_mem _ he)))

theorem projections (safe : Cross (solo d a) (solo d b)) (ran : play d a b turns = some t) :
    Shuffle (solo d a) (solo d b) t := by
  induction turns generalizing d a b t with
  | nil =>
    cases a <;> cases b <;> simp [play] at ran
    subst t
    exact ⟨rfl,rfl⟩
  | cons side rest ih =>
    cases side with
    | left =>
      cases a with
      | done => contradiction
      | act p k =>
        rw [solo] at safe ⊢
        have other := unchanged (q := p) (fun e he => symmetric (safe p List.mem_cons_self e he))
        obtain ⟨tail,more,rfl⟩ := Option.map_eq_some_iff.mp ran
        have next := ih (d := (advance d p).data) (a := k (advance d p).acc) (b := b)
          (by rw [other]; exact fun e he => safe e (List.mem_cons_of_mem p he)) more
        exact ⟨congrArg (p :: ·) next.1,next.2.trans other⟩
    | right =>
      cases b with
      | done => contradiction
      | act q k =>
        rw [solo] at safe ⊢
        have other := unchanged (q := q) (fun e he => safe e he q List.mem_cons_self)
        obtain ⟨tail,more,rfl⟩ := Option.map_eq_some_iff.mp ran
        have next := ih (d := (advance d q).data) (a := a) (b := k (advance d q).acc)
          (by rw [other]; exact fun e he r hr => safe e he r (List.mem_cons_of_mem q hr)) more
        exact ⟨next.1.trans other,congrArg (q :: ·) next.2⟩

theorem serialize {o : Observed} (safe : Cross (solo o.data a) (solo o.data b))
    (ran : play o.data a b turns = some t) :
    SplitCommute.run o t =
      SplitCommute.run o (Interleave.serial (solo o.data a) (solo o.data b)) :=
  Interleave.serialize safe (projections safe ran) o

-- 静态充分条件。未授予地址没有权限，共享只读，独占可读写。
abbrev Rights := Nat → Option Owner.Borrow.Mode

def allowed (r : Rights) (e : Event) : Prop :=
  match e.action with
  | .read => (r e.addr).isSome = true
  | .write _ => r e.addr = some .excl

def within (r : Rights) : Program → Prop
  | .done => True
  | .act e k => allowed r e ∧ match e.action with
    | .read => ∀ v, within r (k v)
    | .write _ => within r (k 0)

def compatible (l r : Rights) : Prop :=
  ∀ i, l i = none ∨ r i = none ∨ (l i = some .shared ∧ r i = some .shared)

theorem permitted {r : Rights} (fits : within r a) (mem : p ∈ solo d a) : allowed r p := by
  induction a generalizing d with
  | done => contradiction
  | act e k ih =>
    rw [within] at fits
    rw [solo] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fits.1
    · apply ih _ _ tail
      obtain ⟨_,act⟩ := e
      cases act with
      | read => exact fits.2 _
      | write => exact fits.2

theorem independent {l r : Rights} (compat : compatible l r)
    (ha : within l a) (hb : within r b) (d : Data) : Cross (solo d a) (solo d b) := by
  intro e he f hf
  have p := permitted ha he
  have q := permitted hb hf
  by_cases eq : e.addr = f.addr
  · right
    have both := compat e.addr
    unfold allowed at p q
    rw [← eq] at q
    cases hp : e.action <;> cases hq : f.action <;> simp [hp,hq] at p q ⊢ <;> grind
  · exact .inl eq

theorem agree {l r : Rights} {o : Observed} {other : List Turn} {u : List Tagged}
    (compat : compatible l r) (ha : within l a) (hb : within r b)
    (one : play o.data a b turns = some t) (two : play o.data a b other = some u) :
    SplitCommute.run o t = SplitCommute.run o u := by
  have safe := independent compat ha hb o.data
  exact (serialize safe one).trans (serialize safe two).symm

end SHITalgebra.Storage.Reactive
