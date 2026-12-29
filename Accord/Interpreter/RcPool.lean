import Std.Data.HashMap

/-! 单次执行的 Rc 池。一个表项表示至少有一张凭证，extra 只数额外的凭证。
    键独立于帧内槽号。只在最后一张凭证退出时撤下表项并归还对象额度。 -/
namespace Accord.RcPool

structure Entry where
  value : Int
  limit : Nat
  extra : Nat := 0
  deriving Inhabited, Repr, BEq

def Entry.count (e : Entry) := e.extra + 1

def Entry.retain (e : Entry) : Option Entry :=
  if e.count < e.limit then some {e with extra := e.extra + 1} else none

def Entry.release (e : Entry) : Option Entry :=
  if e.extra == 0 then none else some {e with extra := e.extra - 1}

theorem retained {e r : Entry} (h : e.retain = some r) :
    r.count = e.count + 1 ∧ r.count ≤ e.limit ∧ r.value = e.value ∧ r.release = some e := by
  unfold Entry.retain at h
  split at h
  · rename_i lt
    cases h
    exact ⟨rfl,lt,rfl,by simp [Entry.release]⟩
  · contradiction

theorem last (e : Entry) : e.release = none ↔ e.count = 1 := by
  simp [Entry.release, Entry.count]

theorem remaining {e : Entry} (more : 1 < e.count) :
    ∃ r, e.release = some r ∧ r.count + 1 = e.count ∧ r.value = e.value := by
  unfold Entry.count at more
  refine ⟨{e with extra := e.extra - 1},?_,?_,rfl⟩
  · simp [Entry.release, show e.extra ≠ 0 by omega]
  · simp only [Entry.count]; omega

structure Pool where
  next : Nat := 0
  entries : Std.HashMap Nat Entry := {}
  deriving Inhabited

def Pool.start (p : Pool) (value : Int) (limit : Nat) : Pool :=
  {next := p.next + 1, entries := p.entries.insert p.next {value,limit}}

def Pool.dropKey (p : Pool) (key : Nat) (e : Entry) : Pool :=
  {p with entries := match e.release with
    | none => p.entries.erase key
    | some rest => p.entries.insert key rest}

theorem dropped (p : Pool) (key : Nat) (e : Entry) :
    (p.dropKey key e).entries[key]? = e.release := by
  unfold Pool.dropKey
  cases h : e.release <;> simp

theorem untouched (p : Pool) (key other : Nat) (e : Entry) (ne : key ≠ other) :
    (p.dropKey key e).entries[other]? = p.entries[other]? := by
  unfold Pool.dropKey
  cases h : e.release <;> simp [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, ne]

end Accord.RcPool
