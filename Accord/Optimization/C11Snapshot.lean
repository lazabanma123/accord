/-! C11 容器写入 5 到 7 个普通数值字段时的值快照。每项保留低 32 位和独立的
neg 标志，最多一个字段需要额外的高 32 位。这里只验证编码，不涉及 C 指针与引用计数。 -/
namespace Accord.C11.Snapshot

structure Number where
  bits : BitVec 64
  neg : Bool
  deriving DecidableEq

def Number.low (v : Number) := v.bits.extractLsb' 0 32
def Number.high (v : Number) := v.bits.extractLsb' 32 32
def fill (neg : Bool) : BitVec 32 := if neg then 0xffffffff else 0
def Number.wide (v : Number) := v.high != fill v.neg

def tag (n k : Nat) : BitVec 8 := (BitVec.ofNat 8 k <<< 3) ||| BitVec.ofNat 8 n
def count (t : BitVec 8) := (t &&& 7).toNat
def wideIndex (t : BitVec 8) := (t >>> 3).toNat

theorem tag_roundtrip {n k : Nat} (hn : n < 8) (hk : k < 8) :
    count (tag n k) = n ∧ wideIndex (tag n k) = k := by
  have all : ∀ a b : Fin 8,
      count (tag a b) = a.val ∧ wideIndex (tag a b) = b.val := by decide
  exact all ⟨n, hn⟩ ⟨k, hk⟩

structure Packed where
  header : BitVec 8
  signs : BitVec 8
  words : Vector (BitVec 32) 8

private def build (xs : List Number) (k : Nat) (high : BitVec 32) : Packed where
  header := tag xs.length k
  signs := (BitVec.ofBoolListLE (xs.map Number.neg)).setWidth 8
  words := Vector.ofFn fun i =>
    if i.val = 7 then high else (xs.map Number.low).getD i.val 0

private def exceptions (xs : List Number) := xs.zipIdx.filter fun p => p.1.wide

-- 第 7 号字留给例外的高位，索引值 7 表示没有例外。
def pack (xs : List Number) : Option Packed :=
  if 5 ≤ xs.length ∧ xs.length ≤ 7 then
    match exceptions xs with
    | [] => some (build xs 7 0)
    | [(v, k)] => some (build xs k v.high)
    | _ => none
  else none

def read (p : Packed) (i : Nat) : Option Number :=
  if h : i < count p.header ∧ i < 7 then
    let neg := p.signs.getLsbD i
    let high := if i = wideIndex p.header then p.words[7] else fill neg
    some ⟨high ++ p.words[i]'(by omega), neg⟩
  else none

theorem pack_iff (xs : List Number) :
    (pack xs).isSome = true ↔
      5 ≤ xs.length ∧ xs.length ≤ 7 ∧ xs.countP Number.wide ≤ 1 := by
  have count : (exceptions xs).length = xs.countP Number.wide := by
    have same := List.countP_map (p := Number.wide) (f := Prod.fst) (l := xs.zipIdx)
    rw [List.zipIdx_map_fst, List.countP_eq_length_filter (p := Number.wide ∘ Prod.fst)] at same
    exact same.symm
  rw [← count, pack]
  split
  · rename_i bounds
    rcases exceptions xs with _|⟨⟨v, k⟩, _|⟨_,_⟩⟩ <;> simp [bounds]
  · simp_all
    omega

private theorem join {m n : Nat} (x : BitVec (m+n)) :
    x.extractLsb' n m ++ x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rename_i small
    simp [small]
  · simp [show i - n < m by omega, show n + (i-n) = i by omega]

-- 两个相邻的 32 位字可共用 ac_value 的一个 64 位存储单元。
theorem halves (hi lo : BitVec 32) :
    (hi ++ lo).extractLsb' 0 32 = lo ∧ (hi ++ lo).extractLsb' 32 32 = hi := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i lt <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp [lt]

private theorem read_build {xs : List Number} {k : Nat} {high : BitVec 32}
    (size : xs.length ≤ 7) (index : k < 8)
    (ok : ∀ i, ∀ h : i < xs.length,
      (if i = k then high else fill xs[i].neg) = xs[i].high) (i : Nat) :
    read (build xs k high) i = xs[i]? := by
  obtain ⟨len, wide⟩ := tag_roundtrip (show xs.length < 8 by omega) index
  by_cases hi : i < xs.length
  · have lt : i < 7 := by omega
    have bits : xs[i].high ++ xs[i].low = xs[i].bits := join (m := 32) (n := 32) _
    have sign : (build xs k high).signs.getLsbD i = xs[i].neg := by
      unfold build
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
      simp [show i < 8 by omega, List.getD_eq_getElem?_getD, hi]
    simp only [read, sign]
    simp [build, len, wide, hi, lt, show i ≠ 7 by omega, List.getD_eq_getElem?_getD, ok i hi, bits]
  · simp [read, build, len, hi]

theorem read_pack {xs : List Number} {p : Packed} (ok : pack xs = some p) (i : Nat) :
    read p i = xs[i]? := by
  have mem (j : Nat) (hj : j < xs.length) (wide : xs[j].high ≠ fill xs[j].neg) :
      (xs[j], j) ∈ exceptions xs := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_iff_getElem?.mpr ⟨j, by simp [List.getElem?_eq_getElem hj]⟩,
      by simp [Number.wide, wide]⟩
  unfold pack at ok
  split at ok
  · rename_i bounds
    split at ok <;> cases ok
    · rename_i none
      apply read_build bounds.2 (by decide)
      intro j hj
      rw [ite_eq_right (by omega)]
      exact Eq.symm (Decidable.byContradiction fun ne => by simpa [none] using mem j hj ne)
    · rename_i v k one
      have found : (v, k) ∈ exceptions xs := by simp [one]
      obtain ⟨_, lt, same⟩ := List.mem_zipIdx (List.mem_filter.mp found).1
      apply read_build bounds.2 (by omega)
      intro j hj
      split
      · rename_i eq
        subst k
        simp [same]
      · rename_i ne
        exact Eq.symm (Decidable.byContradiction fun bad => by simpa [one, ne] using mem j hj bad)
  · contradiction

end Accord.C11.Snapshot
