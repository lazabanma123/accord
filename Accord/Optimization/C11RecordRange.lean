import Accord.Optimization.C11LoopGrowth
import Accord.Optimization.C11ValueRange

-- 每轮把两个无符号字段 (x, y) 更新为 (y, y+a)。初始守卫用一次计算的上界。
namespace Accord.C11.RecordRange

def Invariant (b : Growth.Budget) (remaining x y : Nat) : Prop :=
  x ≤ y ∧ y - x ≤ b.amount ∧ y + remaining * b.amount ≤ b.high

theorem initial (b : Growth.Budget) {x y : Nat}
    (ordered : x ≤ y) (gap : y - x ≤ b.amount) (bounded : y ≤ b.ceiling) :
    Invariant b b.rounds x y := by
  have limit := Growth.threshold_iff.mp b.valid
  exact ⟨ordered, gap, by omega⟩

theorem advance {b : Growth.Budget} {n x y a : Nat}
    (ok : Invariant b (n + 1) x y) (delta : a ≤ b.amount) :
    y ≤ b.high - b.amount ∧ y + a ≤ b.high ∧ Invariant b n y (y + a) := by
  have room := ok.2.2
  rw [Nat.succ_mul] at room
  unfold Invariant
  omega

end Accord.C11.RecordRange

/-! 反复扫描扁平记录。第一遍恢复列之间的关系，第二遍在入口预算及归纳假设下标记安全的计算。
每条继续路径必须恰有一次同下标读取和写回。离开的路径仍执行原来的清理。 -/
namespace Accord.C11.RecordRange
open ValueRange

-- 给未被整数对占用的两列尝试对称界 ±2^power。只有完整写回后能重建
-- 同一组界，才需要入口额外读取这两列。步长、系数和模数都来自原程序。
structure Envelope where
  signedIndex : Nat
  floatIndex : Nat
  signedOffset : Nat
  floatOffset : Nat
  power : Nat

private def Envelope.bound (e : Envelope) : IntRange :=
  let m : Int := 2^e.power
  ⟨-m, m⟩

private def Envelope.closed (e : Envelope) (row : Value) : Bool := Id.run do
  let some i := row.fields[e.signedIndex]? | return false
  let some f := row.fields[e.floatIndex]? | return false
  return i.ints.any (Interval.fits · e.bound) && (asFloat f).any (· ≤ 4 * 2^e.power)

structure Plan where
  pass : Nat
  key : LoopView.Key
  scan : LoopBound.Scan
  pair : Pair
  a : Column
  b : Column
  marks : List (Nat × Marks)
  envelope : Option Envelope

private def columns (k : LoopView.Key) (r w : CellLayout) : Option (Array Column) := do
  guard ([r,w].all fun l => l.size == k.stride && l.alignment == k.alignment)
  let .flat xs := r.elements | none
  let .flat ys := w.elements | none
  guard (xs.length == ys.length && 2 ≤ xs.length && xs.length ≤ 4)
  let mut past := 0
  for x in xs, y in ys do
    guard (x.offset == y.offset && x.bytes == y.bytes && x.signed == y.signed &&
      [1,2,4,8].contains x.bytes && past ≤ x.offset && x.offset + x.bytes ≤ k.stride)
    past := x.offset + x.bytes
  return xs.toArray

private def input (cols : Array Column) (pair : Option Pair) (extra : Option Envelope) : Value := Id.run do
  let mut fields := #[]
  for c in cols, i in [:cols.size] do
    let size : Int := 2 ^ (8 * c.bytes)
    if c.signed then
      fields := fields.push ({ints := some ⟨-(size/2), size/2-1⟩} : Fact)
    else
      let high := size - 1
      let top := match pair with
        | some p => if i == p.right then high - p.budget.amount else high
        | none => high
      fields := fields.push {ints := some ⟨0,top⟩, origin := some {column := i, high}}
  if let some e := extra then
    fields := fields.setIfInBounds e.signedIndex {ints := some e.bound}
    fields := fields.setIfInBounds e.floatIndex {floats := some (4 * 2^e.power)}
  return {fields}

-- 旧 right 被原样保存到 left，新 right 只增加一个已知有界的非负量。
private def relation (cols : Array Column) (row : Value) (n : Nat) : Option Pair := do
  guard (row.fields.size == cols.size)
  for f in row.fields, i in [:cols.size] do
    let some a := f.origin | continue
    let j := a.column
    let x ← cols[i]?
    let y ← cols[j]?
    if i == j || x.signed || x.bytes != y.bytes || a.delta != 0 then continue
    let some b := (← row.fields[j]?).origin | continue
    if b.column != j || b.delta == 0 then continue
    let some budget := Growth.budget? b.high.toNat n b.delta | continue
    return ⟨i,j,budget⟩
  none

private structure Update where
  payload : Nat
  arg : Nat
  protectedIds : List Nat
  before : List (List Op)
  afterSet : List (List Op)
  cols : Array Column

-- 仅接受无副作用的单次赋值。不能把紧凑帧中后一次绑定的事实倒流到前一次。
private def run (u : Update) (pair : Option Pair) (extra : Option Envelope := none) :
    Option (Value × List (Nat × Marks)) := do
  let mut env : Env := [(u.payload, input u.cols pair extra)]
  let mut marks := []
  for block in u.before do
    let (some dst, value, bits) ← analyze env pair block | none
    guard (!u.protectedIds.contains dst && (env.lookup dst).isNone)
    env := (dst, value) :: env
    marks := (dst, bits) :: marks
  let row ← env.lookup u.arg
  for block in u.afterSet do
    let (some dst, value, bits) ← analyze env pair block | none
    guard (!u.protectedIds.contains dst && (env.lookup dst).isNone)
    env := (dst, value) :: env
    marks := (dst, bits) :: marks
  return (row, marks)

private def update (ps : Array Procedure) (k : LoopView.Key) (s : LoopBound.Scan)
    (pass : Nat) (inner : Code) : Option Update := do
  let [.get _, .get _, .invoke get [(.shared,_),(.value,_),(.value,_)] none
      (some [(tag,_),(payload,_),(empty,_)]) _] :: [.push 0,.set tmp] ::
      [.get flag,.push 0,.binary _ .eq _] :: xs ← LoopGrowth.continuing inner | none
  let [.get _,.push 1,.binary _ .add _,.set _] :: rev := xs.reverse | none
  let body := rev.reverse
  let before := body.takeWhile fun block => !(block.any (· matches .invoke ..))
  let [.get _,.get arg,.invoke set [(.owned,_),(.update,_),(.value,_),(.value,_)] none none _,
       .push 0,.binary _ .eq _] :: afterSet := body.drop before.length | none
  let protectedIds := [pass,s.index,s.limit,s.length,tag,empty,tmp]
  guard (tag == flag && !protectedIds.contains payload && ![tag,empty,tmp].contains pass)
  let r ← LoopGrowth.readLayout (← ps.find? (·.name == get.text))
  let w ← LoopGrowth.writeLayout (← ps.find? (·.name == set.text))
  return ⟨payload,arg,protectedIds,before,afterSet,← columns k r w⟩

private def refine (u : Update) (p : Pair) (base : List (Nat × Marks)) :
    Option (Envelope × List (Nat × Marks)) := do
  let [i,j] := (List.range u.cols.size).filter (fun k => k != p.left && k != p.right) | none
  let x ← u.cols[i]?
  let y ← u.cols[j]?
  guard (x.bytes == 8 && y.bytes == 8 && x.signed != y.signed)
  let (a,b) := if x.signed then (i,j) else (j,i)
  for power in [40, 24, 12] do
    let e : Envelope := ⟨a, b, (← u.cols[a]?).offset, (← u.cols[b]?).offset, power⟩
    let (row, marks) ← run u (some p) (some e)
    if e.closed row && marks != base then return (e, marks)
  none

def certify (ps : Array Procedure) (test : List Op) (body : Code) : Option Plan := do
  let [.get pass,.push n,.binary _ .lt outer] := test | none
  guard (0 < n && n ≤ outer.hi)
  let .seq (.block [.push 0, .set start]) (.seq (.loop cond inner) tail) := body | none
  guard (LoopGrowth.increment pass tail)
  let k ← LoopView.certify ps cond inner
  let s ← LoopBound.refine? ps cond inner
  guard (start == s.index && ![s.index,s.limit,s.length].contains pass)
  let u ← update ps k s pass inner
  let (row, _) ← run u none
  let pair ← relation u.cols row n.toNat
  let (_, marks) ← run u (some pair)
  let extra := refine u pair marks
  return ⟨pass,k,s,pair,← u.cols[pair.left]?,← u.cols[pair.right]?,
    (extra.map Prod.snd).getD marks,extra.map Prod.fst⟩

def hints (plan : Plan) (xs : List Op) : Option Marks := do
  let some (.set dst) := xs.getLast? | none
  plan.marks.lookup dst

end Accord.C11.RecordRange
