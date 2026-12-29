import Accord.Optimization.C11Interval
import Accord.Optimization.C11Growth
import Accord.Optimization.C11FloatRange

/-! 在实际发射的栈指令上正向传播。没有跨分支的隐式事实。
只有读取给定记录时才跟踪“原列 + 有界非负增量”。 -/
namespace Accord.C11.ValueRange

structure Origin where
  column : Nat
  high : Int
  delta : Nat := 0

structure Fact where
  ints : Option IntRange := none
  origin : Option Origin := none
  floats : Option FloatRange.Bound := none
  deriving Inhabited

structure Value where
  scalar : Fact := {}
  fields : Array Fact := #[]
  deriving Inhabited

structure Pair where
  left : Nat
  right : Nat
  budget : Growth.Budget

abbrev Env := List (Nat × Value)
abbrev Marks := Array Bool

private def integer (r : IntRange) : Value := {scalar := {ints := some r}}

private def shift (r : IntRange) (a b : Fact) : Option Origin := do
  let src ← a.origin
  let d ← b.ints
  guard (r.lo == 0 && r.hi == src.high && 0 ≤ d.lo && d.hi ≤ r.hi)
  return {src with delta := src.delta + d.hi.toNat}

private def gap (pair : Option Pair) (a b : Fact) : Option IntRange := do
  let p ← pair
  let y ← a.origin
  let x ← b.origin
  guard (x.delta == 0 && y.delta == 0 && x.column == p.left && y.column == p.right)
  return ⟨0, p.budget.amount⟩

private def binary (pair : Option Pair) (k : Binary) (r : IntRange) (a b : Fact) :
    Value × Bool := Id.run do
  unless k matches .add | .sub | .mul | .mod do return ({}, false)
  -- 目标位宽不能反推来源。即使是未经类型降级的 IR，也不把未知输入当作 u8。
  let unknown : IntRange := ⟨-(2^63), 2^64 - 1⟩
  let span := Interval.bounds k (a.ints.getD unknown) (b.ints.getD unknown)
  let span := if k matches .sub then gap pair a b <|> span else span
  let ok := span.any (Interval.fits · r)
  -- 余数可能跨正负两侧。保留其数学界，不能用目标类型缩窄无来源的输入。
  let origin := if k matches .add then shift r a b <|> shift r b a else none
  return ({scalar := {ints := if ok || (k matches .mod) then span else none, origin}}, ok && !(k matches .mod))

-- f64_from_bits / f64_to_bits 在这里已擦除。只有确切的位串或来自浮点
-- 操作、入口守卫的界可以解释为 f64。窄整数区间本身不是浮点界。
def asFloat (a : Fact) : Option FloatRange.Bound := a.floats <|> do
  let i ← a.ints
  guard (i.lo == i.hi && 0 ≤ i.lo)
  FloatRange.literal i.lo.toNat

private def calculate (k : Binary) (a b : Fact) : Option FloatRange.Bound := do
  let x ← asFloat a
  let y ← asFloat b
  match k with
  | .add | .sub => FloatRange.add x y
  | .mul => FloatRange.mul x y
  | _ => none

private def symmetric (m : Nat) : IntRange := ⟨-Int.ofNat m, m⟩

private def floating (op : FloatOp) (stack : List Value) : Option (List Value × Bool) := do
  let b :: rest := stack | none
  match op with
  | .binary k =>
    let a :: tail := rest | none
    let bound := calculate k a.scalar b.scalar
    return ({scalar := {floats := bound}} :: tail, bound.isSome)
  | .ofInt =>
    let cap := 2^63
    let hi := (b.scalar.ints.map fun r => max r.lo.natAbs r.hi.natAbs).getD cap
    let bound := FloatRange.ofInt (min hi cap)
    return ({scalar := {floats := some bound}} :: rest, false)
  | .toInt =>
    let some bound := asFloat b.scalar | return ({} :: rest, false)
    unless FloatRange.fitsI64 bound do return ({} :: rest, false)
    return (integer (symmetric (FloatRange.truncMax bound)) :: rest, true)
  | .finite => return ({} :: rest, false)

-- 调用、资源操作、多条赋值或未知栈形状整块放弃。每条指令一位，
-- 即使发射器融合 get/field，也按原指令序号取标志。
def analyze (env : Env) (pair : Option Pair) (xs : List Op) :
    Option (Option Nat × Value × Marks) := do
  let mut stack : List Value := []
  let mut marks := #[]
  let mut dst := none
  for op in xs do
    guard dst.isNone
    let mut safe := false
    match op with
    | .push n => stack := integer (Interval.singleton n) :: stack
    | .get x => stack := ((env.lookup x).getD {}) :: stack
    | .field i =>
      let a :: rest := stack | none
      stack := {scalar := a.fields[i]?.getD {}} :: rest
    | .convert r =>
      let a :: rest := stack | none
      let exact := a.scalar.ints.any (Interval.fits · r)
      let out := if exact then a.scalar.ints else some r
      stack := {fields := #[{ints := out}, {ints := some ⟨0,1⟩}]} :: rest
    | .binary _ k r =>
      let b :: a :: rest := stack | none
      let (z, ok) := binary pair k r a.scalar b.scalar
      stack := z :: rest
      safe := ok
    | .floating _ op =>
      let (next, ok) ← floating op stack
      stack := next
      safe := ok
    | .pack n =>
      let fields := stack.take n
      guard (fields.length == n)
      stack := {fields := (fields.reverse.map Value.scalar).toArray} :: stack.drop n
    | .set x => dst := some x
    | _ => none
    marks := marks.push safe
  let [out] := stack | none
  return (dst, out, marks)

def localMarks (xs : List Op) (env : Env := []) : Marks :=
  if xs.any (· matches .binary .. | .floating ..) then
    let expr := if xs.getLast? matches some .ret then xs.dropLast else xs
    ((analyze env none expr).map (·.2.2)).getD #[]
  else #[]

end Accord.C11.ValueRange
