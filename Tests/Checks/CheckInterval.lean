import Accord.Optimization.C11ValueRange

/-! 对照闭区间推导与小整数域内逐个枚举的数学结果。 -/
open Accord Accord.C11.Interval

private def rangeText (r : IntRange) := s!"[{r.lo}, {r.hi}]"

private def checkRange (name : String) (op : Binary) (a b : IntRange) (values : List Int) :
    IO Unit := do
  let label := s!"{rangeText a} {name} {rangeText b}"
  let some r := bounds op a b | throw (IO.userError s!"没有推导出区间 {label}")
  unless values.all r.fits && values.contains r.lo && values.contains r.hi do
    throw (IO.userError s!"区间不符 {label} 得到 {rangeText r}，枚举值为 {values}")

private def span (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun i => lo + Int.ofNat i

private def exhaustive : IO Nat := do
  let intervals : List IntRange :=
    (span (-5) 5).flatMap fun lo => (span lo 5).map fun hi => ⟨lo, hi⟩
  let ops : List (String × Binary × (Int → Int → Int)) :=
    [("+", .add, (· + ·)), ("-", .sub, (· - ·)), ("*", .mul, (· * ·))]
  let mut count := 0
  for a in intervals do
    let xs := span a.lo a.hi
    for b in intervals do
      let ys := span b.lo b.hi
      for (name, op, f) in ops do
        checkRange name op a b (xs.flatMap fun x => ys.map (f x))
        count := count + 1
    for d in span 1 6 do
      checkRange "%" .mod a (singleton d) (xs.map (·.tmod d))
      count := count + 1
  return count

private def checkAdd (target a b : IntRange) (expected : Bool) : IO Unit := do
  let some sum := bounds .add a b | throw (IO.userError "加法未产生结果区间")
  unless fits sum target == expected do
    throw (IO.userError s!"{rangeText a} + {rangeText b} 在 {rangeText target} 内应为 {expected}")

-- 不从乘法的目标范围反推未知输入。正除数给出的余数界则可以继续传播。
#guard C11.ValueRange.localMarks [.get 1, .push 1, .binary default .mul ⟨0,255⟩, .set 2] ==
  #[false,false,false,false]
#guard C11.ValueRange.localMarks [.get 1, .push 9, .binary default .mod ⟨-128,127⟩,
    .push 10, .binary default .mul ⟨-128,127⟩, .set 2] == #[false,false,false,false,true,false]

def main : IO Unit := do
  let signed := IntTarget.range {} .i64
  let unsigned := IntTarget.range {} .u64
  checkAdd signed ⟨signed.lo + 1, signed.hi - 1⟩ ⟨-1, 1⟩ true
  checkAdd signed (singleton signed.lo) (singleton (-1)) false
  checkAdd signed (singleton signed.hi) (singleton 1) false
  checkAdd unsigned ⟨0, unsigned.hi - 10⟩ ⟨0, 10⟩ true
  checkAdd unsigned ⟨0, unsigned.hi - 9⟩ ⟨0, 10⟩ false
  let merged := join ⟨-5, -3⟩ ⟨1, 4⟩
  unless merged.lo == -5 && merged.hi == 4 do throw (IO.userError "分支合并丢失端点")
  for d in [singleton 0, singleton (-1), ⟨1, 2⟩] do
    unless (bounds .mod signed d).isNone do throw (IO.userError s!"不能使用除数 {rangeText d}")
  unless (bounds .div signed (singleton 2)).isNone do throw (IO.userError "不应推导除法")
  let count ← exhaustive
  unless count == 13464 do throw (IO.userError s!"枚举数量不符 {count}")
  IO.println s!"区间边界检查通过，小域枚举 {count} 组"
