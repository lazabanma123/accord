/-! 十进制字面量只在最后一步舍入。用自然数比值计算，既不经过宿主浮点的
中间结果，也不依赖区域设置。运行期的 std.numeric.float 在同一输入域上独立实现。 -/
namespace Accord.Decimal

-- 以 2^e 为单位取整，正好在两个值中间时取偶数。
private def roundEven (a b : Nat) (e : Int) : Nat :=
  let n := a <<< (-e).toNat
  let d := b <<< e.toNat
  let q := n / d
  let twice := n % d * 2
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

private def magnitude (a b : Nat) : Option Nat := do
  let e := Int.ofNat a.log2 - Int.ofNat b.log2
  let smaller := a <<< (-e).toNat < b <<< e.toNat
  let binade := max (-1022) (if smaller then e - 1 else e)
  let m := roundEven a b (binade - 52)
  -- 隐含最高位与少计的指数相抵。一次加法同时处理次正规数和跨阶进位。
  let bits := ((binade + 1022).toNat <<< 52) + m
  guard (bits > 0 && bits < (2047 <<< 52))
  return bits

/-- 解码有限十进制数，保留负零。拒绝非零舍入为零、溢出及非法输入。 -/
def parseBits (text : String) : Option UInt64 := do
  guard (text.utf8ByteSize ≤ 4096)
  let chars := text.toList.toArray
  let sign : UInt64 := if chars[0]? == some '-' then 0x8000000000000000 else 0
  let mut i := if sign != 0 || chars[0]? == some '+' then 1 else 0
  let mut point := false
  let mut seen := false
  let mut n := 0
  let mut places := 0
  while i < chars.size do
    let c := chars[i]!
    i := i + 1
    if c == '.' && !point then point := true
    else if c.isDigit then
      seen := true
      n := n * 10 + (c.toNat - '0'.toNat)
      if point then places := places + 1
    else
      guard (c == 'E' || c == 'e')
      let down := chars[i]? == some '-'
      if down || chars[i]? == some '+' then i := i + 1
      guard (i < chars.size)
      let mut k := 0
      while i < chars.size do
        let d := chars[i]!
        guard d.isDigit
        -- 超过 5000 的指数无法与 4096 字节内的小数位相抵。
        k := min 5000 (k * 10 + (d.toNat - '0'.toNat))
        i := i + 1
      if down then places := places + k else n := n * 10 ^ k
  guard seen
  if n == 0 then return sign
  let bits ← magnitude n (10 ^ places)
  return sign ||| bits.toUInt64

end Accord.Decimal
