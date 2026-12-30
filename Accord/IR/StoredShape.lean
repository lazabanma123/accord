/-! 解释器和占位分析共用的存储列边界。 -/
namespace Accord.Run.StoredShape

/-- none 全部保护，some 0 不假设任何列必活，some (n+1) 留出末尾 n+1 列。 -/
def width (b : Option Nat) (len : Nat) : Nat :=
  match b with
  | none => len
  | some 0 => 0
  | some (n+1) => len - (n+1)

/-- 可空部分的第一列可以保存标签。按末尾列数选取，容器前面可以有
    不同长度的普通字段。对空前缀或整行保护，都只尝试首列。 -/
def tagRegion (b : Option Nat) (xs : List α) : List α :=
  xs.drop (width (some (b.getD 0)) xs.length)

/-- 判别未激活列的两种证据。标记记录分支值，隔开则利用现有的
    普通字段证明只弹出资源的操作无法到达它之前的空列。 -/
inductive Rule where
  | marker (value : Int)
  | barrier
  deriving BEq, ReflBEq, LawfulBEq, Repr

def Rule.tag : Rule → Option Int
  | .marker n => some n
  | .barrier => none

end Accord.Run.StoredShape
