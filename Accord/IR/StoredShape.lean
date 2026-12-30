/-! 解释器和占位分析共用的存储列边界。 -/
namespace Accord.Run.StoredShape

/-- none 全部保护，some 0 不假设任何列必活，some (n+1) 留出末尾 n+1 列。 -/
def width (b : Option Nat) (len : Nat) : Nat :=
  match b with
  | none => len
  | some 0 => 0
  | some (n+1) => len - (n+1)

end Accord.Run.StoredShape
