import Accord.Proof.StorageSafety

/-! 检查边界上的相邻值，直接走解释器的存储指令。 -/
open Accord Accord.Run

private def run (op : StorageOp) (xs : List Value) (limit : Option Nat := none) : Check (List Value) := do
  let f := Acceptance.initial false 512 limit []
  return (← storageOp {f with stack := xs} op).stack

private def numbers (op : StorageOp) (xs ys : List Int) (limit : Option Nat := none) : Bool :=
  match run op (xs.map Value.scalar) limit with
  | .ok vs => vs.mapM (fun | .scalar n => some n | _ => none) == some ys
  | _ => false

private def refused (op : StorageOp) (xs : List Value) (kind : String) :=
  match run op xs with
  | .error msg => msg.contains kind
  | _ => false

-- 8 字节、4 字节对齐的描述符。保留游标后不能再次按新块初始化或读取。
private def raw : Int := 8 * 64 + 2
private def full : Int := raw + 8 * 2^70
#guard numbers .valid [4,8] [1] && numbers .valid [3,8] [0]
#guard numbers .request [4,8] [raw] && refused .request [.scalar 4,.scalar 0] "LAYOUT"
#guard numbers .size [full] [8] && numbers .alignment [full] [4]
#guard numbers .reserve [raw,raw] [full,1,raw]
#guard numbers .reserve [full,raw] [full,0,raw]
#guard numbers .reserve [raw,raw] [raw,0,raw] (some 0)
#guard numbers .byte [7,raw] [0] && refused .byte [.scalar 8,.scalar raw] "BOUNDS"
#guard refused .byte [.scalar (-1),.scalar raw] "BOUNDS" && refused .byte [.scalar 0,.scalar full] "ARENA"
#guard numbers (.initialize 1 8 4) [42,raw] [42]
#guard refused (.initialize 1 9 4) [.scalar 42,.scalar raw] "LAYOUT"
#guard refused (.initialize 1 8 8) [.scalar 42,.scalar raw] "LAYOUT"
#guard refused (.initialize 1 8 4) [.scalar 42,.scalar full] "ARENA"
#guard refused (.child 2 1) [] "ARENA"

private def arrayRoundtrip (i : Int) := do
  let a ← run (.arrayRepeat 2 8) [.scalar 7]
  let b ← run .arraySet (.scalar 42 :: .scalar i :: a)
  run (.arrayGet true) (.scalar i :: b)

#guard (match arrayRoundtrip 1 with | .ok [.scalar 42] => true | _ => false)
#guard [(-1 : Int),2].all fun i =>
  (match arrayRoundtrip i with | .error s => s.contains "BOUNDS" | _ => false) &&
  refused (.arrayGet false) [.scalar i,.fixedArray 2 7 {}] "BOUNDS"

private def pair := [(8,true),(8,false)]
private def roundtrip := do
  let bs ← run (.packValue pair) [.record #[.scalar (-1),.scalar 255]]
  run (.unpackValue pair) bs

#guard (match roundtrip with | .ok [.record #[.scalar (-1),.scalar 255]] => true | _ => false)
#guard refused (.packValue pair) [.record #[.scalar 7]] "字段数"
#guard refused (.packValue pair) [.record #[.scalar 7,.record #[]]] "标量字段"

def main : IO Unit := IO.println "storage safety OK"
