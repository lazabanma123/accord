import Accord.IR.FrameInputs

/-! 区分名字的占位和活对象。新占位可能来自显式占位、移动、复制、
    解包、取元素以及调用的写回或返回列。单个返回名不在复合列中。 -/
namespace Accord.Activation
open SHITalgebra

def inheritFrom (before : List Nat) (x y : Nat) :=
  if before.contains x then [y] else []

def moved (before : List Nat) : Owner.Instr → List Nat
  | .move x y => inheritFrom before x y
  | _ => []

def returned (args : List (Passing × Nat)) : List Nat :=
  args.filterMap fun (m,x) =>
    if m == .owned || m == .shared then some x else none

def added (before : List Nat) : Accord.Op → List Nat
  | .vacant x _ => [x]
  | .mem i _ => moved before i
  | .duplicate x y .. => inheritFrom before x y
  | .elements (.take _ x ty _) _ => ResultPorts.owners [(x,ty)]
  | .openCell _ xs _ => ResultPorts.owners xs
  | .invoke _ args _ fields _ => returned args ++ ResultPorts.owners (fields.getD [])
  | _ => []

private def edge : Accord.Op → Option (Nat × Nat)
  | .mem (.move x y) _ | .duplicate x y .. => some (x,y)
  | _ => none

-- 只对循环求不动点。循环内沿任意回边重复，最后再逐条核对候选集。
private def dependencies : Code → List (Nat × Nat)
  | .block ops => ops.filterMap edge
  | .seq a b | .branch a b => dependencies b ++ dependencies a
  | .loop test body => dependencies body ++ test.filterMap edge
  | .exit _ => []

private def close (edges : List (Nat × Nat)) (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | n+1 =>
    let ys := edges.foldl (fun acc (x,y) => if acc.contains y then acc.insert x else acc) xs
    if ys.length == xs.length then xs else close edges ys n

def accepts (xs : List Nat) (op : Accord.Op) :=
  match op with
  | .mem (.move x y) _ | .duplicate x y .. => !xs.contains y || xs.contains x
  | _ => !(added [] op).any xs.contains

abbrev Needs := Option (List Nat)

-- 逆向传播，none 表示当前规则不足以给出条件，some [] 表示无条件。
def prior (op : Accord.Op) (after : Needs) : Needs := do
  let xs ← after
  match op with
  | .mem (.move x y) _ =>
    if xs.contains y then some (x :: xs.filter (· != y)) else some xs
  | .duplicate x y .. =>
    if xs.contains y then some (x :: xs) else some xs
  | _ => if (added [] op).any xs.contains then none else some xs

def both (left right : Needs) : Needs := do
  let xs ← left
  let ys ← right
  return (xs ++ ys).eraseDups

def repeatable (body : Code) (result : List Nat) (fall : Needs) : Needs := do
  let endNames ← fall
  let edges := dependencies body
  let xs := close edges (result ++ endNames).eraseDups edges.length
  if (result ++ endNames).all xs.contains && body.allOps (accepts xs) then some xs else none

def scan (result : List Nat) : Code → Needs → Needs
  | .block ops, fall => ops.foldr prior fall
  | .exit _, _ => some result
  | .seq a b, fall => scan result a (scan result b fall)
  | .branch a b, fall => both (scan result a fall) (scan result b fall)
  | loop@(.loop ..), fall => repeatable loop result fall

def inspect (p : Procedure) : Needs :=
  match p.output with
  | none => some []
  | some x => scan [x] p.code (some [x])

def demand (p : Procedure) := (inspect p).getD []
def checked (p : Procedure) := (inspect p).isSome

end Accord.Activation
