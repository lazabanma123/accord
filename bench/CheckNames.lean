import SHITalgebra.Derived.Algebra.CheckCost

/-! 在仓库根目录下运行 lake exe checkNames，附加 --check 只跑回归。 -/
namespace CheckNames
open SHITalgebra Owner E

-- 旧路径只调用 resolve，避免 @[csimp] 把两组都编译成新实现。
private def original (env : Env) : List Instr → Option (Env × List Op)
  | [] => some (env, [])
  | i :: xs => do
    let (next, ops) ← resolve env i
    let (last, tail) ← original next xs
    return (last, ops ++ tail)

private theorem original_eq (env : Env) (xs : List Instr) :
    original env xs = Owner.lower env xs := by
  induction xs generalizing env with
  | nil => rfl
  | cons i xs ih => simp only [original, Owner.lower, ih]

private def evaluate (xs : List Instr) : Option (Env × Table) := do
  let (e, ops) ← original empty xs
  let t ← execute Table.step {} ops
  return (e, t)

private def baseline (xs : List Instr) : Option Plan := do
  let (e, _) ← evaluate xs
  if (names (.block xs)).all (fun x => empty x == e x) then some (.block xs) else none

example (xs : List Instr) : baseline xs = Program.check (.block xs) := by
  unfold baseline evaluate
  rw [original_eq]
  change (do
    let (e, _) ← evalWith Table.step Frame.start.env Frame.start.table xs
    if (names (.block xs)).all (fun x => empty x == e x) then some (Plan.block xs) else none) = _
  unfold Program.check
  rw [build]
  unfold Frame.advance
  split <;> rename_i ran <;> rw (occs := .pos [1]) [ran] <;> rfl

private def current (xs : List Instr) := Program.check (.block xs)

private def regression : IO Unit := do
  let cases : List (List Instr × Bool) := [
    ([], true),
    ([.create 0 0 7, .move 0 1, .read 0, .free 1], false),
    ([.create 0 0 7, .move 0 0, .free 0], false),
    ([.create 0 0 7, .create 1 1 8, .move 0 1, .free 1], false),
    ([.create 0 0 7, .create 1 0 8, .free 1, .free 0], false),
    ([.create 0 0 7, .free 0, .create 0 0 8, .write 0 9, .read 0, .free 0], true),
    (CheckCost.chain 64, false), (CheckCost.moves 64, true)]
  for (xs, ok) in cases do
    for checkFn in [baseline, current] do
      match checkFn xs with
      | some (.block ys) =>
        unless ok && reprStr xs == reprStr ys do throw (IO.userError s!"wrong plan {repr xs}")
      | none => if ok then throw (IO.userError s!"unexpected rejection {repr xs}")
      | _ => throw (IO.userError "expected a block plan")
  -- 非空入口。移交和释放必须遮住原始绑定，未触及的名字仍可读。
  let initial : Env := fun x => if x == 0 then some 7 else if x == 2 then some 9 else none
  for checkFn in [original, Owner.lower] do
    let some (env, [.use (.slot 7) (.write 5), .use (.slot 7) .free]) ←
      pure (checkFn initial [.move 0 1, .write 1 5, .free 1])
      | throw (IO.userError "wrong lowering from a nonempty environment")
    unless env 0 == none && env 1 == none && env 2 == some 9 do
      throw (IO.userError "wrong exported bindings")
    if (checkFn initial [.free 0, .read 0]).isSome || (checkFn initial [.move 0 2]).isSome then
      throw (IO.userError "invalid access to incoming bindings")
    let chain := (List.range 16).map fun i => Instr.move (i + 10) (i + 11)
    let trail := [.move 0 10] ++ chain
    let some (ending, []) ← pure (checkFn initial trail)
      | throw (IO.userError "lost an incoming name")
    unless ending 0 == none && ending 26 == some 7 && ending 2 == some 9 do
      throw (IO.userError "wrong indexed exit")
    if (checkFn initial (trail ++ [.read 0])).isSome ||
        (checkFn initial (trail ++ [.move 26 2])).isSome then
      throw (IO.userError "stale or occupied name in indexed path")
  let init := Program.block [.create 0 7 42]
  for (x, ok) in [(1,true), (0,false)] do
    let tail := Program.block [.move 0 1, .read x, .free 1]
    unless (Program.check (.seq init tail)).isSome == ok do
      throw (IO.userError "wrong cross-block result")

private def measure (label : String) (n : Nat) (xs : List Instr) (accept : Bool) : IO Unit := do
  let input ← IO.mkRef xs
  let repeats := max 1 (4096 / max 1 n)
  for (variant, checkFn) in [("original", baseline), ("current", current)] do
    let mut samples := #[]
    for i in [:6] do
      let start ← IO.monoNanosNow
      for _ in [:repeats] do
        unless (checkFn (← input.get)).isSome == accept do
          throw (IO.userError s!"{variant} {label} n={n} unexpected result")
      let dt := (← IO.monoNanosNow) - start
      if i != 0 then samples := samples.push (dt / repeats)
    IO.println s!"{variant},{label},{n},{repeats},{(samples.qsort (· < ·))[2]!}"

def run (args : List String) : IO Unit := do
  regression
  if args == ["--check"] then return
  IO.println "variant,case,n,repeats,median_ns_per_block"
  for n in [1, 4, 16, 32, 64, 128, 256] do
    measure "move" n (CheckCost.moves n) true
    measure "leak" n (CheckCost.chain n) false
    measure "read" n ([.create 0 0 7] ++ List.replicate n (.read 0) ++ [.free 0]) true
    let ids := List.range n
    measure "grow" n (ids.map (fun i => .create i i 7) ++ ids.reverse.map (fun i => .free i)) true
end CheckNames

def main := CheckNames.run
