import Accord.Interpreter
import SHITalgebra.Derived.Algebra.ReleaseOrder

/-! 在仓库根目录下运行 lake env lean --run bench/Check.lean。
    固定输入先预热，再取五次中位数。只测检查，不执行 Accord 程序。 -/
namespace CheckBench
open SHITalgebra
open E.Dep.Flow

def measure {α : Type} (label : String) (n : Nat) (input : α) (run : α → Bool) : IO Unit := do
  let ref ← IO.mkRef input
  let mut times := #[]
  let mut allocs := #[]
  for i in [:6] do
    let arg ← ref.get
    let h ← IO.getNumHeartbeats
    let t ← IO.monoNanosNow
    unless run arg do throw (IO.userError s!"{label} n={n}: unexpected result")
    let dt := (← IO.monoNanosNow) - t
    let dh := (← IO.getNumHeartbeats) - h
    if i != 0 then
      times := times.push dt
      allocs := allocs.push dh
  IO.println s!"{label},{n},{(times.qsort (· < ·))[2]!},{(allocs.qsort (· < ·))[2]!}"

def moves (n : Nat) : List Owner.Instr :=
  [.create 0 0 7] ++ (List.range n).map (fun i => .move i (i+1)) ++ [.free n]

def growing (n : Nat) : List Owner.Instr :=
  let xs := List.range n
  xs.map (fun i => .create i i 7) ++ xs.reverse.map (fun i => .free i)

def blockOK (ops : List Owner.Instr) := (E.Program.check (.block ops)).isSome

-- 独立保留基线表达式，避免 @[csimp] 也把对照组替换成索引实现。
def scanSlot (c : Accord.Context) : Nat :=
  let n := c.state.history.created.length
  ((List.range n).find? fun s => !c.state.table.live s).getD n

def scanOwners (env : Owner.Env) (ids : List Owner.Name) (order : List Slot) :=
  order.filterMap fun s => ids.find? (fun x => env x == some s)

example (c : Accord.Context) : scanSlot c = c.freeSlot := rfl
example : scanOwners = Owner.Bundle.owners := rfl

def fixture (slots : List Nat) : IO Accord.Context := do
  let mut st := Accord.CheckedState.start
  for i in slots do
    let some next := st.advance (.root i i 7 .value)
      | throw (IO.userError "invalid slot fixture")
    st := next
  return { state := st }

def source (n : Nat) (shortScope : Bool) : String :=
  let lines := (List.range n).map fun i =>
    let line := s!"let x{i} = heap.new(7);"
    if shortScope then "{ " ++ line ++ " }" else line
  "fn main = () -> i32 {\n" ++ String.intercalate "\n" lines ++ "\n0\n}\n"

def checkSize (n : Nat) : IO Unit := do
  measure "read" n ([.create 0 0 7] ++ List.replicate n (.read 0) ++ [.free 0]) blockOK
  measure "move" n (moves n) blockOK
  let ops := growing n
  measure "grow" n ops blockOK
  measure "projection" n ops fun xs => Accord.Projection.check (.seq (.block xs) (.exit .returned))
  let ctx ← fixture (List.range n)
  measure "slot" n ctx fun c => scanSlot c == n
  measure "slot_checked" n ctx fun c => c.freeSlot == n
  let frees : List Owner.Instr := (List.range n).map fun i => .free i
  let env : Owner.Env := fun i => if i < n then some i else none
  let summary := ReleaseOrder.scan env frees
  let count := summary.sites.foldl (fun k site => k + site.2.length) 0
  unless count == n*(n-1)/2 do throw (IO.userError "wrong predecessor count")
  measure "summary" n frees fun xs => (ReleaseOrder.scan env xs).sites.length == n

def checkSchedule (n : Nat) : IO Unit := do
  let pool := List.range n
  let edges := (List.range (n-1)).map fun i => (i+1,i)
  let expected := some pool.reverse
  let test := fun xs => Partial.schedule edges xs == expected
  measure "ready_first" n pool.reverse test
  measure "ready_last" n pool test

-- 用与默认堆相同的根和子槽准备每次分配前的状态，计时不含建表。
def checkHeap (n : Nat) : IO Unit := do
  let some root := Accord.CheckedState.start.advance (.root 0 0 0 .allocator)
    | throw (IO.userError "invalid root")
  let mut ctx : Accord.Context := { state := root }
  let mut before := #[]
  for i in [:n] do
    before := before.push ctx
    let some st := ctx.state.advance (.alloc (i+1) (i+1) 7 .value 0)
      | throw (IO.userError "invalid allocation")
    ctx := { state := st }
  let test := fun (pick : Accord.Context → Nat) (xs : Array Accord.Context) =>
    xs.all fun c => pick c == c.state.history.created.length
  measure "slots" n before (test scanSlot)
  measure "slots_checked" n before (test Accord.Context.freeSlot)
  let ids := (List.range (n+1)).reverse
  measure "owners" n ctx.state fun s =>
    scanOwners s.env ids s.history.created.reverse == ids
  measure "owners_checked" n ctx.state fun s =>
    Owner.Bundle.owners s.env ids s.history.created.reverse == ids
  let expected := fun (ops : List Owner.Instr) =>
    ops.map (fun i => match i with
      | .free x => x
      | _ => n+1) == ids
  -- 直接调用通用出口，绕开 CheckedState 的已证明替换。
  measure "unwind_ref" n ctx.state fun s =>
    match L1.Unwind.unwind s.toState ids [] with
    | none => false
    | some (_,ops) => expected ops
  measure "unwind" n ctx.state fun s =>
    match s.unwind ids with
    | none => false
    | some (_,ops) => expected ops

def checkSourceSize (n : Nat) : IO Unit := do
  for shortScope in [false,true] do
    let src := source n shortScope
    if let .error msg := Accord.checkSource src then throw (IO.userError msg)
    measure (if shortScope then "scoped" else "retained") n src fun s => (Accord.checkSource s).isOk

def run : IO Unit := do
  if blockOK [.create 0 0 7, .move 0 1, .read 0, .free 1] then
    throw (IO.userError "old owner accepted")
  if (Partial.schedule [(1,0),(0,1)] [0,1]).isSome then
    throw (IO.userError "dependency cycle accepted")
  for (slots, expected) in [([],0),([2,1],0),([0,3,2],1),([2,0,1],3)] do
    let ctx ← fixture slots
    unless ctx.freeSlot == expected && scanSlot ctx == expected do
      throw (IO.userError "wrong free slot")
  unless Owner.Bundle.owners (fun x => if x == 0 then none else some 5) [0,2,1] [5,4,5] == [2,2] do
    throw (IO.userError "owner lookup order changed")
  IO.println "case,n,median_ns,median_heartbeats"
  for n in [32,64,128,256] do checkSize n
  for n in [8,16,32,64] do checkSchedule n
  for n in [16,32,64,128] do
    checkHeap n
    checkSourceSize n

end CheckBench

def main : IO Unit := CheckBench.run
