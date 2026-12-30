import Accord.Interpreter
import Accord.Proof.AggregateSafetyReady
import Accord.Proof.AggregateSafetyTransfer

/-! 运行 lake env lean --run Tests/Checks/CheckAggregateSafety.lean。
    重复的共享实参必须能读取同一块，写入或移动其中一端必须拒绝。 -/
open Accord Accord.Run StoredShape

private def layout : CellLayout := {size := 8,alignment := 8}

private def permitted (op : ElementOp) := Lower.respects [.shared,.shared] [] (.elements op layout)
#guard permitted (.get 1 3 4)
#guard !permitted (.append 1 3 .i32)
#guard !permitted (.take 1 3 .i32 0)
#guard !permitted (.set 1 4 3)
#guard !permitted (.swapLast 1 4)
#guard !permitted (.relocate 3 1)
#guard !permitted (.relocate 1 3)
#guard !permitted (.append 3 1 (.cell .i32))
#guard !permitted (.take 3 1 (.cell .i32) 7)
#guard !Lower.respects [.shared] [] (.seal 3 [(1,.cell .i32)])
#guard !Lower.respects [.shared] [] (.openCell 3 [(1,.cell .i32)] [4])

#guard [4,6,8].map (width (some 2)) == [2,4,6]
#guard [4,6,8].map (width none) == [4,6,8]
#guard [4,6,8].map (width (some 0)) == [0,0,0]

example (f : Frame) : ¬ElementInputs (some 2) f (.swapLast 1 4) := by
  simp [ElementInputs]

-- 在外层第二列放置对象，该对象的第一列仍然受保护。
example : Family (some 1) [.value (.scalar 0),.vacant] :=
  .scalar (.vacant (by simp [Protected,width]) .nil)

example : ¬Family (some 1) [.value (.scalar 0),.owned 0 [.vacant,.value (.scalar 1)]] := by
  intro h
  cases h
  rename_i tail
  cases tail
  rename_i first _
  cases first
  rename_i outside _
  exact outside (by simp [Protected,width])

-- 在单列缓冲区里改载荷种类。容量、下标和物理根都保持不变。
private def single (part : Stored) : Frame := {
  stack := [.scalar (8*64+3)]
  exec := {fuel := 100,events := none}
  width := 2
  heap.data := fun j => if j == 1 then some 0 else none
  env := fun i => if i == 1 then some 1 else none
  trees := ({} : Std.HashMap Nat (Array Stored)).insert 1 #[part]
  vars := (({} : Std.HashMap Nat Value).insert 4 (.scalar 0)).insert 3 (.scalar 42)
}

private def fits (part : Stored) (op : ElementOp) : Bool :=
  (elements (single part) op layout).isOk

#guard fits (.value (.scalar 17)) (.get 1 3 4)
#guard fits (.value (.scalar 17)) (.set 1 4 3)
#guard !fits (.owned 17 []) (.get 1 3 4)
#guard !fits (.owned 17 []) (.set 1 4 3)
#guard !fits .vacant (.get 1 3 4)
#guard !fits (.value (.scalar 17)) (.append 1 3 .i32)
#guard !fits (.owned 17 []) (.take 1 1 (.cell .i32) 5)
#guard fits (.owned 17 []) (.take 1 2 (.cell .i32) 5)
#guard !(openCell (single (.owned 17 [])) 1 [(2,.i32)]).isOk
#guard !(openCell (single .vacant) 1 [(1,.cell .i32)]).isOk

-- 根未绑定时即使 E 中没有元素动作，也不能凭指令本身捏造根的物理身份。
example (f : Frame) (missing : f.env 1 = none) :
    ¬AggregateSafety.Ready f (.elements (.get 1 3 4) layout) := by
  rintro ⟨_,_,_,bound,_⟩
  rw [show AggregateSafety.block (.get 1 3 4) = 1 from rfl,missing] at bound
  contradiction

private def aliased := "import std.collections.vec;
fn sum = (a: ref Vec(i32), b: ref Vec(i32)) -> i32 {
    let left = vec.get(a, 0);
    let right = vec.get(b, 0);
    match left {
        Some(x) => { match right {
            Some(y) => { return x + y; }
            None => { return -3; }
        } }
        None => { return -2; }
    }
}
fn run = () -> Result(i32, AllocError) {
    let v = Vec.try_new(i32, 1).try!();
    let n = vec.try_push(v, 21).try!();
    let score = sum(v, v);
    Ok(score)
}
fn main = () -> i32 {
    let r = run();
    match r { Ok(n) => { return n; } Err(_) => { return -1; } }
}"

private def check (src : String) (cases : List (Option Nat × Int × Nat)) : IO Unit := do
  let p ← IO.ofExcept (checkProgram src)
  for (limit,value,n) in cases do
    let out ← IO.ofExcept (p.run true 1000000 limit)
    let made := (out.events.filter fun e => e.startsWith "C " && e != "C heap").size
    let released := (out.events.filter fun e => e.startsWith "F " && e != "F heap").size
    unless out.value == value && made == n && released == n do
      throw (IO.userError s!"limit={limit} expected {value} {n}/{n} got {out.value} {made}/{released}")

private def reject (src reason : String) : IO Unit := do
  let .error message := checkProgram src | throw (IO.userError s!"expected rejection {reason}")
  unless message.contains reason do throw (IO.userError message)

def main : IO Unit := do
  check aliased [(none,42,1)]
  reject (aliased.replace "a: ref" "a: mut") "ALIAS"
  let docs ← IO.FS.readFile "Tests/fixtures/vec-document.ac"
  check docs [(none,42,11),(some 3,-1,3),(some 6,10,6),(some 9,22,10)]
  reject (docs.replace "vec.pop(docs)" "vec.get(docs, 0)") "COPY"
  reject (docs.replace "let b = document(12)" "let again = score(a); let b = document(12)") "MOVED"
  check (← IO.FS.readFile "examples/vec-owned.ac") [(none,7,4),(some 3,35,3)]
  IO.println "aggregate safety OK"
