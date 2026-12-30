import Accord.Interpreter
import Accord.Api
import Accord.Backend.C11
import Accord.Optimization.C11Snapshot
import Accord.Optimization.C11CheckedAdd
import Accord.Optimization.C11SignedDiv
import Accord.Proof.Replay
import Accord.IR.Duplicate
import Accord.Proof.Acceptance
import Tests.FrameSound
import Tests.CallEntry
import Tests.ElementSound
import Accord.Proof.ReturnSlots
import Accord.Proof.TaskBridge
import Accord.Proof.TreeCleanup
import Accord.Proof.BufferBridge

namespace Accord.Tests

def result (src : String) : Option Int :=
  (runSource src).toOption.map (·.value)

def mainFn (body : String) := "fn main = () -> i32 { " ++ body ++ " }"

def rejects (src msg : String) : Bool :=
  match checkSource src with
  | .ok _ => false
  | .error why => why.contains msg

def failsAtRun (src msg : String) (fuel := 1000000) : Bool :=
  match checkSource src with
  | .error _ => false
  | .ok ps => match interpret ps false fuel with
    | .ok _ => false
    | .error why => why.contains msg

#guard result (mainFn "2 + 4 * 10") == some 42
#guard result (mainFn "10 - 4 - 3") == some 3
#guard result (mainFn "(-7 / 2) * 10 + (-7 % 2)") == some (-31)
#guard result (mainFn "let a = heap.new(-2147483648); a.read()") == some (-2147483648)
#guard result (mainFn "let a = 1; let b = a; a = 3; a + b") == some 4
#guard result (mainFn "if false { return 1 / 0; } else { return 9; }") == some 9
#guard result (mainFn "let c: Bool = true; if c { return 5; } 3") == some 5
#guard result (mainFn "let x = 10; { x = x + 1; } x") == some 11
#guard result "fn sub = a: i32 -> b: i32 -> i32 { a - b }
               fn main = () -> i32 { sub(47, 5) }" == some 42
#guard result "fn pos = a: i32 -> Bool { a > 0 }
               fn main = () -> i32 { if pos(1) { return 1; } 0 }" == some 1
#guard result "fn fact = n: i32 -> i32 {
                 if n <= 1 { return 1; }
                 n * (fact(n - 1))
               }
               fn main = () -> i32 { fact(5) }" == some 120

def moved := mainFn "let a = heap.new(7); let b = a; b.write(42); b.read()"
#guard (runSource moved true).toOption ==
  some ⟨42,#["C heap","C a = 7","Move a -> b","W b = 42","R b = 42","F b","F heap"]⟩
-- 类型只描述所有权，默认分配入口和模型堆根仍叫 heap。
def ownedShared := "pub fn read_twice = (a: ref Owned(i32), b: ref Owned(i32)) -> i32 {
    add(a.read(), b.read())
}
fn main = () -> i32 {
    let a: Owned(i32) = heap.new(21);
    let b = a;
    read_twice(b, b)
}"
#guard (runSource ownedShared true (heapLimit := some 1)).toOption ==
  some ⟨42,#["C heap","C a = 21","Move a -> b","Call read_twice","R a = 21","R b = 21",
    "Return read_twice","F b","F heap"]⟩
#guard rejects (mainFn "let a: Heap(i32) = heap.new(7); 0") "已改名为 Owned(T)"
#guard rejects (mainFn "let a: Owned(i32) = 7; 0") "TYPE"

def cloned := mainFn "let a = heap.new(7); let b = clone(a); b.write(42); a.read()"
#guard (runSource cloned true).toOption ==
  some ⟨7,#["C heap","C a = 7","R a = 7","C b = 7","W b = 42","R a = 7","F b","F a","F heap"]⟩
#guard match runSource cloned (heapLimit := some 1) with
  | .error msg => msg.contains "OOM: b"
  | .ok _ => false
#guard rejects (mainFn "let a = heap.new(7); let b = copy(a); 0") "clone(a)"
#guard rejects (mainFn "let a = heap.new(7); let b = heap.copy(a); 0") "clone(x)"
#guard rejects (mainFn "let a = heap.new(7); let b = a; let c = clone(a); 0") "MOVED"
#guard (runSource (mainFn "let a = 7; let b = clone(a); a = 35; add(a, b)") true
  (heapLimit := some 0)).toOption == some ⟨42,#[]⟩
#guard result "fn f = () -> i32 { let y = heap.new(4); y.read() }
               fn main = () -> i32 { let a = heap.new(6); (f()) + a.read() }" == some 10

-- 真实出口制造中间空槽。旧名不能读，仍存活的子资源阻止清理根。
private def reuseSlot : Option Bool := do
  let root ← CheckedState.start.advance (.root 0 0 0 .allocator)
  let a ← root.advance (.alloc 1 root.freeSlot 7 .value 0)
  let b ← a.advance (.alloc 2 a.freeSlot 8 .value 0)
  let moved ← b.advance (.move 2 3)
  let (gap,[.free 1]) ← moved.unwind [1] | none
  let filled ← gap.advance (.alloc 4 gap.freeSlot 9 .value 0)
  let (done,[.free 4, .free 3, .free 0]) ← filled.unwind [0,3,4] | none
  return gap.freeSlot == 1 && filled.freeSlot == 3 && done.freeSlot == 0 &&
    (gap.advance (.read 2)).isNone && (gap.unwind [0]).isNone &&
    (gap.advance (.alloc 5 2 0 .value 0)).isNone

#guard reuseSlot == some true

-- 移走的旧名字可以跳过，活名字重复出现则必须拒绝。
private def checkedExit : Option Bool := do
  let root ← CheckedState.start.advance (.root 0 0 0 .allocator)
  let child ← root.advance (.alloc 1 1 7 .value 0)
  let moved ← child.advance (.move 1 2)
  let (kept,[]) ← moved.unwind [1,1] | none
  let (outer,[.free 2]) ← kept.unwind [1,2] | none
  let (done,[.free 0]) ← outer.unwind [0] | none
  return (moved.unwind [2,2]).isNone && (moved.unwind [0]).isNone &&
    (kept.advance (.read 2)).isSome && done.freeSlot == 0

#guard checkedExit == some true
#guard SHITalgebra.Owner.Bundle.owners (fun x => if x == 0 then none else some 5)
  [0,2,1] [5,4,5] == [2,2]

def early := mainFn "let a = heap.new(1);
  while true {
    let b = heap.new(2);
    if true { let c = heap.new(3); return c.read(); }
  }
  0"
#guard (runSource early true).toOption ==
  some ⟨3,#["C heap","C a = 1","C b = 2","C c = 3","R c = 3","F c","F b","F a","F heap"]⟩
#guard result (mainFn "let a = heap.new(0); while a.read() < 200 {
  let b = heap.new(1); a.write(a.read() + b.read()); } a.read()") == some 200
#guard result (mainFn "let a = heap.new(2); if false { return 1; }
  let b = a; b.read()") == some 2
#guard result (mainFn "{ let a = heap.new(1); } let a = heap.new(2); a.read()") == some 2

#guard rejects (mainFn "let a = heap.new(7); let b = a; a.read()") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); let b = a; let c = a; 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); let b = a; if false { a.write(2); } 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); { let b = a; } 0") "SCOPE"
#guard rejects (mainFn "{ let a = heap.new(1); } a.read()") "UNBOUND"
#guard rejects (mainFn "let a = heap.new(7); let a = 1; 0") "DUPLICATE"
#guard rejects (mainFn "let a = 7; a.read()") "TYPE"
#guard rejects (mainFn "let a = heap.new(7); a.write(false); 0") "TYPE"
#guard rejects (mainFn "let x: Bool = 1; 0") "TYPE"
#guard rejects (mainFn "if true { return 1; }") "RETURN"
#guard rejects (mainFn "if 1 { return 1; } 0") "TYPE"
#guard rejects (mainFn "main(1)") "ARITY"
#guard rejects (mainFn "2147483648") "OVERFLOW"
#guard rejects (mainFn "let a = 9 0") "需要 ';'"
#guard rejects (mainFn "let a = 1;") "RETURN"
#guard failsAtRun (mainFn "2147483647 + 1") "OVERFLOW"
#guard failsAtRun (mainFn "1 / 0") "DIV_ZERO"
#guard failsAtRun (mainFn "while true {} 0") "LIMIT" 100
#guard failsAtRun (mainFn "main()") "LIMIT"

#guard rejects (mainFn "return 0; return 1;") "UNREACHABLE"
#guard rejects (mainFn "let a = 1; let b = copy(a); b") "clone(a)"
#guard rejects (mainFn "let a = heap.new(1); let b = heap.clone(a); 0") "COPY"
#guard result ("fn copy = x: i32 -> i32 { add(x, 1) } " ++ mainFn "let b = copy(41); b") == some 42
#guard result (mainFn "let a = heap.new(7); let b = clone(a); a.write(1); b.read()") == some 7
#guard (runSource (mainFn "let x = 4; x + 2") true).toOption == some ⟨6,#[]⟩
#guard rejects "fn unused = () -> i32 { let x = heap.new(1); let y = x; x.read() }
                fn main = () -> i32 { 0 }" "MOVED"
#guard rejects (mainFn "while false { let a = heap.new(1); } a.read()") "UNBOUND"
#guard result (mainFn "let a = heap.new(42); if true { return a.read(); }
  let b = a; b.write(0); b.read()") == some 42

-- 参数组、捕获时机、跨函数交还与调用语句。
def addFn := "fn add = a: i32 -> b: i32 -> i32 { a + b } "
#guard result (addFn ++ mainFn "let a = 1; let inc = add(a); a = 5; inc(41)") == some 42
#guard result (addFn ++ mainFn "let inc = add(1); (inc(19)) + (inc(21))") == some 42
#guard result (addFn ++ "fn factory = x: i32 -> (i32 -> i32) { add(x) }
  fn main = () -> i32 { let f = factory(5); f(37) }") == some 42
#guard result (addFn ++ "fn apply = (f: (i32 -> i32), x: i32) -> i32 { f(x) }
  fn main = () -> i32 { apply(add(43), -1) }") == some 42
def mixed := "fn f = x: i32 -> (y: i32, z: i32) -> i32 { x + y + z } "
#guard result (mixed ++ mainFn "let g = f(1); g(2, 3)") == some 6
#guard rejects (mixed ++ mainFn "let g = f(1, 2); g(3)") "ARITY"
#guard rejects (mixed ++ mainFn "let g = f(1); let h = g(2); h(3)") "ARITY"
#guard rejects (addFn ++ mainFn "let g = add(true); g(42)") "TYPE"
#guard rejects (addFn ++ mainFn "add -1") "负参数"
#guard rejects ("fn f = x: i32 -> ret: i32 { x } " ++ mainFn "0") "不写名字"
#guard rejects ("fn f = x: i32 -> i32 -> i32 { x } " ++ mainFn "0") "加括号"
#guard result ("fn log = x: i32 -> () { () } " ++ mainFn "log(12); log(13); 42") == some 42
#guard failsAtRun ("fn div = x: i32 -> i32 { 1 / x } " ++ mainFn "div(0); 42") "DIV_ZERO"
#guard rejects (addFn ++ mainFn "add(1); 42") "ARITY"
#guard rejects (mainFn "2; 42") "STMT"

-- 结构体按声明决定 Copy，不能通过组合或单独标记复制资源。
def idType := "struct NodeId { index: i32, gen: i32 } impl Copy for NodeId {} "
#guard (runSource (idType ++ mainFn "let a = NodeId(20, 2); let b = clone(a); add(a.index, b.gen)") true).toOption ==
  some ⟨22,#[]⟩
#guard rejects (idType ++ mainFn "let a = NodeId(20, 2); let b = copy(a); 0") "UNBOUND"
#guard result ("struct P { x: i32 } " ++ mainFn "let a = P(21); let b = clone(a); add(a.x, b.x)") == some 42
#guard rejects ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = a; let c = clone(a); 0") "MOVED"
#guard result (idType ++ mainFn "let a = NodeId(20, 1); let b = a; a.index + b.index") == some 40
#guard result ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = a; b.x") == some 1
#guard rejects ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = a; a.x") "MOVED"
#guard rejects ("struct P { x: i32 } struct Q { p: P } impl Copy for Q {} " ++ mainFn "0") "COPY"
#guard rejects ("struct H { data: Owned(i32) } impl Copy for H {} " ++ mainFn "0") "COPY"
#guard rejects ("struct A { b: B } impl Copy for A {} struct B { a: A } impl Copy for B {} " ++ mainFn "0") "COPY"
#guard rejects (idType ++ mainFn "let a = NodeId(1, true); 0") "TYPE"
#guard rejects (idType ++ mainFn "let a = NodeId(1, 2); a.missing") "FIELD"

-- 直接匹配与先绑定都必须经过库的分配契约，不能因丢弃错误而跳过导入。
def attempt := include_str "../examples/try-new.ac"
#guard rejects (attempt.replace "import std.memory.owned;" "") "IMPORT"
#guard result ("struct Flags { read: i32, write: i32 } " ++
  mainFn "let x = Flags(17, 24); x.write = 25; add(x.read, x.write)") == some 42
#guard (runSource (mainFn "{ let a = heap.new(1); } let b = heap.new(2); b.read()")
  (heapLimit := some 1)).toOption.map (·.value) == some 2
#guard (runSource moved (heapLimit := some 0)).toOption.isNone
#guard (runSource ("fn inner = () -> i32 { let x = heap.new(7); x.read() } " ++
  mainFn "let a = heap.new(42); inner()") (heapLimit := some 1)).toOption.isNone
#guard rejects ("import std.memory.owned; " ++ mainFn "match heap.try_new(0) { Ok(a) => {} Err(_) => {} } a.read()") "UNBOUND"

def oldApi := "pub fn f = x: i32 -> i32 { x }"
def newApi := "fn helper = x: i32 -> i32 { let a = heap.new(x); a.read() }
  pub fn f = x: i32 -> i32 { helper(x) }"
def diff (a b : String) := (do
  let before ← Api.snapshot a
  let after ← Api.snapshot b
  return Api.changes (← Api.decode (Lean.toJson before).compress) after : Check (List String)).toOption
#guard diff oldApi "pub fn f = x: i32 -> i32 { let y = clone(x); y }" == some []
#guard diff oldApi "pub fn f = x: i32 -> i32 { let a = heap.new(x); let b = clone(a); b.read() }" ==
  some ["f capabilities +Alloc"]
#guard diff oldApi newApi == some ["f capabilities +Alloc"]
#guard diff newApi oldApi == some []
#guard diff oldApi ("fn g = () -> i32 { 0 } " ++ oldApi) == some []
#guard diff oldApi "fn f = x: i32 -> i32 { x }" == some ["f removed"]
#guard diff ("pub " ++ addFn) "pub fn add = (x: i32, y: i32) -> i32 { x + y }"
  == some ["add signature changed"]
def summary (req src : List String) : Api.Snapshot :=
  ⟨2,[⟨"f",[["T"]],"T",[],[],req,src,[],[]⟩]⟩
#guard Api.changes (summary [] ["a"]) (summary ["T:Copy"] ["a","b"]) ==
  ["f requirements +T:Copy", "f sources +b"]
#guard Api.changes (summary ["T:Copy"] ["a","b"]) (summary [] ["a"]) == []

#guard result ("fn zero = () -> i32 { 42 }
  fn go = g: (() -> i32) -> i32 { g() } " ++ mainFn "go(zero)") == some 42
#guard result ("fn add = (x: i32, y: i32) -> i32 { x + y }
  fn go = g: (i32, i32 -> i32) -> i32 { g(40, 2) } " ++ mainFn "go(add)") == some 42
#guard rejects ("fn go = g: (i32, i32 -> i32) -> i32 { g(40, 2) } " ++ addFn ++ mainFn "go(add)") "TYPE"
#guard result ("fn noop = () -> () { let a = heap.new(1); () } " ++ mainFn "noop(); 42") == some 42
#guard rejects ("fn f = x: (Owned(i32) -> i32) -> i32 { 0 } " ++ mainFn "0") "COPY"
#guard diff (idType ++ "pub fn f = x: NodeId -> i32 { x.index }")
  "struct NodeId { gen: i32, index: i32 } impl Copy for NodeId {} pub fn f = x: NodeId -> i32 { x.index }"
  == some ["f record layout or Copy changed"]
#guard diff oldApi "pub fn f = x: i32 -> i32 { if x > 0 { return f(x - 1); } 0 }" == some []
#guard diff oldApi "pub fn f = x: i32 -> i32 { if false { let a = heap.new(2); } x }"
  == some ["f capabilities +Alloc"]

namespace Bindings

def rebound := "fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    let a = heap.new(35);
    add(b.read(), a.read())
}"
#guard (runSource rebound true).toOption ==
  some ⟨42,#["C heap","C a = 7","Move a -> b","C a@4:9 = 35","R b = 7","R a@4:9 = 35",
             "F a@4:9","F b","F heap"]⟩
#guard result (mainFn "let a = heap.new(7); let b = a; let a: u8 = 35; b.read()") == some 7
#guard rejects (mainFn "let a = 7; let b = a; let a = 35; a") "DUPLICATE"
#guard rejects (mainFn "let a = heap.new(7); let b = a; let a = clone(a); 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); let b = a; a = b; 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); let b = a; a = a; 0") "MOVED"
#guard rejects "fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    let a = heap.new(35);
    let c = a;
    a.read()
}" "6:5: MOVED: a 已移交（声明 4:9，移交 5:13）"
#guard result (mainFn "let a = 7; { let a = add(a, 1); a = 42; } a") == some 7
#guard result (mainFn "let a = heap.new(7); { let a = clone(a); a.write(35); } a.read()") == some 7
#guard rejects (mainFn "let a = heap.new(7); { let a = heap.new(1); let b = a; a.write(42); } a.read()") "MOVED"
#guard result (mainFn "let a = heap.new(7); { let a = heap.new(1); let b = a;
  let a = heap.new(2); a.write(35); } a.read()") == some 7
#guard result ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = a; let a = 41; add(b.x, a)") == some 42

-- 新值在移交前只算一次。写内容与替换的分配预算不同。
def updated := mainFn "let a = heap.new(7); a = heap.new(add(a.read(), 35)); a.read()"
#guard (runSource updated true (heapLimit := some 2)).toOption ==
  some ⟨42,#["C heap","C a = 7","R a = 7","C #new = 42","Move a -> #old","Move #new -> a",
             "F #old","R a = 42","F a","F heap"]⟩
#guard match runSource updated (heapLimit := some 1) with
  | .error msg => msg.contains "OOM: #new"
  | .ok _ => false
#guard (runSource (mainFn "let a = heap.new(7); a.write(42); a.read()") true
    (heapLimit := some 1)).toOption ==
  some ⟨42,#["C heap","C a = 7","W a = 42","R a = 42","F a","F heap"]⟩
#guard (runSource (mainFn "let a = heap.new(1); a = clone(a); a = heap.new(42); a.read()")
    (heapLimit := some 2)).toOption.map (·.value) == some 42
#guard result (mainFn "let a = heap.new(1); let b = heap.new(42); a = b; a.read()") == some 42
#guard rejects (mainFn "let a = heap.new(1); let b = heap.new(42); a = b; b.read()") "MOVED"
#guard rejects (mainFn "let a = heap.new(1); a = 42; 0") "TYPE"
#guard rejects (mainFn "let a = 1; a = heap.new(42); 0") "TYPE"
#guard result (mainFn "let a = heap.new(1); { a = heap.new(35); } let b = heap.new(7);
  add(a.read(), b.read())") == some 42
#guard result (mainFn "let a = heap.new(1); if true { a = heap.new(2); } a.read()") == some 2
#guard result ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = P(42); a = b; a.x") == some 42
#guard rejects ("struct P { x: i32 } " ++ mainFn "let a = P(1); let b = P(42); a = b; b.x") "MOVED"

def exchanged := mainFn "let a = heap.new(7); let b = replace(a, heap.new(35));
  add(a.read(), b.read())"
#guard (runSource exchanged true).toOption ==
  some ⟨42,#["C heap","C a = 7","C #new = 35","Move a -> b","Move #new -> a",
             "R a = 35","R b = 7","F a","F b","F heap"]⟩
#guard result (mainFn "let a = heap.new(7); let b = replace(a, clone(a));
  a.write(35); add(a.read(), b.read())") == some 42
#guard result (mainFn "let a = heap.new(7); let b = heap.new(35); let b = replace(a, b);
  add(a.read(), b.read())") == some 42
#guard rejects (mainFn "let a = heap.new(1); let b = replace(a, a); 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(1); let b: i32 = replace(a, heap.new(2)); b") "TYPE"
#guard result (mainFn "let a = 7; let b = replace(a, add(a, 28)); add(a, b)") == some 42
#guard result (mainFn "let a = heap.new(17); let b = replace(a, heap.new(25));
  let T = type_of(b); let c: T = b; add(a.read(), c.read())") == some 42
#guard result (mainFn "let a = 17; let T = type_of(replace(a, 25)); let c: T = 25; a + c") == some 42
#guard result ("struct replace { x: i32, y: i32 } " ++
  mainFn "let a = 17; let b = replace(a, 25); add(b.x, b.y)") == some 42
#guard result (mainFn "let replace = fn (a: i32, b: i32) -> i32 { a + b };
  let a = 17; let b = replace(a, 25); b") == some 42
#guard result ("fn replace = x: i32 -> y: i32 -> i32 { add(x, y) } " ++
  mainFn "let a = 7; let b = replace(a, 35); b") == some 42

def warnings (body : String) : Option (Array String) :=
  (checkSource (mainFn body)).toOption.map (·.flatMap (·.warnings))
#guard (warnings "let a = 7; a = a; a").any (fun ws => ws.size == 1 && ws[0]!.contains "SELF_ASSIGN")
#guard (warnings "let a = heap.new(1); let a = a; a.read()").any
  (fun ws => ws.size == 1 && ws[0]!.contains "SELF_MOVE")
#guard (warnings "let a = heap.new(1); a = clone(a); a.read()") == some #[]
#guard (warnings "let a = 1; { let a = a; } a") == some #[]
#guard (warnings "let a = 1; while a < 2 { a = a; a = 2; } a").any (·.size == 1)
#guard (runSource (mainFn "let a = heap.new(7); a = a; a.read()") true
    (heapLimit := some 1)).toOption ==
  some ⟨7,#["C heap","C a = 7","Move a -> #new","Move #new -> a","R a = 7","F a","F heap"]⟩
#guard rejects (mainFn "let a = 7; let a = a; 0") "DUPLICATE"
#guard rejects (mainFn "let a = heap.new(7); let a = clone(a); 0") "DUPLICATE"
#guard diff oldApi "pub fn f = x: i32 -> i32 { let a = x; let b = replace(a, 7); b }" == some []
#guard diff oldApi "pub fn f = x: i32 -> i32 { let a = heap.new(x);
  let b = replace(a, heap.new(1)); b.read() }" == some ["f capabilities +Alloc"]

end Bindings

namespace ControlFlow

def movedExit (cond : String) := mainFn
  ("let a = heap.new(7); if " ++ cond ++ " { let b = a; return b.read(); } a.write(35); a.read()")

#guard (runSource (movedExit "true") true).toOption ==
  some ⟨7,#["C heap","C a = 7","Move a -> b","R b = 7","F b","F heap"]⟩
#guard (runSource (movedExit "false") true).toOption ==
  some ⟨35,#["C heap","C a = 7","W a = 35","R a = 35","F a","F heap"]⟩
#guard rejects (mainFn "let a = heap.new(7); if false { let b = a; } a.write(35); a.read()") "SCOPE"
#guard rejects (mainFn "let a = heap.new(7); if false { let b = a; return a.read(); } 0") "MOVED"
#guard rejects (mainFn "let a = heap.new(7); if true { let b = a; let a = heap.new(1); } a.read()") "SCOPE"
#guard result (mainFn "let a = heap.new(7); if true { let a = heap.new(1); } a.read()") == some 7
#guard rejects (mainFn "let a = heap.new(7); if true { let b = a; return b.read(); }") "RETURN"

-- 后段再次分配时不能覆盖被真分支接管的活槽。
def joined (cond : String) := mainFn ("let a = heap.new(7); if " ++ cond ++
  " { a = heap.new(35); } let b = heap.new(7); add(a.read(), b.read())")
#guard result (joined "true") == some 42
#guard result (joined "false") == some 14
#guard rejects (mainFn "let a = heap.new(1); let b = heap.new(2);
  if true { let old = replace(a, b); } a.read()") "SCOPE"
#guard result (mainFn "let a = heap.new(1); let b = heap.new(2);
  if true { a = heap.new(40); } else { b = heap.new(8); }
  if false { a = heap.new(3); } else { b = heap.new(2); } a.read() + b.read()") == some 42

def churn (count : Nat) := mainFn ("let a = heap.new(0); while a.read() < " ++ toString count ++
  " { a = heap.new(add(a.read(), 1)); } a.read()")
#guard [0,1,2,10,200].all fun n =>
  (runSource (churn n) (heapLimit := some 2)).toOption.map (·.value) == some (Int.ofNat n)
#guard match runSource (churn 1) (heapLimit := some 1) with
  | .error msg => msg.contains "OOM"
  | _ => false

def jump (stmt : String) := mainFn ("let a = heap.new(0);
  while a.read() < 2 {
    let tmp = heap.new(1);
    if a.read() == 0 { let b = tmp; a.write(b.read()); " ++ stmt ++ " }
    a.write(add(tmp.read(), 1));
  } a.read()")
#guard (runSource (jump "continue;") true).toOption ==
  some ⟨2,#["C heap","C a = 0","R a = 0","C tmp = 1","R a = 0","Move tmp -> b",
    "R b = 1","W a = 1","F b","R a = 1","C tmp = 1","R a = 1","R tmp = 1",
    "W a = 2","F tmp","R a = 2","R a = 2","F a","F heap"]⟩
#guard (runSource (jump "break;") true).toOption ==
  some ⟨1,#["C heap","C a = 0","R a = 0","C tmp = 1","R a = 0","Move tmp -> b",
    "R b = 1","W a = 1","F b","R a = 1","F a","F heap"]⟩
#guard rejects (jump "") "SCOPE"
#guard rejects (mainFn "break; 0") "LOOP"
#guard rejects (mainFn "continue; 0") "LOOP"
#guard rejects (mainFn "while true { break; 0 } 0") "UNREACHABLE"
#guard rejects (mainFn "while false { if true { break; } else { continue; } 0 } 0") "UNREACHABLE"
#guard rejects (mainFn "let a = heap.new(1); while false { let b = a; continue; } 0") "SCOPE"
#guard rejects (mainFn "let a = heap.new(1); while false { { let b = a; break; } } 0") "SCOPE"
#guard rejects (mainFn "while true { if true { break; } x.write(1); } 0") "UNBOUND"
#guard result (mainFn "let n = 0; while n < 2 {
  let a = heap.new(1); let k = 0;
  while true { if k == 0 { k = 1; continue; } else { break; } }
  n = n + a.read(); } n") == some 2
#guard (runSource (mainFn "let a = heap.new(42); while true { let t = heap.new(0);
  while true { { let b = a; return b.read(); } } } 1 / 0") true).toOption ==
  some ⟨42,#["C heap","C a = 42","C t = 0","Move a -> b","R b = 42","F b","F t","F heap"]⟩
def retry := "import std.memory.owned; " ++ mainFn "let a = heap.new(42); while true {
  match heap.try_new(1) { Ok(t) => { break; } Err(_) => { let b = a; return b.read(); } }
  } 0"
#guard (runSource retry (heapLimit := some 1)).toOption.map (·.value) == some 42
#guard (runSource retry (heapLimit := some 2)).toOption.map (·.value) == some 0
#guard diff oldApi "fn test = () -> Bool { let t = heap.new(1); false }
  pub fn f = x: i32 -> i32 { while test() { break; } x }" == some ["f capabilities +Alloc"]

end ControlFlow

namespace Calls

-- 子调用须看到外层刚写入的值，逐层归还后由原持有者清理一次。
#guard (runSource (include_str "../examples/writeback.ac") true (heapLimit := some 1)).toOption ==
  some ⟨84,#["C heap","C a = 34","Call update","W x = 42","Call twice","R y = 42",
    "W y = 84","Return twice","R x = 84","Return update","R a = 84","F a","F heap"]⟩

def runWith (s : String) (n : Nat) := (runSource s (heapLimit := some n)).toOption.map (·.value)
def oom (s : String) (n : Nat) := match runSource s (heapLimit := some n) with
  | .error msg => msg.contains "OOM"
  | _ => false

def withA (body : String) := mainFn ("let a = heap.new(7); " ++ body)
def bump := "fn bump = x: Owned(i32) -> Owned(i32) { x.write(add(x.read(), 35)); return x; } "
def change := "fn bump = x: Owned(i32) -> Owned(i32) { x = heap.new(42); return x; } "
def back := withA "a = bump(a); a.read()"

#guard (runSource (bump ++ back) true (heapLimit := some 1)).toOption ==
  some ⟨42,#["C heap","C a = 7","Call bump","R x = 7","W x = 42","Move x -> #ret",
    "Return bump","Move #ret2 -> a","R a = 42","F a","F heap"]⟩
#guard (runSource (change ++ back) true (heapLimit := some 2)).toOption ==
  some ⟨42,#["C heap","C a = 7","Call bump","C #new = 42","Move x -> #old","Move #new -> x",
    "F #old","Move x -> #ret","Return bump","Move #ret2 -> a","R a = 42","F a","F heap"]⟩
#guard oom (change ++ back) 1
#guard runWith (bump ++ withA "let b = bump(a); b.read()") 1 == some 42
#guard rejects (bump ++ withA "let b = bump(a); a.read()") "MOVED"
#guard rejects (bump ++ withA "bump(a); a = heap.new(42); 0") "MOVED"
#guard runWith (bump ++ withA "bump(a); let a = heap.new(42); a.read()") 1 == some 42
#guard runWith (bump ++ withA "let a = bump(a); a.read()") 1 == some 42
#guard rejects (bump ++ withA "let f = bump; 0") "CALL"
#guard rejects (bump ++ withA "bump(3); 0") "ARG"
#guard rejects (bump ++ mainFn "let a = 7; bump(a); 0") "TYPE"

def set := "fn set42 = x: mut Owned(i32) -> () { x.write(42); return (); } "
def renew := "fn set42 = x: mut Owned(i32) -> () { x = heap.new(42); () } "
def releaseLocal := "fn dropIt = x: Owned(i32) -> () { let y = x; () } "
def conditional := "fn f = (x: mut Owned(i32), flag: Bool) -> () {
  if flag { let y = x; return (); } return (); } "
#guard runWith (set ++ withA "set42(a); a.read()") 1 == some 42
#guard runWith (renew ++ withA "set42(a); a.read()") 2 == some 42
#guard oom (renew ++ withA "set42(a); a.read()") 1
#guard rejects (conditional ++ mainFn "0") "BALANCE"
#guard rejects (releaseLocal ++ withA "dropIt(a); a.read()") "MOVED"
#guard runWith (releaseLocal ++ withA "dropIt(a); let b = heap.new(42); b.read()") 1 == some 42
#guard runWith ("fn f = (x: Owned(i32), flag: Bool) -> () {
  if flag { let y = x; return (); } let z = x; () } " ++
  withA "f(a, true); let b = heap.new(42); b.read()") 1 == some 42
#guard runWith ("fn f = (x: mut Owned(i32), flag: Bool) -> () {
  if flag { x.write(42); return (); } () } " ++ withA "f(a, false); a.read()") 1 == some 7
#guard runWith ("fn f = x: Owned(i32) -> i32 { let y = x; y.read() } " ++
  withA "let n = f(a); n") 1 == some 7
#guard rejects ("fn f = x: Owned(i32) -> i32 { let y = x; y.read() } " ++
  withA "let n = f(a); a.read()") "MOVED"

def twice := "fn sum = (x: ref Owned(i32), y: ref Owned(i32)) -> i32 { x.read() + y.read() } "
def mixed := "fn put = x: mut Owned(i32) -> y: ref Owned(i32) -> () { x.write(y.read()); () } "
#guard runWith (twice ++ withA "sum(a, a) + a.read()") 1 == some 21
-- 第一次调用可以重复读 x，返回后第二次调用必须读到 a 的新值。
#guard runWith (include_str "../examples/sequential-calls.ac") 3 == some 63
#guard rejects (mixed ++ withA "put(a, a); 0") "ALIAS"
#guard rejects (mixed ++ withA "let f = put(a); 0") "ARITY"
#guard runWith (mixed ++ withA "let b = heap.new(42); put(a, b); a.read()") 2 == some 42
#guard rejects ("fn f = (x: Owned(i32), y: Owned(i32)) -> () { y.write(1); () } " ++
  withA "f(a, a); 0") "ALIAS"
#guard rejects ("fn f = (x: Owned(i32), y: Owned(i32)) -> () { let b = x; let c = y; () } " ++
  withA "if false { f(a, a); return 1; } 0") "ALIAS"
#guard rejects ("fn f = (x: Owned(i32), y: Owned(i32)) -> () { set42(y); () } " ++
  set ++ withA "f(a, a); 0") "ALIAS"
#guard runWith ("fn f = (x: ref Owned(i32), y: ref Owned(i32)) -> i32 {
  { let y = heap.new(9); y.write(8); } x.read() + y.read() } " ++ withA "f(a, a)") 2 == some 14
#guard runWith ("fn exchange = (x: mut Owned(i32), y: Owned(i32)) -> Owned(i32) {
  let z = replace(x, y); z } " ++ withA "let b = heap.new(35); let old = exchange(a, b);
  a.read() + old.read()") 2 == some 42
#guard runWith ("fn inc = x: mut i32 -> () { x = x + 1; () } " ++
  mainFn "let a = 41; inc(a); a") 0 == some 42
#guard rejects ("fn inc = x: mut i32 -> () { x = x + 1; () } " ++ mainFn "inc(41); 0") "ARG"
#guard runWith ("fn readAndSet = (x: mut Owned(i32), old: i32) -> i32 { x.write(35); old } " ++
  withA "let n = readAndSet(a, a.read()); n + a.read()") 1 == some 42

def make := "fn make = n: i32 -> Owned(i32) { heap.new(n) } "
-- 工厂调用需要堆根，但仅在 type_of 里查询同一工厂不应建堆或产生调用事件。
#guard (runSource (make ++ mainFn "let T = type_of(make(1)); 42") true (heapLimit := some 0)).toOption ==
  some ⟨42,#[]⟩
#guard (runSource (make ++ mainFn "if true { let x = make(42); return x.read(); } 0")
    true (heapLimit := some 1)).toOption.any fun out =>
  out.value == 42 && out.events.count "C heap" == 1 && out.events.count "Call make" == 1 &&
    out.events.count "F x" == 1 && out.events.count "F heap" == 1
#guard !usesHeap #[.scatter default #[] [] []]
#guard runWith (make ++ mainFn "let a = make(42); a.read()") 1 == some 42
#guard runWith (make ++ mainFn "make(0); make(1); 42") 1 == some 42
#guard runWith (make ++ withA "a = make(42); a.read()") 2 == some 42
#guard oom (make ++ withA "a = make(42); a.read()") 1
#guard runWith ("fn dup = x: ref Owned(i32) -> Owned(i32) { clone(x) } " ++
  withA "let b = dup(a); b.write(35); a.read() + b.read()") 2 == some 42
#guard runWith ("fn test = v: mut Owned(i32) -> Bool { v.write(v.read() + 1); v.read() < 42 } " ++
  withA "while test(a) { continue; } a.read()") 1 == some 42
#guard runWith ("fn next = v: mut Owned(i32) -> () { v = heap.new(v.read() + 1); () } " ++
  withA "let saved = heap.new(11); while a.read() < 200 { next(a); }
    a.read() + saved.read()") 3 == some 211
#guard runWith ("fn rec = x: Owned(i32) -> n: i32 -> Owned(i32) {
  if n == 0 { return x; } x.write(x.read() + 1); rec(x, n - 1) } " ++
  withA "a = rec(a, 35); a.read()") 1 == some 42
#guard runWith ("fn f = (x: mut Owned(i32), n: i32) -> () { if n == 0 { return (); } g(x, n - 1); () }
  fn g = (x: mut Owned(i32), n: i32) -> () { x.write(42); f(x, n); () } " ++
  withA "f(a, 3); a.read()") 1 == some 42
#guard failsAtRun ("fn f = x: Owned(i32) -> i32 { f(x) } " ++ withA "f(a)") "LIMIT"

def publicRead := "pub fn set42 = x: ref Owned(i32) -> () { () }"
#guard diff publicRead ("pub " ++ set) == some ["set42 signature changed"]
-- 原位写入和整体替换都要归还绑定，writeback 本身不承诺归还同一实例。
#guard [set, renew].all fun src =>
  (Api.snapshot ("pub " ++ src)).toOption.map (fun s => s.exports.map (·.groups)) ==
    some [[["writeback Owned(i32)"]]]
#guard diff ("pub " ++ set) ("pub " ++ renew) == some ["set42 capabilities +Alloc"]
#guard diff ("pub " ++ set) "pub fn set42 = x: Owned(i32) -> () { let y = x; () }" ==
  some ["set42 signature changed"]
#guard (Api.snapshot "pub fn dup = x: ref Owned(i32) -> Owned(i32) { clone(x) }").toOption.map
  (fun s => s.exports.map fun f => (f.groups,f.capabilities)) == some [([["shared Owned(i32)"]],["Alloc"])]
#guard (Api.snapshot "pub fn id = x: Owned(i32) -> Owned(i32) { x }").toOption.map
  (fun s => s.exports.map fun f => (f.groups,f.capabilities)) == some [([["move Owned(i32)"]],[])]

-- 新值创建失败时保持旧实例。成功时局部 y 被移交，不能再次清理。
def attemptUpdate := "import std.memory.owned; fn f = x: mut Owned(i32) -> () {
  match heap.try_new(42) { Ok(y) => { x = y; return (); } Err(_) => { return (); } }
} " ++ withA "f(a); a.read()"
#guard runWith attemptUpdate 1 == some 7
#guard runWith attemptUpdate 2 == some 42
#guard runWith (twice ++ "fn relay = (x: ref Owned(i32), y: ref Owned(i32)) -> i32 { sum(x, y) } " ++
  mainFn "let a = heap.new(21); relay(a, a)") 1 == some 42
#guard runWith ("fn f = x: mut Owned(i32) -> i32 { x.write(x.read() + 1); x.read() }
  fn k = (a: i32, b: i32) -> i32 { 10 * a + b } " ++
  mainFn "let a = heap.new(3); k(f(a), f(a))") 1 == some 45
#guard runWith ("struct replace { a: i32, b: i32 } impl Copy for replace {}
  fn f = x: i32 -> i32 { let y = replace(x, 1); y.a } " ++ mainFn "f(42)") 0 == some 42
#guard rejects ("fn f = x: mut Owned(i32) -> flag: Bool -> Owned(i32) {
  if flag { return x; } return heap.new(1); } " ++ mainFn "0") "BALANCE"
#guard rejects (bump ++ withA "let b = bump(a); a = b; 0") "MOVED"
#guard runWith (bump ++ "fn g = x: mut Owned(i32) -> () { x = bump(x); () } " ++
  withA "g(a); a.read()") 1 == some 42
#guard runWith ("fn f = x: ref Owned(i32) -> Owned(i32) { return clone(x); } " ++
  withA "let b = f(a); a.write(35); b.read() + a.read()") 2 == some 42
#guard (Api.snapshot (renew ++ "pub fn wrapper = v: mut Owned(i32) -> () { set42(v); () }")).toOption.map
  (fun s => s.exports.map fun f => (f.groups,f.capabilities)) ==
    some [([["writeback Owned(i32)"]],["Alloc"])]

end Calls

namespace Architecture
open SHITalgebra

-- 篡改最终过程时，即使目标和清理数都对得上，读取已死的源也不能通过。
private def acceptsOps (ops : List Accord.Op) (modes : List Passing := []) : Bool :=
  let main : Accord.Procedure := {
    name := "main",arity := 0,widths := [],modes := [],output := none,warnings := #[]
    code := .seq (.block ([.push 0,.mem (.create 0 0 0) "heap"] ++ ops ++
      [.push 0,.ret,.mem (.free 0) "heap"])) (.exit .returned)}
  -- 测试交接槽号。为接收两个结果的调用提供相同类型的返回列，
  -- 避免误把布局不一致当成交接槽号错误。
  let packed : Code := .seq (.block [.port (.create 0 0 0),.push 1,.set 1,
    .vacant 2 1,.gather [(1,.bool),(2,.ownedI32)],.push 0,.ret,.port (.free 2),.port (.free 0)]) (.exit .returned)
  let f : Accord.Procedure := {(default : Accord.Procedure) with
    name := "f", arity := modes.length, modes
    code := if ops.any (fun op => op matches .invoke _ _ _ (some _) _) then packed else .seq (.block [.push 0,.ret]) (.exit .returned)}
  (checkProcedures #[main,f]).toOption.isSome

private def discarded : List Accord.Op := [.push 1,.fresh 1 1 "old",.mem (.free 1) "old"]

#guard acceptsOps (discarded ++ [.push 2,.fresh 2 1 "new",.mem (.free 2) "new"])
#guard acceptsOps discarded
#guard !acceptsOps (discarded ++ [.duplicate 1 2 1 "old" "new",.mem (.free 2) "new"])
#guard ([Passing.shared,.owned,.taken]).all fun mode =>
  !acceptsOps (discarded ++ [.invoke {text := "f",line := 1,col := 1} [(mode,1)] none none [],.drop]) [mode]

-- 如果只做 zip，就可能丢掉尾部的资源列，错误地通过空投影。
private def receive (slots : List Nat) : Accord.Op :=
  .invoke {text := "f",line := 1,col := 1} [] none (some [(1,.bool),(2,.ownedI32)]) slots
#guard acceptsOps [receive [1],.mem (.free 2) "result"]
#guard !acceptsOps [receive []]
#guard !acceptsOps [receive [1,2],.mem (.free 2) "result"]
#guard !acceptsOps [.fresh 1 1 "root",.openCell 1 [(2,.ownedI32)] [],.mem (.free 1) "root"]

-- 循环首轮与回边不重复收取循环节点本身的预算。
private def countdown : Code :=
  .loop [.get 1] (.seq (.block [.get 1,.push 1,.binary default .sub ⟨0,10⟩,.set 1]) (.exit .again))

private def countdownOk (fuel : Nat) : Bool :=
  let f : Run.Frame := {exec := {fuel,events := none}, vars := Std.HashMap.ofList [(1,.scalar 1)]}
  match Run.executeCode #[] 1 countdown f with
  | .ok done => done.exit.isNone && done.exec.fuel == 0
  | .error _ => false

#guard countdownOk 12 && !countdownOk 11

-- 擦掉计算值，但保留跳转目标。
example (x y : Int) (ops : List Accord.Op) :
    (Control.block (.push x :: ops)).project = (Control.block (.push y :: ops)).project := rfl

example : (Control.exit .again : Code).project ≠ (Control.exit .stop : Code).project := by
  simp [Control.project]

-- 独立核对现有顺序子集的资源计划。这里比较的是操作数和控制路径，
-- 不把标签、值栈或分支条件当作 E 的输出，也不把这个判据用于复用整份程序。
deriving instance BEq for Owner.Instr

private def columns (fields : List (Nat × Ty)) := (fields.filter (·.2.resource)).map Prod.fst

private def arrivals (ids slots : List Nat) (tail : List Owner.Instr) :=
  (ids.zip slots).foldr (fun (id,slot) acc => .create id slot 0 :: acc) tail

def raw (ops : List Accord.Op) : List Owner.Instr :=
  ops.foldr (fun op acc => match op with
    | .mem i _ | .port i => i :: acc
    | .acquire x slot _ | .vacant x slot | .fresh x slot _ => .create x slot 0 :: acc
    | .duplicate src x slot .. => .read src :: .create x slot 0 :: acc
    | .seal _ fields => fields.foldr (fun (id,ty) tail =>
        if ty.resource then .free id :: tail else tail) acc
    | .openCell _ fields slots => arrivals (columns fields) slots acc
    | .elements (.append _ id ty) _ => if ty.resource then .free id :: acc else acc
    | .elements (.take _ id ty slot) _ => if ty.resource then .create id slot 0 :: acc else acc
    | .invoke _ args target outputs slots =>
      let ids := target.toList ++ columns (outputs.getD [])
      args.foldr (fun (mode,x) tail => match mode with
      | .shared => .read x :: tail
      | .owned => .write x 0 :: tail
      | .taken => .free x :: tail
      | _ => tail) (arrivals ids slots acc)
    | _ => acc) []

def agrees : Code → Projection → Bool
  | .block ops, .block plan => raw ops == plan
  | .seq a b, .seq l r
  | .branch a b, .branch l r => agrees a l && agrees b r
  | .loop t a, .loop u b => raw t == u && agrees a b
  | .exit a, .exit b => a == b
  | _, _ => false

-- 只取本组无辅助函数的 main。任一输入未通过检查都不能让错配测试误过。
def checkedMain (src : String) : Option (Code × Projection) := do
  let [p] := (← (checkSource src).toOption).toList | none
  let plan ← Projection.plan? p.code.project
  return (p.code,plan)

def comparePlan (src other : String) : Option Bool := do
  let (code,plan) ← checkedMain src
  let (otherCode,otherPlan) ← checkedMain other
  guard (agrees code plan && agrees otherCode otherPlan)
  return agrees code otherPlan

#guard comparePlan Bindings.updated Bindings.updated == some true
#guard comparePlan Bindings.exchanged Bindings.exchanged == some true
#guard comparePlan Bindings.updated Bindings.exchanged == some false

def changed := mainFn "let a = heap.new(7); let b = a; b.write(41); b.read()"
#guard comparePlan moved changed == some true
#guard result moved == some 42 && result changed == some 41
#guard rejects (mainFn "let a = heap.new(7); let b = a; b.write(42); a.read()") "MOVED"

-- 两个目标均存活，单独检查两份程序都合法。换错写入对象仍须被发现。
def two (target : String) := mainFn
  s!"let a = heap.new(1); let b = heap.new(2); {target}.write(42); a.read()"
#guard comparePlan (two "a") (two "b") == some false
#guard result (two "a") == some 42 && result (two "b") == some 1

-- 此出口要释放 a，继续执行则先移交给 b。只篡改提前返回一支的清理。
def splitExit (cond : String) := mainFn
  ("let a = heap.new(7); if " ++ cond ++ " { return a.read(); } let b = a; b.read()")

def checkExit : Option Bool := do
  let (code,plan) ← checkedMain (splitExit "false")
  guard (agrees code plan)
  let .seq pre (.seq decl (.seq (.seq test (.branch (.seq read
    (.seq (.block [.free x,.free y]) (.exit .returned))) no)) rest)) := plan | none
  guard (x != y)
  let rejectsPlan := fun ops =>
    let altered : Projection := .seq pre (.seq decl (.seq (.seq test (.branch
      (.seq read (.seq (.block ops) (.exit .returned))) no)) rest))
    !agrees code altered && !Projection.check altered
  return rejectsPlan [.free y] && rejectsPlan [.free x,.free x,.free y] &&
    rejectsPlan [.free y,.free x]

#guard comparePlan (ControlFlow.jump "break;") (ControlFlow.jump "continue;") == some false
#guard comparePlan (ControlFlow.churn 2) (ControlFlow.churn 3) == some true
#guard !Projection.check (.exit .again)
#guard !Projection.check (.seq (.block [.create 0 0 0]) (.exit .returned))
#guard !Projection.check (.seq (.block [.create 0 0 0,.create 1 1 0,.create 2 1 0,
  .free 2,.free 1,.free 0]) (.exit .returned))

-- 不经过源码降级，单独核对目标检查。槽位复用和活对象数量相同都不能冒充原绑定。
def loopEdge (ops : List Owner.Instr) (dest : Exit) : Projection :=
  .seq (.block [.create 0 0 0,.create 1 1 0])
    (.seq (.loop [.read 1] (.seq (.block ops) (.exit dest)))
      (.seq (.block [.free 1,.free 0]) (.exit .returned)))

#guard Projection.check (loopEdge [.create 2 2 0,.free 1,.move 2 1] .again)
#guard !Projection.check (loopEdge [.move 1 2] .again)
#guard !Projection.check (loopEdge [.free 1,.create 2 1 0] .stop)
#guard !Projection.check (loopEdge [.create 2 2 0] .stop)
#guard !Projection.check (loopEdge [.free 1] .returned)
#guard !Projection.check (.seq (.loop [.create 0 0 0] (.exit .stop)) (.exit .returned))

#guard checkExit == some true
#guard (checkedMain early).map (fun (code,plan) => agrees code plan) == some true
#guard comparePlan (splitExit "true") (splitExit "false") == some true
#guard (runSource (splitExit "true") true).toOption ==
  some ⟨7,#["C heap","C a = 7","R a = 7","F a","F heap"]⟩
#guard (runSource (splitExit "false") true).toOption ==
  some ⟨7,#["C heap","C a = 7","Move a -> b","R b = 7","F b","F heap"]⟩

-- 同一份后段只在未返回的路径上生效。用源码检查和投影检查区分
-- 已拒绝、可接续、通过检查但超出本定理范围三种结果。
def routedMain (src : String) : Option Bool := do
  let (code,_) ← checkedMain src
  return code.project.routesReturns

#guard routedMain (splitExit "true") == some true
#guard routedMain (splitExit "false") == some true
#guard routedMain (ControlFlow.joined "true") == some false
#guard routedMain (ControlFlow.churn 2) == some false

def nestedExit (outer inner : String) := mainFn
  ("let a = heap.new(7); if " ++ outer ++ " { if " ++ inner ++
   " { return a.read(); } a.write(10); } else { a.write(20); } add(a.read(), 1)")
#guard routedMain (nestedExit "true" "true") == some true
#guard result (nestedExit "true" "true") == some 7
#guard result (nestedExit "true" "false") == some 11
#guard result (nestedExit "false" "true") == some 21

def earlyProjection (cleanup after : List Owner.Instr) : Projection :=
  .seq (.block [.create 0 0 0,.create 1 1 0])
    (.seq (.branch (.seq (.block cleanup) (.exit .returned)) (.block []))
      (.seq (.block after) (.exit .returned)))

def releaseBoth : List Owner.Instr := [.free 1,.free 0]
#guard (earlyProjection releaseBoth (.read 1 :: releaseBoth)).strict?.isNone
#guard (earlyProjection releaseBoth (.read 1 :: releaseBoth)).routesReturns
#guard (Projection.strict? (.seq (.block []) (.exit .returned))).isSome
#guard !(earlyProjection [.free 1] releaseBoth).routesReturns
#guard !(earlyProjection [.free 0,.free 1] releaseBoth).routesReturns
#guard !(earlyProjection releaseBoth (releaseBoth ++ [.read 1])).routesReturns

-- 每层有两条能继续执行的路径，若显式展开后段，末块会出现 2^32 次。
def manyExits : Nat → Projection
  | 0 => .seq (.block releaseBoth) (.exit .returned)
  | n+1 => .seq (.branch (.branch (.seq (.block releaseBoth) (.exit .returned))
      (.block [.read 1])) (.block [.write 1 0])) (manyExits n)

#guard Projection.routesReturns (.seq (.block [.create 0 0 0,.create 1 1 0]) (manyExits 32))

namespace LoopRoutes
open Projection

def test : List Owner.Instr := [.read 1,.write 1 7]
def finish : Projection := .seq (.block releaseBoth) (.exit .returned)
def wrap (body : Projection) : Projection :=
  .seq (.block [.create 0 0 0,.create 1 1 0]) (.seq (.loop test body) finish)
def exits : Projection :=
  .branch (.exit .again) (.branch (.exit .stop) finish)

#guard (wrap exits).routesExits
#guard !(wrap exits).strict?.isSome
#guard !(Projection.routesExits (.exit .stop))
#guard !(Projection.routesExits (.exit .again))
#guard !(wrap exits).routesReturns
#guard (wrap (.seq (.loop test (.exit .stop)) exits)).routesExits
#guard (loopEdge [.read 1] .again).routesExits
#guard (loopEdge [.write 1 1] .stop).routesExits
#guard !(loopEdge [.free 1] .again).routesExits
#guard !(loopEdge [.free 1] .stop).routesExits
#guard !(loopEdge [.free 1] .returned).routesExits
-- 活名字恢复但槽位不同。仍可分段检查，不能套用精确帧定理。
#guard !(loopEdge [.create 2 2 0,.free 1,.move 2 1] .again).routesExits
#guard !(loopEdge [.create 2 2 0,.free 1,.move 2 1] .stop).routesExits
#guard !(wrap (.block [.create 2 2 0,.free 1,.move 2 1])).routesExits

-- continue 再次执行条件，break 不重测。内层 break 允许外层继续。
example : Path (.loop test exits) (test ++ test) none :=
  .again (.inr rfl) (.left .exit) (.stop (.right (.left .exit)))
example : Path (.loop test (.seq (.loop test (.exit .stop)) (.exit .again)))
    ((test ++ test) ++ test) none :=
  .again (.inr rfl) (.next (.stop .exit) .exit) .done

example : Path (.loop test (.block [.read 1])) ((test ++ [.read 1]) ++ test) none :=
  .again (.inl rfl) .block .done

-- 只有 break 的循环不可能执行第二次条件。
example (p : Path (.loop test (.exit .stop)) xs d) : xs = test ∧ d = none := by
  cases p with
  | done => exact ⟨rfl,rfl⟩
  | stop h => cases h; exact ⟨rfl,rfl⟩
  | ret h => cases h
  | again dest h _ => cases h; simp at dest

-- 从循环中 return 直接交回，跳过循环后的第二份清理。
example : Path (wrap exits) ([.create 0 0 0,.create 1 1 0] ++ (test ++ releaseBoth))
    (some .returned) :=
  .next .block (.skip (.ret (.right (.right (.next .block .exit)))))

end LoopRoutes

namespace SlotReplay
open Projection

-- 第二轮尝试使用的槽 2 仍归名字 1，必须另选空槽。
def roundOps (s : Nat) : List Owner.Instr := [.create 2 s 7,.free 1,.move 2 1]
def traceOps (s : Nat) : List Owner.Instr :=
  [.create 0 0 0,.create 1 1 0] ++
    ((([.read 1] ++ roundOps 2) ++ (([.read 1] ++ roundOps s) ++ [.read 1])) ++ releaseBoth)

def twice := loopEdge (roundOps 2) .again
#guard twice.check
#guard !twice.routesExits
example : Path twice (traceOps 2) (some .returned) :=
  .next .block (.next (.again (.inr rfl) (.next .block .exit)
    (.again (.inr rfl) (.next .block .exit) .done)) (.next .block .exit))

#guard (Owner.run (traceOps 2)).isNone
#guard (Replay.run {} (traceOps 2)).map Prod.snd == some (traceOps 3)
#guard (Replay.run {} (traceOps 3)).map Prod.snd == some (traceOps 3)
#guard (Owner.run (traceOps 3)).isSome
#guard (Replay.run {} [.create 1 1 0,.move 1 2,.read 1]).isNone
#guard (Replay.run {} [.create 1 1 0,.create 1 1 1]).isNone
#guard (Replay.run {} [.create 1 1 0,.free 1,.create 2 1 1,.read 1]).isNone

end SlotReplay

namespace FreshSlots
open Run

-- 调用者仍持有槽 1 和 3，当前帧只看得到默认堆。槽 2 已被释放过。
def gap : Frame :=
  {exec := {remaining := some 1, fuel := 10, events := none}
   stack := [.scalar 42]
   env := put Owner.empty 0 (some 0)
   heap := {data := fun s => if s < 4 && s != 2 then some (s + 10) else none
            epoch := put (fun _ => 0) 2 5}
   width := 4
   changes := 127}

def runOne (op : Accord.Op) (input := gap) := executeCode #[] 0 (.block [op]) input

#guard freeSlot gap == 2
#guard freeSlot {gap with heap.data := put gap.heap.data 2 (some 1)} == 4
#guard (runOne (.fresh 7 1 "new")).toOption.any fun out =>
  out.env 7 == some 2 && out.env 0 == some 0 && out.heap.data 2 == some 42 &&
  out.heap.data 1 == some 11 && out.heap.data 3 == some 13 && out.heap.epoch 2 == 5 &&
  out.exec.remaining == some 0 && out.width == 8 && out.changes == 0
#guard (runOne (.mem (.create 7 1 0) "fixed")).toOption.isNone
#guard (runOne (.mem (.create 7 3 0) "fixed")).toOption.isNone
#guard (runOne (.mem (.create 7 2 0) "fixed")).toOption.isSome
#guard (runOne (.fresh 7 1 "new") {gap with vacant := [7]}).toOption.isNone
#guard match runOne (.fresh 7 1 "new") {gap with exec.remaining := some 0} with
  | .error msg => msg == "OOM: new 分配失败"
  | .ok _ => false

end FreshSlots

namespace MemorySteps
open Run

-- 从同一份跨帧空槽样例出发，移动到宽度以外的名字，然后读写、释放、复用。
def active : List Accord.Op := [.fresh 7 1 "a",.mem (.move 7 12) "a -> b",
  .push 9,.mem (.write 12 0) "b",.mem (.read 12) "b",.mem (.free 12) "b"]

def runOps (ops : List Accord.Op) (changes := 0) :=
  (executeCode #[] 0 (.block ops) {FreshSlots.gap with
    changes, exec.fuel := 30}).toOption

def released (changes : Nat) := (runOps active changes).any fun out =>
  out.env 7 == none && out.env 12 == none && out.width == 13 &&
  out.heap.data 2 == none && out.heap.epoch 2 == 6 && out.heap.acc == 9 && out.released.contains 2 &&
  out.heap.data 1 == some 11 && out.heap.data 3 == some 13 &&
  out.exec.remaining == some 1 && (out.stack matches [.scalar 9])

-- 分别在 C、Move、W、R、F 触发快照。
#guard [127,126,125,124,123].all released
#guard (runOps (active ++ [.fresh 8 1 "c"])).any fun out =>
  out.env 8 == some 2 && out.heap.data 2 == some 9 && out.heap.epoch 2 == 6
#guard (runOps (active ++ [.fresh 8 1 "c",.mem (.read 12) "b"])).isNone
#guard (runOps (active ++ [.mem (.free 12) "b"])).isNone
#guard (runOps (active.take 2 ++ [.mem (.read 7) "a"])).isNone

-- 替换为未激活位置后，投影仍可读，执行必须拒绝读写。
def ghost : List Accord.Op := [.vacant 7 1,.mem (.move 7 12) "a -> b"]
def readB : Accord.Op := .mem (.read 12) "b"
def live : List Accord.Op := [.fresh 7 1 "a",.mem (.move 7 12) "a -> b"]
def probe (ops : List Accord.Op) : Projection :=
  .seq (.block [.create 0 0 0]) (.seq (.block ((ops ++ [readB]).flatMap Accord.Op.effects))
    (.seq (.block [.free 12,.free 0]) (.exit .returned)))

example : probe live = probe ghost := rfl
#guard (probe ghost).check
#guard (runOps (live ++ [readB])).any fun out => out.heap.acc == 42
#guard (runOps (ghost ++ [readB])).isNone
#guard (runOps (ghost ++ [.mem (.write 12 0) "b"])).isNone
#guard (runOps (ghost ++ [.vacant 12 2])).isNone
#guard (runOps (ghost ++ [.mem (.free 12) "b"])).any fun out =>
  out.vacant.isEmpty && out.heap.epoch 2 == 5 && out.released.isEmpty && out.exec.remaining == some 1 &&
  out.width == 4 && out.changes == 0

end MemorySteps

namespace SharedCalls
open Run

-- 构造两个名字指向同一槽的调用入口，防止只比较实参名字。
def source (right : Nat) : Frame :=
  {FreshSlots.gap with env := put (put FreshSlots.gap.env 5 (some 1)) 6 (some right)
                       width := 7, changes := 126}

def invokePair (a b : Passing) (right := 1) :=
  enter (source right) [(a,5),(b,6)] true

def collision (a b : Passing) : Bool :=
  match invokePair a b with
  | .error msg => msg == "ALIAS: 独占实参槽重叠"
  | .ok _ => false

#guard collision .owned .shared
#guard collision .shared .owned
#guard collision .taken .shared
#guard collision .shared .taken
#guard collision .owned .taken
#guard (invokePair .owned .taken 3).toOption.isSome
#guard (invokePair .shared .shared).toOption.any fun (_,child) =>
  child.env 1 == some 1 && child.env 2 == some 1

-- 第二次读取触发快照。把名字换成两个不同的实参时，第二个值也应随之改变。
def reads (x y : Nat) (expect : Nat) : Bool := Id.run do
  let .ok (_,child) := enter (source 3) [(.shared,x),(.shared,y)] true | return false
  let .ok out := executeCode #[] 1 (.block [.mem (.read 1) "left",.mem (.read 2) "right"]) child
    | return false
  return match out.stack with
  | [.scalar right,.scalar left] =>
    left == 11 && right == decode expect && out.changes == 0 &&
      out.heap.data 1 == some 11 && out.heap.data 3 == some 13 && out.heap.epoch 2 == 5
  | _ => false

#guard reads 5 5 11
#guard reads 5 6 13

-- 跨过另一个实参再借同一槽，随后转借给内层。两次返回都不能吞掉原绑定。
private def nested : Check Frame := do
  let args := [(Passing.shared,5),(.shared,6),(.shared,5)]
  let (caller,child) ← enter {source 3 with stack := []} args true
  let again := [(Passing.shared,3),(.shared,1),(.shared,2)]
  let (paused,inner) ← enter child again true
  let out ← executeCode #[] 1 (.block [.mem (.read 1) "a",.mem (.read 2) "b",.mem (.read 3) "c"]) inner
  let [.scalar 13,.scalar 11,.scalar 11] := out.stack | throw "读取错位"
  let back ← leave paused {out with stack := [], exit := some .returned, result := some (.scalar 42)}
    again none none none
  let [v] := back.stack | throw "内层归还错位"
  leave caller {back with stack := [], exit := some .returned, result := some v} args none none none

#guard nested.toOption.any fun out =>
  out.env 5 == some 1 && out.env 6 == some 3 && (out.stack matches [.scalar 42])
#guard match enter (source 3) [(.shared,5),(.shared,6),(.taken,5)] true with
  | .error e => e == "ALIAS: 独占实参槽重叠"
  | _ => false

end SharedCalls

namespace CallReturns
open Run

def parent : Frame := {SharedCalls.source 3 with stack := []}
def child : Frame :=
  {pairFrame parent 1 1 with result := some (.scalar 42), exit := some .returned, changes := 127}

def back (b : Frame) := leave parent b [(.shared,5),(.shared,5)] none none none
def fails (r : Check Frame) (msg : String) : Bool :=
  match r with
  | .error e => e == msg
  | _ => false

#guard (back child).toOption.any fun out =>
  out.env 5 == some 1 && out.env 6 == some 3 && out.changes == 0 &&
    out.heap.data 3 == some 13 && (out.stack matches [.scalar 42])
#guard fails (back {child with env := put child.env 1 (some 3)}) "RESOURCE: 共享实参被替换"
#guard fails (back {child with vacant := [1]}) "RESOURCE: 共享实参失效"
#guard fails (back {child with heap.data := put child.heap.data 3 (some 15)})
  "RESOURCE: 调用改动了未移交的对象"
-- 只篡改参考世代、没有对应操作的帧不满足对照关系。
example : ¬ Return.Records parent {child with heap.epoch := put child.heap.epoch 3 1} := by
  intro h
  have clash := (h.kept 3).mp (by change 3 ∉ ({} : Std.HashSet Nat); simp)
  exact absurd clash (by decide)

-- 模拟越权操作。槽 3 对正常子帧不可见，临时暴露给名字 4 再藏回。
-- F 触发快照，C 在原槽写回原值，既不能靠值也不能靠绑定辨认。
def rebuild (f : Frame) (x s n : Nat) : Check Frame := do
  let g ← memory f (.free x) "old"
  memory {g with stack := [.scalar (decode n)]} (.create x s 0) "new"

#guard (rebuild {child with env := put child.env 4 (some 3)} 4 3 13).toOption.any fun b =>
  b.heap.data 3 == parent.heap.data 3 && b.heap.epoch 3 == 1 && b.released.contains 3 &&
    fails (back {b with env := child.env}) "RESOURCE: 调用改动了未移交的对象" &&
    -- 抹掉参考世代差异后仍须拒绝，防止退回仅靠世代的旧判据。
    fails (back {b with env := child.env, heap.epoch := parent.heap.epoch})
      "RESOURCE: 调用改动了未移交的对象"

-- 内层拿到独占端口，可以替换槽 1。外层只借读，不能把内层的替换藏起来。
def nested : Check Frame := do
  let (_,outer) ← enter parent [(.shared,5)] true
  let (caller,inner) ← enter outer [(.owned,1)] true
  let b ← rebuild inner 1 1 11
  let resumed ← leave caller {b with exit := some .returned, result := some (.scalar 0)}
    [(.owned,1)] none none none
  return {resumed with exit := some .returned, result := some (.scalar 42), stack := []}

#guard nested.toOption.any fun b =>
  b.heap.data 1 == parent.heap.data 1 && b.released.contains 1 &&
    fails (leave parent b [(.shared,5)] none none none) "RESOURCE: 调用改动了未移交的对象"

-- 前一次替换不影响下一次借读，归还时仍要保留外层记录。
def reread : Check Frame := do
  let a ← nested
  let (caller,b) ← enter a [(.shared,1),(.shared,1)] true
  leave caller {b with exit := some .returned, result := some (.scalar 0)}
    [(.shared,1),(.shared,1)] none none none

#guard reread.toOption.any fun out => out.released.contains 1 && out.heap.data 1 == some 11

-- 移入 Owned 再取出，同样会腾空并复用槽 1。
#guard (executeCode #[] 1 (.block [.seal 2 [(1,.ownedI32)],.openCell 2 [(1,.ownedI32)] [1]])
    (pairFrame parent 1 3)).toOption.any fun b =>
  b.env 1 == some 1 && b.heap.data 1 == some 11 && b.released.contains 1 &&
    !b.released.contains 3 && fails (leave parent {b with
      result := some (.scalar 42), exit := some .returned} [(.shared,5),(.shared,6)] none none none)
      "RESOURCE: 调用改动了未移交的对象"

def withNew : Frame := {child with heap.data := put child.heap.data 2 (some 21)}
#guard fails (back withNew) "LEAK: 调用结果未接管"
#guard fails (resume parent withNew
  {parent with env := put (put parent.env 5 (some 2)) 6 (some 2)} [0,1,2] [1,3])
  "ALIAS: 重复归还同一对象"

def writeBack : Frame := {withNew with
  env := put (put Owner.empty 0 (some 0)) 1 (some 2)
  heap.data := put withNew.heap.data 1 none
  heap.epoch := put withNew.heap.epoch 1 1
  released := withNew.released.insert 1}

#guard (leave parent writeBack [(.owned,5)] none none none).toOption.any fun out =>
  out.env 5 == some 2 && out.heap.data 1 == none && out.heap.epoch 1 == 1 &&
    out.heap.data 2 == some 21 && out.env 6 == some 3 && out.released.contains 1

-- 远处的未激活列不会扩宽帧。若被调者写入对象，归还前必须覆盖新名字。
private def activate (id : Nat) :=
  leave {parent with vacant := [id]} {withNew with env := writeBack.env}
    [(.owned,id)] none none none
#guard [7,8,32].all fun i => (activate i).toOption.any fun out =>
  out.env i == some 2 && out.width == i+1 && out.vacant.isEmpty &&
  out.heap.data 2 == some 21 && out.env 5 == some 1
#guard fails (leave {parent with vacant := [32]} {withNew with env := writeBack.env}
  [(.shared,32)] none none none) "RESOURCE: 共享实参被替换"

def field (b : Frame) := leave parent {b with bundle := some [(1,.ownedI32)]}
  [] none none (some [(8,.ownedI32)])
#guard (field {withNew with env := writeBack.env}).toOption.any fun out =>
  out.env 8 == some 2 && out.width == 9 && out.vacant.isEmpty
#guard (field {child with env := put Owner.empty 0 (some 0),vacant := [1]}).toOption.any fun out =>
  out.env 8 == none && out.vacant == [8] && out.heap.data 2 == none
#guard fails (field {child with env := put Owner.empty 0 (some 0)}) "RESOURCE: 返回字段缺少所有者"

-- 两个原槽直接换位。缺一个形参或给两者交回同一槽，都不能通过返回检查。
private def pairBack (b : Frame) := leave parent b [(.owned,5),(.owned,6)] none none none
private def swapped : Frame := {child with env := put child.env 1 (some 3)}
#guard (pairBack swapped).toOption.any fun out =>
  out.env 5 == some 3 && out.env 6 == some 1 && out.heap.data 3 == some 13 &&
    out.heap.data 1 == some 11 && out.released.isEmpty
#guard fails (pairBack {swapped with env := put swapped.env 2 none}) "BALANCE: 形参未归还"
#guard fails (pairBack child) "ALIAS: 重复归还同一对象"

-- 两个写回位置与复合结果共用一份接管集合。第一列未激活，第二列带走旧槽 1。
private def rotate : Frame := {withNew with
  env := put (put swapped.env 2 (some 2)) 4 (some 1)
  vacant := [3], bundle := some [(3,.ownedI32),(4,.ownedI32)]}
private def rotated (b : Frame) := leave parent b [(.owned,5),(.owned,6)] none none
  (some [(8,.ownedI32),(9,.ownedI32)])

#guard (rotated rotate).toOption.any fun out =>
  out.env 5 == some 3 && out.env 6 == some 2 && out.env 9 == some 1 &&
    out.env 8 == none && out.vacant == [8] && out.width == 10 && out.changes == 0
#guard fails (rotated {rotate with env := put rotate.env 4 (some 2)}) "ALIAS: 重复归还同一对象"
#guard fails (rotated {rotate with env := put rotate.env 4 none, vacant := [3,4]}) "LEAK: 调用结果未接管"

-- 缺失、空复合结果、资源载荷不同均需在接管前区分。
#guard fails (pairBack {swapped with bundle := some []}) "RESOURCE: 复合返回布局不一致"
#guard fails (leave parent child [] none none (some [])) "RESOURCE: 复合返回布局不一致"
#guard fails (rotated {rotate with bundle := some [(3,.ownedI32),(4,.cell .bool)]})
  "RESOURCE: 复合返回布局不一致"
#guard ResultPorts.compatible (some []) (some [])

end CallReturns

namespace LoanChecks
open Run

-- 1 和 2 为任务句柄，3 为输入。移动 1 后仍须等待它。
def base : Frame :=
  {exec := {fuel := 30, events := none}, stack := [.scalar 9], width := 4
   env := fun i => if i < 4 then some i else none
   heap := {data := fun i => if i < 4 then some (i+10) else none}}

def oneLeft : Check Frame := do
  let f ← launch base 1 (some 3)
  let f ← launch f 2 (some 3)
  let f ← memory f (.move 1 6) "a -> moved"
  waitTask f 2

def checkBusy : Bool := Id.run do
  let .ok f := oneLeft | return false
  let denied := fun i => CallReturns.fails (memory f i "audio") "TASK_BUSY: audio"
  let .ok g := waitTask f 6 | return false
  let .ok done := memory g (.write 3 0) "audio" | return false
  return f.pending == [(1,some 3)] && (memory f (.read 3) "audio").toOption.isSome &&
    denied (.write 3 0) && denied (.move 3 4) && denied (.free 3) &&
    (waitTask f 1).toOption.isNone && g.pending.isEmpty &&
    (waitTask g 6).toOption.isNone && done.heap.data 3 == some 9

#guard checkBusy
-- 句柄 2 已等待。句柄 6 仍借读输入 3，此时可清理 2，不能清理或覆盖 6。
#guard oneLeft.toOption.any fun f =>
  (memory f (.free 2) "joined").toOption.any (fun g =>
    g.heap.data 2 == none && g.pending == f.pending) &&
  (memory f (.write 2 0) "idle").toOption.any (fun g =>
    g.heap.data 2 == some 9 && g.pending == f.pending) &&
  CallReturns.fails (memory f (.free 6) "busy") "TASK: 任务尚未等待" &&
  CallReturns.fails (memory f (.write 6 0) "busy") "TASK: 任务尚未等待"

-- 只改参考世代的两种手造帧，都不可能由保持这条等待义务的步骤得到。
example (f : Frame) : ¬ PendingSpan 1 (some 3) f
    {f with heap.epoch := put f.heap.epoch 3 (f.heap.epoch 3 + 1)} := by
  intro span
  have bad := span.kept (s := 3) (.inr rfl)
  simp [put] at bad

example (f : Frame) : ¬ PendingSpan 1 (some 3) f
    {f with heap.epoch := put f.heap.epoch 1 (f.heap.epoch 1 + 1)} := by
  intro span
  have bad := span.kept (s := 1) (.inl rfl)
  simp [put] at bad

-- 由实际操作尝试同值重建，两端都必须在腾空前被拒绝。另查 Owned 路径。
#guard oneLeft.toOption.any fun f =>
  CallReturns.fails (CallReturns.rebuild f 3 3 13) "TASK_BUSY: old" &&
  CallReturns.fails (CallReturns.rebuild f 6 1 11) "TASK: 任务尚未等待" &&
  [3,6].all (fun x => CallReturns.fails (executeCode #[] 0 (.block [.seal 2 [(x,.ownedI32)]]) f)
    "TASK_BUSY: 不能移入仍被任务使用的对象") &&
  CallReturns.fails (launch f 6 none) "TASK: 重复启动" &&
  CallReturns.fails (waitTask {f with heap.data := put f.heap.data 3 none} 6)
    "TASK: 等待期间输入已经失效"

-- 最后一次等待后可以同槽同值重建。旧名、旧等待义务都不能复活。
def reuse : Check Frame := do
  let f ← oneLeft
  let f ← waitTask f 6
  let f ← CallReturns.rebuild f 6 1 11
  CallReturns.rebuild f 3 3 13

#guard reuse.toOption.any fun f =>
  f.heap.epoch 1 == 1 && f.heap.epoch 3 == 1 && f.pending.isEmpty &&
  CallReturns.fails (waitTask f 6) "TASK: 缺少等待义务" &&
  (launch f 6 (some 3)).toOption.any fun g =>
    (waitTask g 1).toOption.isNone && (waitTask g 6).toOption.any (·.pending.isEmpty)

end LoanChecks

end Architecture

namespace Integers

-- 以独立的 8 位边界和单次加减 256 作对照，不复用实现中的取模计算。
def allPairs (kind : IntKind) (lo : Int) : Bool := Id.run do
  let r := IntTarget.range {} kind
  let hi := lo + 255
  if r.lo != lo || r.hi != hi then return false
  for i in [:256] do
    for j in [:256] do
      let x := lo + i
      let y := lo + j
      let exact := x + y
      let wrapped := if exact < lo then exact + 256 else if exact > hi then exact - 256 else exact
      let overflow := wrapped != exact
      if r.add_overflow x y != ⟨wrapped,overflow⟩ ||
          r.wrapping_add x y != wrapped ||
          r.checked_add x y != (if overflow then none else some exact) ||
          r.saturating_add x y != max lo (min hi exact) then return false
  return true

#guard allPairs .i8 (-128)
#guard allPairs .u8 0

-- 显式类型、形参、返回值、字段、赋值和同一次运算都能约束字面量。
#guard rejects (mainFn "let a: u8 = 1; let r = as_overflow(i32, a); sub(r.value, a)") "TYPE"
#guard result ("struct P { x: u8 } impl Copy for P {} fn f = x: u8 -> u8 { add(x, 1) } " ++
  mainFn "let p = P(40); let a: u8 = 255; a = 1;
    let r = as_overflow(i32, add(p.x, f(a))); r.value") == some 42
#guard result ("fn f = x: i16 -> i16 { 42 } " ++
  mainFn "let r = as_overflow(i32, f(32767)); r.value") == some 42
#guard result (mainFn "let a: u8 = 0; let s = add_overflow(a, 1); s = add_overflow(255, 1);
  if s.overflow { return 42; } 0") == some 42
#guard result (mainFn "let a: u8 = 39; let x = add(add(1, 2), a);
  if 42 == x { return 42; } 0") == some 42
#guard rejects (mainFn "let x = 7; let y: u8 = x; 0") "需要 u8，实际为 i32"
#guard rejects (mainFn "let a: u8 = 7; let b: u16 = 1; let c = add(a, b); 0") "TYPE"
#guard rejects (mainFn "let a: u8 = 1; let b = a + 256; 0") "OVERFLOW"
#guard rejects (mainFn "let a: u8 = -1; 0") "OVERFLOW"
#guard rejects (mainFn "let a: u8 = 256; 0") "OVERFLOW"
#guard rejects (mainFn "let a: u64 = 18446744073709551616; 0") "OVERFLOW"
#guard rejects (mainFn "let a: u3 = 7; 0") "TYPE"
#guard rejects (mainFn "let x = 7 as u8; 0") "读到 'as'"
#guard rejects (mainFn "let c = as_overflow(u8, true); 0") "TYPE"
#guard rejects (mainFn "let c = as_overflow(u8, 7); c.value") "TYPE"
#guard rejects (mainFn "let c = as_overflow(i32, 7); c.nope") "FIELD"
#guard rejects (mainFn "let c = as_overflow(u8); 0") "ARITY"
#guard result (mainFn "let a: u8 = 7; let h = heap.new(a); if h.read() == 7 { return 42; } 0") == some 42
#guard rejects (mainFn "let a: u8 = 7; let h = heap.new(a); let n: i32 = 42; h.write(n); 0") "TYPE"
#guard rejects (mainFn "let x = add_overflow(true, false); 0") "TYPE"

-- 位宽与默认类型是目标参数，不能把 usize 和等宽无符号类型混用。
def targetResult (body : String) (target : IntTarget) :=
  (runSource (mainFn body) (target := target)).toOption.map (·.value)

def wide := "let x = 4294967296; let y = as_overflow(i32, x); y.value"
#guard targetResult wide {} == none
#guard targetResult wide {defaultInt := .i64} == some 0
#guard targetResult "let n: usize = 4294967296; 1" {wordSize := .bits32} == none
#guard targetResult "let n: usize = 4294967296; 1" {wordSize := .bits64} == some 1
#guard targetResult "let n: usize = 65535; 1" {wordSize := .bits16} == some 1
#guard rejects (mainFn "let n: usize = 7; let k: u64 = n; 0") "TYPE"

-- 转换报告源值是否可表示，在检查前没有用目标类型截断输入。
#guard (runSource (mainFn "let c = as_overflow(u8, 298); let d = as_overflow(i32, c.value);
  if c.overflow { if d.overflow { return 0; } return d.value; } 1") true).toOption ==
  some ⟨42,#[]⟩
#guard result (mainFn "let c = as_overflow(u8, -1);
  if c.overflow { if c.value == 255 { return 42; } } 0") == some 42
#guard result (mainFn "let x: u64 = 18446744073709551615;
  let y = as_overflow(i64, x); if y.overflow { if y.value == -1 { return 42; } } 0") == some 42
#guard result (mainFn "let x: u32 = 4294967295; let y = add_overflow(x, 1);
  if y.overflow { if y.value == 0 { return 42; } } 0") == some 42
#guard result (mainFn "let x: i8 = -128; let y = add_overflow(x, -1);
  if y.overflow { if y.value == 127 { return 42; } } 0") == some 42
#guard result (mainFn "let x: i8 = -128; if saturating_add(x, -1) == x {
  if wrapping_add(x, -1) == 127 { return 42; } } 0") == some 42
#guard result (mainFn "let x: u16 = 65535; if saturating_add(x, 1) == x {
  if wrapping_add(x, 1) == 0 { return 42; } } 0") == some 42
#guard result (mainFn "let x: i64 = -9223372036854775808;
  if wrapping_add(x, -1) == 9223372036854775807 { return 42; } 0") == some 42
#guard failsAtRun (mainFn "let a: u8 = 255; add(a, 1); 0") "OVERFLOW"
#guard failsAtRun (mainFn "let a: i8 = -128; div(a, -1); 0") "OVERFLOW"
#guard failsAtRun (mainFn "let a: u8 = 0; sub(a, 1); 0") "OVERFLOW"
#guard failsAtRun (mainFn "let a: u8 = 16; mul(a, a); 0") "OVERFLOW"
#guard failsAtRun (mainFn "let a: u8 = 7; mod(a, 0); 0") "DIV_ZERO"
#guard result (mainFn "if eq(lt(1, 2), true) { return mul(6, 7); } 0") == some 42
#guard result ("fn add = a: i32 -> b: i32 -> i32 { a - b } " ++ mainFn "add(43, 1)") == some 42
#guard (runSource (mainFn "let x = heap.new(39); let y = heap.new(3);
  let r = as_overflow(u8, add(x.read(), y.read())); let v = as_overflow(i32, r.value); v.value") true).toOption ==
  some ⟨42,#["C heap","C x = 39","C y = 3","R x = 39","R y = 3","F y","F x","F heap"]⟩
#guard diff "pub fn f = x: usize -> u8 { 0 }" "pub fn f = x: usize -> u16 { 0 }"
  == some ["f signature changed"]

end Integers

namespace Aggregates
open Calls

-- 每个真实对象只占一份堆配额。轨迹里未激活的变体不产生 C / F。
def runs (s : String) (limit : Nat) (value : Int) (frees : Nat) : Bool :=
  match runSource s true (heapLimit := some limit) with
  | .error _ => false
  | .ok r => r.value == value &&
      (r.events.filter (fun e => e.startsWith "F " && e != "F heap")).size == frees

private def activated := include_str "fixtures/return-activation.ac"
#guard runs activated 1 42 1
#guard runs (activated.replace "let p7 = 7;" "") 1 42 1
#guard runs (activated.replace "let p7 = 7;" "let p7 = 7; let p8 = 8;") 1 42 1

-- 同一操作分别隐式写回和显式交付。Err 带走旧对象，另一个位置接管新对象。
private def autoReturn := include_str "../examples/mut-result.ac"
private def explicitReturn := include_str "../examples/move-result.ac"

#guard [autoReturn,explicitReturn].all fun s =>
  runs s 2 42 2 && oom s 1 && runs (s.replace "renew(a, true)" "renew(a, false)") 1 14 1

-- 把当前值移进 Err 会留下未补齐的 mut 形参，即使另有同型局部也不能代替它。
#guard rejects (autoReturn.replace "return Err(old);" "return Err(x);") "BALANCE"
-- 按值移交的原绑定在解构前不可用。后面的同名 a 来自 Reply.current。
#guard rejects (explicitReturn.replace "let Reply(a, r) = reply;"
  "let before = a.read(); let Reply(a, r) = reply;") "MOVED"

-- 只有两个原始堆对象。分别验证提前 Err 和正常 Ok 都写回两个位置。
-- 隐式写回和显式返回包都检查两个现值与 Err 带走的旧值。
private def rotateResult := include_str "../examples/mut-swap-result.ac"
private def rotateReply := include_str "../examples/move-swap-result.ac"
#guard [rotateResult,rotateReply].all fun src =>
  runs src 3 7 3 && runs (src.replace "rotate(a, b, true)" "rotate(a, b, false)") 2 35 2
#guard rejects (rotateResult.replace "Err(old);" "Err(x);") "BALANCE"
#guard rejects (rotateReply.replace "Reply(x, y, r);" "Reply(x, x, r);") "MOVED"

private def swapArgs := include_str "../examples/mut-swap.ac"
#guard runs swapArgs 2 7 2
#guard runs (swapArgs.replace "swap(a, b, true)" "swap(a, b, false)") 2 35 2
#guard rejects (swapArgs.replace "swap(a, b, true)" "swap(a, a, true)") "ALIAS"
#guard rejects (swapArgs.replace "y = exchange(x, y);" "let old = replace(x, y); y = old;") "MOVED"
#guard rejects (swapArgs.replace "y = exchange(x, y);" "let old = replace(x, y); let y = old;") "BALANCE"

def pairs := "struct Pair { left: Owned(i32), right: Owned(i32) }
  fn sum = (x: ref Owned(i32), y: ref Owned(i32)) -> i32 { (x.read()) + (y.read()) }
  fn forward = p: Pair -> Pair { p }
  fn normalize = x: Owned(i32) -> Owned(i32) { x.write(42); x }
  fn left = p: Pair -> Owned(i32) { let Pair(x, _) = p; x } "
def pairRun (body : String) := pairs ++ mainFn
  ("let a = heap.new(17); let b = heap.new(25); let p = Pair(a, b); " ++ body)

#guard runs (pairRun "let q = p; sum(q.left, q.right)") 2 42 2
#guard runs (pairRun "sum(p.left, p.left)") 2 34 2
#guard runs (pairRun "let Pair(x, _) = p; x.read()") 2 17 2
#guard runs (pairRun "let Pair(x, y) = p; sum(x, y)") 2 42 2
#guard runs (pairRun "let q = clone(p); q.left.write(3); sum(p.left, q.left)") 4 20 4
#guard oom (pairRun "let q = clone(p); 0") 3
#guard runs (pairRun "p.left = heap.new(42); sum(p.left, p.right)") 3 67 3
#guard runs (pairRun "p.left = normalize(p.left); sum(p.left, p.right)") 2 67 2
#guard runs (pairRun "p = forward(p); sum(p.left, p.right)") 2 42 2
#guard runs (pairRun "let q = forward(p); let x = left(q); x.read()") 2 17 2
#guard rejects (pairs ++ mainFn "let a = heap.new(2); let p = Pair(a, a); 0") "MOVED"
#guard rejects (pairRun "a.read()") "MOVED"
#guard rejects (pairRun "let q = p; sum(p.left, q.right)") "MOVED"
#guard rejects (pairRun "let q = forward(p); p.left.read()") "MOVED"
#guard rejects (pairRun "let x = left(p); p.right.read()") "MOVED"
#guard rejects (pairRun "let Pair(x, _) = p; p.right.read()") "MOVED"
#guard rejects (pairRun "let Pair(x) = p; 0") "PATTERN"
#guard rejects (pairRun "let x = p.left; 0") "PARTIAL"
#guard rejects (pairRun "let x = normalize(p.left); 0") "PARTIAL"
#guard rejects (pairRun "p.right = normalize(p.left); 0") "PARTIAL"
#guard rejects (pairs ++ mainFn "let p = Pair(heap.new(7)); 0") "ARITY"
#guard rejects ("struct Outer { field: Pair } impl Copy for Outer {} " ++ pairs ++ mainFn "0") "COPY"
#guard runs (pairs ++ "struct Id { n: i32 } impl Copy for Id {} struct Project { id: Id, audio: Pair } " ++
  mainFn "let r = Project(Id(2), Pair(heap.new(1), heap.new(4)));
    r.audio.left = normalize(r.audio.left); add(r.id.n, r.audio.left.read())") 2 44 2

def outcomes := "enum Outcome { Ok(Owned(i32)), Err(Owned(i32)), Empty }
  fn take = x: Owned(i32) -> () { let y = x; () }
  fn choose = fail: Bool -> Outcome { if fail { return Err(heap.new(9)); } Ok(heap.new(42)) }
  fn relay = r: Outcome -> Outcome { r } "
def mixed := "match r { Ok(x) => take(x); Err(y) => { let n = y.read(); } Empty => {} } "
def readout := "match r { Ok(x) => { return x.read(); } Err(y) => { return y.read(); }
  Empty => { return 0; } }"
def outcome (s : String) := outcomes ++ mainFn s
#guard runs (outcome ("let r: Outcome = Empty; " ++ mixed ++ "42")) 0 42 0
#guard runs (outcome ("let r = choose(true); " ++ mixed ++ "42")) 1 42 1
#guard runs (outcome ("let r = choose(false); " ++ mixed ++ "42")) 1 42 1
#guard runs (outcome ("let r = choose(true); r = relay(r); " ++ readout)) 1 9 1
#guard runs (outcome ("let r = choose(false); match r { Ok(x) => { x.write(7); }
  Err(_) => {} Empty => {} } " ++ readout)) 1 7 1
#guard runs (outcome ("let r: Outcome = Empty; if true { r = Ok(heap.new(3)); } " ++ readout)) 1 3 1
#guard runs (outcome "let r: Outcome = Ok(heap.new(7)); r = Empty; let x = heap.new(8); x.read()") 1 8 2
#guard rejects (outcome ("let r = choose(true); " ++ mixed ++ readout)) "MOVED"
#guard rejects (outcome "let r: Outcome = Empty; match r { Empty => {} } 0") "MATCH"
#guard rejects (outcome "let r: Outcome = Empty; match r { Empty => {} Ok(_) => {} Ok(_) => {} } 0") "MATCH"
#guard rejects (outcome "let r: Outcome = Empty; match r { Empty => {} Ok(x) => { r = Empty; } Err(_) => {} } 0") "MATCH"
#guard rejects ("enum Bad { A(Bad), B } " ++ mainFn "0") "COPY"

-- 不允许按 Err 载荷的字段位置猜测失败写回。即使成功分支会补回字段也不行。
#guard rejects ("struct Failure { code: i32, audio: Owned(i32) }
  enum Update { Ok(Owned(i32)), Err(Failure) }
  fn change = (x: Owned(i32), fail: Bool) -> Update {
    if fail { return Err(Failure(9, x)); } x.write(42); Ok(x) } " ++
  pairRun "p.left = change(p.left, false).try!(); p.left.read()") "赋值不支持提前返回"
#guard rejects (include_str "../examples/invalid/missing-return-field.ac") "BALANCE"

def closures := "fn play = x: mut Owned(i32) -> k: i32 -> i32 { (x.read()) * k }
  fn step = x: mut Owned(i32) -> k: i32 -> i32 { x.write((x.read()) + k); x.read() }
  fn take = x: Owned(i32) -> k: i32 -> i32 { let y = x; (y.read()) * k }
  fn twice = f: (i32 -> i32) -> x: i32 -> i32 { f(f(x)) } "
def capture (body : String) := closures ++ mainFn ("let a = heap.new(7); " ++ body)
#guard runs (capture "let f = play(a); 0") 1 0 1
#guard runs (capture "let f = play(a); (f(2)) + (f(3))") 1 35 1
#guard runs (capture "let f = step(a); let g = f; twice(g, 2)") 1 18 1
#guard runs (capture "let f = take(a); if true { return f(2); } else { return f(3); }") 1 14 1
#guard rejects (capture "let f = play(a); a.read()") "CAPTURE_BUSY"
#guard rejects (capture "let f = play(a); let g = f; f(2)") "MOVED"
#guard rejects (capture "let f = take(a); let x = f(2); f(x)") "MOVED"
#guard rejects (capture "let f = take(a); twice(f, 2)") "MOVED"
#guard rejects (capture "let f = take(a); while false { f(2); } 0") "SCOPE"

def exposed := "pub fn relay = r: Outcome -> Outcome { r }"
#guard diff ("enum Outcome { Ok(Owned(i32)), Empty } " ++ exposed)
  ("enum Outcome { Ok(Owned(i32)), Empty, Missing } " ++ exposed) ==
    some ["relay record layout or Copy changed"]

#guard runs (pairs ++ "struct Id { n: i32 } impl Copy for Id {} struct R { id: Id, p: Pair }
    fn relay = r: R -> R { r } " ++ mainFn "let r = R(Id(3), Pair(heap.new(1), heap.new(2)));
    let s = relay(r); s.id.n") 2 3 2
#guard runs (outcome "let r: Outcome = Empty; let q = clone(r); 7") 0 7 0
#guard runs (outcome ("let r = choose(false); let q = clone(r);
    match q { Ok(x) => { x.write(7); } Err(_) => {} Empty => {} } " ++ readout)) 2 42 2
#guard runs (capture "let f = take(a); let b = f(2); let z = heap.new(3); let f = play(z); f(b)") 1 42 2
#guard runs (closures ++ "fn pick = f: (i32 -> i32) -> flag: Bool -> i32 {
    if flag { return f(2); } else { return f(3); } } " ++
    mainFn "let a = heap.new(7); let f = take(a); pick(f, false)") 1 21 1
#guard runs (closures ++ "fn loop = f: (i32 -> i32) -> x: i32 -> i32 {
    let i = 0; let y = x; while i < 2 { y = f(y); i = i + 1; } y } " ++
    mainFn "let a = heap.new(7); let f = step(a); loop(f, 2)") 1 18 1

#guard rejects ("struct Point { n: i32 } enum Maybe { Just(Point), None } " ++
  mainFn "let r: Maybe = Just(Point(1)); match r { Just(x) => { let y = x; } None => {} } let s = r; 42")
  "MOVED"
#guard rejects ("enum R { Ok(Owned(i32)), Err(i32) } fn change = (x: ref Owned(i32), fail: Bool) -> R {
    if fail { return Err(9); } Ok(heap.new(4)) } " ++
    mainFn "let x = heap.new(1); x = change(x, true).try!(); x.read()") "赋值不支持提前返回"

end Aggregates

def recursiveClosure := "fn plus = a: mut Owned(i32) -> x: i32 -> i32 { add(a.read(), x) }
fn run = f: (i32 -> i32) -> n: i32 -> i32 {
    if eq(n, 0) { return f(35); }
    run(f, sub(n, 1))
}
fn main = () -> i32 {
    let a = heap.new(7);
    let f = plus(a);
    run(f, 1)
}"
def twoEnvs := recursiveClosure.replace "run(f, 1)"
  "let x = run(f, 2); let b = heap.new(3); let g = plus(b); add(x, run(g, 1))"
#guard Aggregates.runs recursiveClosure 1 42 1
#guard Aggregates.runs twoEnvs 2 80 2
#guard (checkSource twoEnvs).toOption.map (·.size) == some 4
#guard rejects (recursiveClosure.replace "run(f, sub(n, 1))"
  "let y = f(1); run(f, sub(n, 1))" |>.replace "add(a.read(), x)" "let m = a; add(m.read(), x)" |>.replace "a: mut Owned" "a: Owned") "MOVED"

namespace Staging

def generic := "import std.lang.contract; interface Score { fn score: mut Self -> i32; }
impl Score for Owned(i32) {
    fn score = x: mut Owned(i32) -> i32 { x.write(add(x.read(), 1)); x.read() }
}
pub fn twice = x: mut T -> i32 restrict!(Score, T) {
    let a = score(x);
    let b = score(x);
    add(a, b)
}
fn main = () -> i32 { let v = heap.new(20); twice(v) }"
def hkt := "import std.lang.contract; struct Pair { left: i32, right: i32 } impl Copy for Pair {}
fn Both = A: Type -> Type { Pair }
fn Left = A: Type -> Type { Pair }
interface Map { fn mapped: (i32 -> i32) -> Self(i32) -> Self(i32); }
impl Map for Both {
    fn mapped = f: (i32 -> i32) -> p: Pair -> Pair { Pair(f(p.left), f(p.right)) }
}
impl Map for Left {
    fn mapped = f: (i32 -> i32) -> p: Pair -> Pair { Pair(f(p.left), p.right) }
}
fn double_all = F: (Type -> Type) -> f: (i32 -> i32) -> p: F(i32) -> F(i32) restrict!(Map, F) {
    mapped(f, p)
}
fn twice = x: i32 -> i32 { mul(2, x) }
fn main = () -> i32 {
    let p = Pair(3, 4);
    let a = double_all(Both, twice, p);
    let b = double_all(Left, twice, p);
    add(mul(10, a.right), b.right)
}"
def layout := "fn bump = n: i32 -> i32 {
    let x = heap.new(n);
    add(x.read(), 1)
}
fn make_array = n: i32 -> Type { Array(i32, n) }
fn process = n: i32 -> x: i32 -> i32 {
    let A = make_array(n);
    add(array_len(A), x)
}
pub fn compute = x: i32 -> i32 {
    let n = bump(31);
    process(n, x)
}
fn main = () -> i32 { compute(10) }"
def mixed := layout.replace "process(n, x)" "process(n, bump(x))" |>.replace "compute(10)" "compute(9)"

def denied (src msg : String) (limits : Stage.Limits) : Bool :=
  match checkSource src (limits := limits) with
  | .error err => err.contains msg
  | .ok _ => false

def contract (src : String) := (Api.snapshot src).toOption.bind (·.exports.head?)

#guard Aggregates.runs generic 1 43 1
#guard (contract generic).map (·.groups) == some [["writeback Owned(i32)"]]
#guard (contract generic).map (·.requirements) == some ["Score Owned(i32)"]
#guard result (generic.replace " restrict!(Score, T)" "") == some 43
def shared := generic.replace "x.write(add(x.read(), 1)); " "" |>.replace "new(20)" "new(21)" |>.replace ": mut " ": ref "
#guard Aggregates.runs shared 1 42 1
#guard (contract shared).map (·.groups) == some [["shared Owned(i32)"]]
#guard rejects ("import std.lang.contract; interface Score { fn score: Self -> i32; }
impl Score for Owned(i32) {
    fn score = x: Owned(i32) -> i32 { let y = x; y.read() }
}
pub fn twice = x: T -> i32 restrict!(Score, T) {
    let a = score(x);
    let b = score(x);
    add(a, b)
}
fn main = () -> i32 { let v = heap.new(20); twice(v) }") "MOVED"
#guard rejects (generic.replace "Self -> i32" "Self -> Bool") "INTERFACE"
#guard rejects (generic.replace "twice(v)" "twice(21)") "INTERFACE"
#guard rejects (generic.replace "twice(v)" "0") "API"
#guard result ("import std.lang.contract; fn provide = () -> Decl {
    quote { impl Score for i32 { fn score = x: i32 -> i32 { x } } }
}
interface Score { fn score: Self -> i32; }
provide!();
fn sum_twice = x: T -> i32 restrict!(Score, T) {
    let a = score(x);
    let b = score(x);
    add(a, b)
}
fn main = () -> i32 { sum_twice(21) }") == some 42
#guard result ("fn id = T: Type -> x: T -> T { x } " ++ mainFn "id(i32, 42)") == some 42

-- 静态形参可省略。显式声明仍须传类型，推导不会把实参升级为静态值。
#guard result ("fn id = x: T -> T { x } " ++ mainFn "let x = id(true); if x {return id(42);} 0") == some 42
#guard rejects ("fn id = T: Type -> x: T -> T { x } " ++ mainFn "id(42)") "ARITY"
#guard rejects ("fn id = x: Typo -> Typo { x } " ++ mainFn "id(42)") "TYPE"
#guard result ("import std.core.result; fn pass = x: Result(T, E) -> Result(T, E) { x } " ++ mainFn
  "let a: Result(i32, Bool) = Ok(42); let b = pass(a);
   match b { Ok(n) => {return n;} Err(_) => {return 0;} }") == some 42
#guard result ("import std.core.option; fn pass = x: Option(Owned(T)) -> Option(Owned(T)) { x } " ++ mainFn
  "let a = heap.new(42); let p = Option.Some(a); let r = pass(p);
   match r { Some(u) => {return u.read();} None => {return 0;} }") == some 42
#guard rejects ("import std.core.option; fn pair = a: Option(T) -> b: Option(T) -> i32 { 42 } " ++ mainFn
  "let a = Option.Some(1); let b = Option.Some(true); pair(a, b)") "实参类型不一致"
#guard result ("struct Wrap(T) { value: T } fn id = x: T -> T { x } " ++ mainFn
  "let w = Wrap(42); let Wrap(x) = w; id(x)") == some 42

-- 类型计算只在确有调用时选择候选。运行时只留下正常移交。
def typeFlow := include_str "../examples/type-flow.ac"
#guard Aggregates.runs typeFlow 1 42 1
#guard rejects (include_str "../examples/invalid/ambiguous-type.ac") "AMBIGUOUS"
#guard denied typeFlow "LIMIT" {steps := 1}

-- Id T 在推导入参和实例化签名时各用三步，后一次只能消耗前一次的余量。
private def sharedSteps := "fn Id = T: Type -> Type { T }
  fn check = x: Id(T) -> i32 { 42 } " ++ mainFn "check(7)"
#guard denied sharedSteps "LIMIT" {steps := 5}
#guard (runSource sharedSteps (limits := {steps := 6})).toOption.map (·.value) == some 42
#guard rejects (typeFlow.replace "let item = pass(h);" "let bad = heap.new(2); let item = pass(bad);")
  "没有符合条件"
#guard rejects (typeFlow.replace "implements(T, Copy)" "implements(T, Missing)") "INTERFACE"
#guard rejects (mainFn "let Type = 0; 42") "标识符"
#guard rejects ("struct Type {x: i32} " ++ mainFn "42") "标识符"

-- 后面的入参已确定 T，未选分支中的递归不应执行。
#guard result ("fn Loop = T: Type -> Type { Loop(T) }
  fn Select = T: Type -> Type { if equal(T, i32) {return T;} Loop(T) }
  fn foo = x: Select(T) -> y: T -> i32 {42} " ++ mainFn "let n = 1; foo(10, n)") == some 42
#guard result ("fn Id = T: Type -> Type { T } fn id = A: Type -> x: A -> A {x} " ++
  mainFn "id(Id(i32), 42)") == some 42
#guard result ("fn Id = T: Type -> Type { T }
  fn Pick = T: Type -> Type { if and(implements(T, Copy), not(equal(T, Bool))) {return Id(T);} Bool } " ++
  mainFn "let n: Pick(i32) = 42; n") == some 42
#guard rejects ("fn Const = T: Type -> Type { i32 } " ++ mainFn "let n: Const(Missing) = 42; n") "未知类型"
#guard denied ("fn Const = T: Type -> Type { i32 } " ++ mainFn "let n: Const(i32) = 42; n") "LIMIT" {steps := 0}
#guard rejects ("fn Bad = T: Type -> Type {if implements(T, Copy) {let X = i32;} X} " ++
  mainFn "let n: Bad(i32) = 42; n") "未知类型"
#guard Aggregates.runs ("fn take = x: Owned(i32) -> i32 { x.read() } " ++
  mainFn "let h = heap.new(42); let R = type_of(take(h)); let y: R = h.read(); y") 1 42 1

def keepOption := "import std.core.option; fn keep = x: Option(T) -> y: T -> T { y } "
#guard result (keepOption ++ mainFn "let n: i32 = 42; keep(None, n)") == some 42
#guard rejects (keepOption ++ mainFn "let a: Option(Bool) = None; let n: i32 = 42; keep(a, n)") "TYPE"
def maybePass := "import std.core.option; fn pass = x: Option(T) -> Option(T) { x } "
#guard result (maybePass ++ mainFn "let y: Option(i32) = pass(None); 42") == some 42
#guard rejects (maybePass ++ mainFn "let y = pass(None); 42") "无法从入参确定"
#guard rejects (maybePass ++ mainFn "let A = type_of(None); 42") "TYPE"

def chooseType := "struct A {x: i32} struct B {x: i32}
  fn Pick = T: Type -> Type { if equal(T, A) {return Bool;} i32 } "
#guard result (chooseType ++ mainFn
  "let Alias = A; let c: Pick(Alias) = true; let n: Pick(B) = 42; if c {return n;} 0") == some 42
#guard result ("import std.core.result; fn Pair = T: Type -> U: Type -> Type { Result(T, U) } " ++
  mainFn "let x: Pair(i32, Bool) = Ok(42); match x {Ok(n) => {return n;} Err(_) => {return 0;}}") == some 42
#guard result ("fn Map = T: Type -> Type { if equal(T, i32) {return Bool;} T }
  fn test = x: Map(i32) -> Bool { x } " ++ mainFn "if test(true) {return 42;} 0") == some 42
#guard rejects ("fn Loop = T: Type -> Type { Loop(T) } " ++ mainFn "let x: Loop(i32) = 1; 42") "LIMIT"

-- 查询既不能绕开静态检查，也不能对运行期的堆和绑定产生影响。
#guard Aggregates.runs (mainFn "let A = type_of(heap.new(17)); 42") 0 42 0
#guard Aggregates.runs (mainFn
  "let A = type_of(heap.new(17)); let h: A = heap.new(42); let B = type_of(h); let b: B = h; b.read()") 1 42 1
#guard Aggregates.runs ("fn id = T: Type -> x: T -> T { x } " ++ mainFn
  "let h = heap.new(42); let b = id(type_of(h), h); b.read()") 1 42 1
#guard rejects (mainFn "let h = heap.new(42); let b = h; let B = type_of(h); b.read()") "MOVED"
#guard rejects (mainFn "let T = type_of(add(true, 42)); 42") "TYPE"
#guard rejects ("fn change = x: mut i32 -> i32 { x = 0; x }
  fn foo = x: ref i32 -> i32 { let T = type_of(change(x)); x } " ++ mainFn "foo(42)") "ACCESS"
#guard Aggregates.runs ("fn foo = x: ref Owned(i32) -> i32 { let T = type_of(x); x.read() } " ++
  mainFn "let h = heap.new(42); foo(h)") 1 42 1
#guard result ("struct Point {x: i32} fn foo = x: ref Point -> i32 { let T = type_of(x); x.x } " ++
  mainFn "let p = Point(42); foo(p)") == some 42
#guard result (mainFn "{let A = i32; let n: A = 1;} 42") == some 42
#guard result (mainFn "let A = type_of(()); let u: A = (); 42") == some 42
#guard result (mainFn "let A = type_of(1 / 0); let n: A = 42; n") == some 42

-- 同一对值的两种映射分别产生 8 和 4。
#guard result hkt == some 84
#guard denied hkt "LIMIT" {instances := 1}
#guard rejects (hkt.replace "p: F(i32)" "p: F(Bool)") "TYPE"
def captureMap := hkt.replace "fn twice = x: i32 -> i32 { mul(2, x) }"
  "fn play = h: mut Owned(i32) -> x: i32 -> i32 { mul(h.read(), x) }" |>.replace "let p = Pair"
  "let h = heap.new(2); let twice = play(h); let p = Pair"
#guard Aggregates.runs captureMap 1 84 1
#guard rejects (captureMap.replace "mul(h.read(), x)" "let v = h; mul(v.read(), x)") "BALANCE"

-- 后缀模板只接收紧邻的表达式。括号可以把二元运算整体传入模板。
private def postfixScale := "fn scale = x: Expr -> n: Expr -> Expr { quote { mul(#x, #n) } } "
#guard result (postfixScale ++ mainFn "2 + add(3, 7).scale!(2).scale!(2)") == some 42
#guard result (postfixScale ++ mainFn "(11 + 10).scale!(2)") == some 42

def square := "fn sq = x: Expr -> Expr { quote { mul(#x, #x) } }
fn tick = c: mut Owned(i32) -> i32 { c.write(add(c.read(), 1)); c.read() }
fn main = () -> i32 { let c = heap.new(0); sq!(tick(c)) }"
#guard Aggregates.runs square 1 2 1
#guard Aggregates.runs (square.replace "mul(#x, #x)" "0") 1 0 1
#guard Aggregates.runs (square.replace "sq!(tick(c))" "let n = tick(c); sq!(n)") 1 1 1
def moveTwice := square.replace "c.write(add(c.read(), 1)); c.read()" "let y = c; y.read()" |>.replace "c: mut Owned" "c: Owned"
#guard rejects moveTwice "CALL"
#guard rejects (moveTwice.replace "Expr { quote { mul(#x, #x) }"
  "Stmt { quote { let a = #x; let b = #x; return mul(a, b); }") "MOVED"
#guard rejects (square.replace "sq!" "sq") "MACRO"
#guard result "fn expand = x: Expr -> Stmt {quote {let tmp = 2; return add(tmp, #x);}}
fn main = () -> i32 {let tmp = 40; expand!(tmp);}" == some 42
#guard result ("fn twice = s: Stmt -> Stmt { quote { #s #s } } " ++
  mainFn "let c = 40; twice!(c = add(c, 1);); c") == some 42
#guard result ("struct Expr { n: i32 } impl Copy for Expr {} fn f = x: Expr -> i32 { x.n } " ++
  mainFn "let v = Expr(42); f(v)") == some 42
#guard result ("fn mk = () -> Decls {quote {fn a = () -> i32 {21} fn b = () -> i32 {21}}}
  mk!(); " ++ mainFn "add(a(), b())") == some 42
#guard denied square "LIMIT" {tokens := 2}
#guard denied (square.replace "mul(#x, #x)" "sq!(#x)") "LIMIT" {expansions := 3}


-- 声明保留调用者的源码位置。显式单声明参数和隐式后缀都进入正常的语义检查。
private def expose := "fn expose = item: Decl -> Decl {quote {pub #item}}
  expose!(fn value = () -> i32 {42}); " ++ mainFn "value()"
#guard result expose == some 42
#guard (contract expose).map (·.name) == some "value"
#guard rejects (expose.replace "{42});" "{42} fn extra = () -> i32 {0});") "需要单个声明"
private def moduleHeader := include_str "../examples/modules/src/default.ach"
private def moduleMain := include_str "../examples/modules/src/main.ac"
private def transformed := moduleHeader ++ moduleMain
#guard result transformed == some 36
#guard rejects (transformed.replace "square(6)" "square(0)") "square requires"
#guard rejects (transformed.replace "mul(x, x)" "true") "TYPE"
#guard rejects (moduleHeader ++ mainFn "let a = heap.new(1); let b = a; a.read()") "MOVED"
#guard rejects (moduleHeader ++ "fn square = () -> i32 {0} " ++ moduleMain) "DUPLICATE"
#guard rejects (moduleHeader.replace "provide_square!()" "" ++ mainFn "provide_square!(); 0") "顶层"
#guard denied transformed "LIMIT" {expansions := 1}
#guard denied transformed "LIMIT" {tokens := 4}
-- 顺序可观察。第二项选择替换整个后缀，不能顺带抹去调用点之前的 keep。
private def pipeline := "fn keep = () -> i32 {42}
  fn first = s: Decls -> Decls {quote {fn main = () -> i32 {0}}}
  fn second = s: Decls -> Decls {quote {fn main = () -> i32 {keep()}}}
  first!(); second!(); fn main = () -> i32 {7}"
#guard result pipeline == some 42
#guard result (pipeline.replace "first!(); second!()" "second!(); first!()") == some 0
#guard denied pipeline "LIMIT" {expansions := 1}
#guard denied ("fn again = s: Decls -> Decls {quote {again!(#s)}} again!() " ++ mainFn "42")
  "LIMIT" {expansions := 3}

-- 编译期的 bump 与运行期的 bump 分属两个资源表。
#guard Aggregates.runs layout 0 42 0
#guard Aggregates.runs mixed 1 42 1
#guard (contract layout).map (·.capabilities) == some []
#guard (contract mixed).map (·.capabilities) == some ["Alloc"]
#guard denied layout "OOM" {heap := 0}
#guard denied layout "LIMIT" {steps := 0}
#guard denied layout "LIMIT" {instances := 0}
#guard denied "fn forever = () -> i32 { while true {} 0 }
fn main = () -> i32 { let A = Array(i32, forever()); array_len(A) }" "LIMIT" {steps := 100}
#guard denied ("fn grow = n: i32 -> i32 { let A = Array(i32, n); grow(add(n, 1)) }
fn main = () -> i32 { grow(1) }") "LIMIT" {instances := 4}
#guard rejects (layout.replace "bump(31)" "read_input()") "L2"
#guard rejects (layout.replace "bump(31)" "(-1)") "usize"
#guard rejects (layout.replace "let n = bump(31);" "let n = bump(31); n = 3;") "L2"
-- 静态整数按值交给函数，计算布局后修改局部副本不再写回实参。
#guard result (layout.replace "let A = make_array(n);" "let A = make_array(n); n = 3;") == some 42
#guard rejects (layout.replace "process = n: i32" "process = n: mut i32") "L2"
#guard rejects (layout.replace "add(x.read(), 1)" "let y = x; add(x.read(), 1)") "MOVED"
#guard result (mainFn "let n: usize = add(16, 16); let A = Array(i32, n); array_len(A)") == some 32
#guard result (mainFn "let n = 32; let A = Array(i32, n); n = 10; add(array_len(A), n)") == some 42
#guard result (layout.replace "let n = bump(31);" "let n = x;" |>.replace "compute(10)" "compute(21)") == some 42
def repeatLayout := "fn loop = n: i32 -> x: i32 -> i32 { let A = Array(i32, n);
  if eq(x, 0) {return array_len(A);} loop(n, sub(x, 1)) } " ++ mainFn "loop(42, 5)"
#guard (runSource repeatLayout (limits := {instances := 1})).toOption.map (·.value) == some 42
#guard (runSource (mainFn "42") (limits := {steps := 0, heap := 0, instances := 0})).isOk

#guard result ("fn use = a: i32 -> i32 { let A = Array(i32, a); array_len(A) } " ++
  mainFn "let a = use(21); let b = use(21); add(a, b)") == some 42
#guard rejects (mainFn "let A = Array(i32, 1); A") "L2"
#guard rejects ("fn inc = n: mut i32 -> i32 { n = add(n, 1); n } " ++
  mainFn "let n = 5; let A = Array(i32, inc(n)); n") "L2"
#guard rejects (square.replace "mul(#x, #x)" "0" |>.replace "tick(c))" "let x = 1;)") "需要"
#guard rejects (generic.replace "impl Score for Owned(i32)" "impl Score for Owned(i32) {
    fn score = x: mut Owned(i32) -> i32 { 2 } } impl Score for Owned(i32)") "DUPLICATE"
#guard rejects ("fn unused = x: Missing(i32) -> i32 { 1 } " ++ mainFn "42") "TYPE"
#guard rejects ("struct X { n: Missing(i32) } impl Copy for X {} " ++ mainFn "42") "TYPE"
#guard rejects ("enum X { Some(Missing(i32)), None } " ++ mainFn "42") "TYPE"
#guard rejects "import std.lang.contract; interface Score { fn score: Self -> i32; }
impl Score for Owned(i32) {
    fn score = x: Owned(i32) -> i32 { let y = x; y.read() }
}
pub fn twice = x: T -> i32 restrict!(Score, T) {
    let a = score(x);
    let b = score(x);
    add(a, b)
}
fn main = () -> i32 { let v = heap.new(20); twice(v) }" "实例化 twice[T=Owned(i32)]"
end Staging

namespace ForeignTests

def device := "extern \"C\" capability struct Device { release close_device; }
extern \"C\" fn audio_open: () -> Device with Audio mock open 41;
extern \"C\" fn close_device: (move Device) -> () with Audio mock release;
extern \"C\" fn level: (shared Device) -> i32 with Audio mock read;
extern \"C\" fn set_level: (writeback Device, i32) -> () with Audio mock write;

"
def play := device ++ "fn open_device = () -> Device { audio_open() }

pub fn play_music = () -> i32 {
    let d = open_device();
    let n = level(d);
    set_level(d, add(n, 1));
    level(d)
}

fn main = () -> i32 { play_music() }"
def simulate (src : String) (grants := ["Audio"]) :=
  (runSource src true (grants := grants)).toOption
def hosts (src : String) :=
  (simulate src).map fun out => out.events.toList.filter (·.startsWith "FFI ")
def publicFn (src : String) := (Api.snapshot src).toOption.bind (·.exports.head?)

#guard rejects play "CAPABILITY"
#guard (simulate play).map (·.value) == some 42
#guard hosts play == some ["FFI audio_open","FFI level","FFI set_level","FFI level","FFI close_device"]
#guard (publicFn play).map (·.trusted) == some ["audio_open","close_device","level","set_level"]
#guard (publicFn play).map (·.capabilities) == some ["Audio"]
#guard diff play (play.replace "open 41" "open 9") == some []
#guard (diff play (play.replace "audio_open" "open2")).any (·.contains "play_music trusted +open2")
def opened := device ++ "pub fn get_device = () -> Device { audio_open() }"
#guard (publicFn opened).map (·.trusted) == some ["audio_open"]
#guard diff opened (opened.replace "close_device" "shutdown") ==
  some ["get_device record layout or Copy changed"]
def discardHandle := device ++ mainFn "audio_open(); 42"
#guard hosts discardHandle == some ["FFI audio_open","FFI close_device"]
#guard rejects (discardHandle.replace "Audio mock release" "Admin mock release") "Admin"
#guard hosts (device ++ mainFn "let d = audio_open(); d = audio_open(); 42") ==
  some ["FFI audio_open","FFI audio_open","FFI close_device","FFI close_device"]
#guard hosts (device ++ "struct Player { d: Device } " ++
  mainFn "let p = Player(audio_open()); 42") == some ["FFI audio_open","FFI close_device"]
#guard rejects (device ++ mainFn "let d = audio_open(); close_device(d); 0") "FFI"
#guard rejects (device ++ mainFn "let d = audio_open(); d.read()") "TYPE"
#guard rejects (device ++ mainFn "let d = audio_open(); let t = clone(d); 0") "COPY"
#guard rejects (device ++ "extern \"C\" fn collide: (writeback Device, shared Device) -> () with Audio; " ++
  mainFn "let d = audio_open(); collide(d, d); 0") "ALIAS"
#guard rejects (play.replace "shared Device" "Device") "FFI"
#guard rejects (play.replace " with Audio mock open" " mock open") "with"
#guard rejects (play.replace "release close_device" "release missing") "FFI"
#guard (Parse.program play >>= fun m => compile m).toOption.isSome
#guard (Parse.program (play.replace "release close_device" "release missing") >>=
  fun m => compile m).toOption.isNone
#guard result (device ++ mainFn "let n = 42; let A = Array(i32, n); array_len(A)") == some 42
#guard rejects (play.replace "mock write" "mock consume") "FFI"
def transfer := device ++ "extern \"C\" fn transfer: (move Device) -> () with Audio mock consume; " ++
  mainFn "let d = audio_open(); transfer(d); 42"
#guard hosts transfer == some ["FFI audio_open","FFI transfer"]
#guard rejects (transfer.replace "; 42" "; level(d)") "MOVED"
#guard rejects "extern \"C\" fn send: (move Owned(i32)) -> () with IO mock consume;
fn main = () -> i32 {
    let x = heap.new(42);
    send(x);
    x.read()
}" "MOVED"
def registration := "extern \"C\" struct Registration { release unregister; }
extern \"C\" fn register_buffer: (move Owned(i32)) -> Registration with Audio mock register;
extern \"C\" fn unregister: (move Registration) -> () with Audio mock unregister;

enum Result { Ok(Registration), Err(Owned(i32)) }
fn register = buffer: Owned(i32) -> fail: Bool -> Result {
    if fail { return Err(buffer); }
    let handle = register_buffer(buffer);
    Ok(handle)
}

fn main = () -> i32 {
    let buffer = heap.new(42);
    let r = register(buffer, false);
    match r {
        Ok(_) => { return 42; }
        Err(original) => { return original.read(); }
    }
}"
def failed := registration.replace "register(buffer, false)" "register(buffer, true)"
#guard hosts registration == some ["FFI register_buffer","FFI unregister"]
#guard hosts failed == some []
#guard [registration,failed].all fun src =>
  (runSource src (heapLimit := some 1) (grants := ["Audio"])).toOption.map (·.value) == some 42
#guard rejects (registration.replace "mock unregister" "mock release") "FFI"

def serial := "extern \"C\" fn twice: ((i32 -> i32), i32) -> i32 with Audio mock serial;
fn step = h: mut Owned(i32) -> x: i32 -> i32 {
    h.write(add(h.read(), 1));
    add(h.read(), x)
}
fn main = () -> i32 {
    let h = heap.new(0);
    let f = step(h);
    twice(f, 39)
}"
def concurrent := serial.replace "serial" "concurrent"
#guard (simulate serial).map (·.value) == some 42
#guard rejects concurrent "CALLBACK"
-- 并发回调可以按值捕获普通整数，不能长期留存 ref 或独占 mut。
#guard (simulate "extern \"C\" fn twice: ((i32 -> i32), i32) -> i32 with Audio mock concurrent;
fn step = h: i32 -> x: i32 -> i32 { add(h, x) }
fn main = () -> i32 { let f = step(1); twice(f, 40) }").map (·.value) == some 42
def generated := "extern \"C\" fn read_input: () -> i32 with IO mock const 42;
fn input = () -> Expr { quote { read_input() } }
fn main = () -> i32 { input!() }"
#guard rejects generated "CAPABILITY"
#guard (simulate generated ["IO"]).map (·.value) == some 42
def forbidden := "extern \"C\" fn read_input: () -> i32 with IO mock const 42;
fn size = () -> i32 { read_input() }
fn main = () -> i32 {
    let n = size();
    let A = Array(i32, n);
    array_len(A)
}"
#guard rejects forbidden "read_input"
#guard rejects forbidden "5:13: L2: Array"
#guard rejects (device ++ "struct Player { d: Device } impl Copy for Player {} " ++ mainFn "0") "COPY"
#guard rejects ((serial.replace "h.write(add(h.read(), 1));" "let y = h;").replace
  "add(h.read(), x)" "add(y.read(), x)" |>.replace "h: mut Owned" "h: Owned") "MOVED"

-- 递归只收集一次，未执行的分支仍需授权，独立声明不污染入口。
def choice := "extern \"C\" fn left: () -> i32 with Audio, IO mock const 42;
extern \"C\" fn right: () -> i32 with Net mock const 2;
extern \"C\" fn unused: () -> i32 with Admin mock const 7;
pub fn choice = x: i32 -> i32 { if x == 0 { return left(); } if x < 0 { return right(); } choice(x - 1) }
fn main = () -> i32 { choice(1) }"
#guard (publicFn choice).map (·.trusted) == some ["left","right"]
#guard (publicFn choice).map (·.capabilities) == some ["Audio","IO","Net"]
#guard (simulate choice ["Audio","IO"]).isNone
#guard (simulate choice ["Audio","IO","Net"]).map (·.value) == some 42
#guard rejects ("extern \"C\" fn custom: () -> i32 with Alloc mock const 1; " ++ mainFn "custom()") "CAPABILITY"
#guard failsAtRun ("extern \"C\" fn unbound: () -> i32; " ++ mainFn "unbound()") "UNBOUND_FFI"
def layouts := "repr(C) struct Aligned { tag: u8, value: i32 } impl Copy for Aligned {}
repr(C) packed struct Frame { tag: u8, value: i32 } impl Copy for Frame {}
extern \"C\" fn echo: Frame -> Frame mock identity;

fn main = () -> i32 {
    let frame = echo(Frame(1, 42));
    frame.value
}"
#guard result layouts == some 42
#guard (Api.layouts layouts).toOption ==
  some "repr(C) Aligned size=8 align=4 tag@0 value@4\nrepr(C) Frame size=5 align=1 tag@0 value@1"
#guard rejects (layouts.replace "packed struct" "packed(3) struct") "LAYOUT"
#guard rejects (layouts.replace "repr(C) packed " "") "FFI"
#guard rejects (layouts.replace "tag: u8" "tag: Bool") "LAYOUT"
#guard (Api.decode "{\"version\":1,\"exports\":[{\"name\":\"f\",\"groups\":[],\"result\":\"i32\",\"records\":[],\"capabilities\":[],\"requirements\":[],\"sources\":[]}]}").toOption.any
  fun snap => snap.exports.any fun c => c.trusted.isEmpty && c.contracts.isEmpty

end ForeignTests

namespace TaskTests

def decl := "extern \"C\" capability struct Task { release wait_task; }
extern \"C\" fn wait_task: (move Task) -> () sync with Thread mock release;
extern \"C\" fn result: (move Task) -> i32 sync with Thread mock result;
extern \"C\" fn spawn: ((i32 -> i32), audio: shared Owned(i32)) -> Task depends audio with Thread mock spawn;

fn analyze = x: i32 -> i32 { add(x, 1) }
fn inspect = x: i32 -> i32 { add(x, 2) }
"
def run (src : String) (limit : Nat := 6) :=
  (runSource src true (heapLimit := some limit) (grants := ["Thread"])).toOption
def schedule (src : String) (limit : Nat := 6) :=
  (run src limit).map fun out => out.events.toList.filter fun line =>
    line.startsWith "Start task" || line.startsWith "Join task" || line.startsWith "W audio" ||
    line == "F audio"
def demo := decl ++ "
pub fn launch = audio: ref Owned(i32) -> Task {
    spawn(analyze, audio)
}

fn main = () -> i32 {
    let audio = heap.new(40);
    let n = 0;
    {
        let a = launch(audio);
        {
            let b = spawn(inspect, audio);
            n = result(b);
        }
        let moved = a;
    }
    audio.write(n);
    audio.read()
}"
def program (body : String) := decl ++ mainFn ("let audio = heap.new(40); " ++ body)
def one (body : String) := program ("let t = spawn(inspect, audio); " ++ body)

-- 跨帧返回、同一来源的两个任务、一次取结果、一次自动等待。
#guard (run demo).map (·.value) == some 42
#guard schedule demo == some ["Start task 2@0","Start task 3@0","Join task 3@0","Join task 2@0",
  "W audio = 42","F audio"]
#guard rejects demo "CAPABILITY"
#guard (ForeignTests.publicFn demo).map (·.sources) == some ["result[0] depends #1"]
#guard (ForeignTests.publicFn demo).map (·.trusted) == some ["spawn"]
#guard rejects (demo.replace "let moved = a;" "audio.write(0);") "TASK_BUSY"
#guard rejects (demo.replace "let moved = a;" "let moved = a; audio.write(0);") "TASK_BUSY"
#guard rejects (one "let x = result(t); result(t)") "MOVED"
#guard rejects (one "audio.write(0); result(t)") "TASK_BUSY"
#guard rejects (one "audio = heap.new(0); result(t)") "TASK_BUSY"
#guard rejects (one "let b = audio; result(t)") "TASK_BUSY"
#guard rejects ("fn change = a: mut Owned(i32) -> () { a.write(42); () } " ++
  one "change(audio); result(t)") "TASK_BUSY"
#guard (run (one "let a = audio.read(); let x = result(t); audio.write(x); audio.read()")).map
  (·.value) == some 42
#guard (run (one "let other = heap.new(1); other.write(42); other.read()")).map (·.value) == some 42
#guard schedule (one "let u = spawn(analyze, audio); return 42;") ==
  some ["Start task 2@0","Start task 3@0","Join task 3@0","Join task 2@0","F audio"]
#guard (run (one "let sync = 40; let depends = 2; add(sync, depends)")).map (·.value) == some 42

def moved := "extern \"C\" capability struct Task { release wait_task; }
extern \"C\" fn wait_task: (move Task) -> () sync with Thread mock release;
extern \"C\" fn result: (move Task) -> i32 sync with Thread mock result;
extern \"C\" fn spawn: ((i32 -> i32), audio: move Owned(i32)) -> Task with Thread mock spawn;

fn analyze = x: i32 -> i32 { add(x, 1) }
fn inspect = x: i32 -> i32 { add(x, 2) }

"
def localTask := "fn make = () -> Task {
    let local = heap.new(40);
    spawn(inspect, local)
}

fn main = () -> i32 {
    let task = make();
    result(task)
}"
#guard rejects (decl ++ localTask) "TASK_BUSY"
#guard (run (moved ++ localTask) 1).map (·.value) == some 42
#guard rejects (moved ++ mainFn "let a = heap.new(0); let t = spawn(inspect, a); a.read()") "MOVED"
def pass := "pub fn relay = h: Task -> Task { h } "
#guard rejects (pass ++ one "let u = relay(t); audio.write(0); result(u)") "TASK_BUSY"
#guard (ForeignTests.publicFn (pass ++ one "let u = relay(t); result(u)")).map (·.sources) ==
  some ["result[0] inherits #1"]
#guard (run (pass ++ one "let u = relay(t); result(u)")).map (·.value) == some 42

-- 第二次启动失败不会取消第一个任务。未激活的 Ok 字段没有等待义务。
def start := decl ++ "
extern \"C\" fn can_start: () -> i32 with Thread mock available;

enum Started { Ok(Task), Err(i32) }

pub fn try_spawn = audio: ref Owned(i32) -> Started {
    if (can_start()) == 0 { return Err(1); }
    let t = spawn(inspect, audio);
    Ok(t)
}

fn main = () -> i32 {
    let audio = heap.new(40);
    let a = spawn(analyze, audio);
    let r = try_spawn(audio);
    match r {
        Ok(t) => { return result(t); }
        Err(code) => { return add(audio.read(), code); }
    }
}"
#guard (run start 2).map (·.value) == some 41
#guard schedule start 2 == some ["Start task 2@0","Join task 2@0","F audio"]
#guard (run start 3).map (·.value) == some 42
#guard schedule start 3 ==
  some ["Start task 2@0","Start task 3@0","Join task 3@0","Join task 2@0","F audio"]
#guard (ForeignTests.publicFn start).map (·.sources) == some ["result[1] depends #1"]
def recover := start.replace "return add(audio.read(), code);" "audio.write(42); return audio.read();"
#guard rejects recover "TASK_BUSY"
#guard (run (recover.replace "let a = spawn(analyze, audio);" "") 1).map (·.value) == some 42
#guard schedule (program "let i = 0; while i < 2 { let t = spawn(inspect, audio);
  i = add(i, 1); } audio.write(42); audio.read()") ==
  some ["Start task 2@0","Join task 2@0","Start task 2@1","Join task 2@1","W audio = 42","F audio"]

-- 契约遗漏、工作侧越权、递归与分支的来源传播。
#guard rejects (demo.replace "depends audio" "depends missing") "DEPENDS"
#guard rejects (demo.replace "depends audio" "") "FFI"
#guard rejects (demo.replace "audio: shared" "audio: move") "DEPENDS"
#guard rejects (demo.replace "() sync" "()") "SYNC"
#guard rejects (demo.replace "i32 sync" "i32") "SYNC"
#guard rejects (demo.replace "sync with Thread mock release" "sync with Admin mock release") "Admin"
def worker := decl ++ "
extern \"C\" fn paint: i32 -> i32 with MainThread mock identity;
fn draw = x: i32 -> i32 { paint(x) }

fn main = () -> i32 {
    let audio = heap.new(40);
    let task = spawn(draw, audio);
    result(task)
}"
#guard (match checkSource worker (grants := ["Thread","MainThread"]) with
  | .error msg => msg.contains "TASK_CAPABILITY"
  | _ => false)
def recursive := "fn recurse = a: ref Owned(i32) -> n: i32 -> Task {
    if n == 0 { return spawn(inspect, a); } recurse(a, n - 1) } "
#guard rejects (recursive ++ program "let t = recurse(audio, 2); audio.write(0); result(t)") "TASK_BUSY"
#guard (run (recursive ++ program "let t = recurse(audio, 2); result(t)")).map (·.value) == some 42
def choose := "fn pick = a: ref Owned(i32) -> b: ref Owned(i32) -> flag: Bool -> Task {
    if flag { return spawn(inspect, a); } spawn(analyze, b) } "
#guard rejects (choose ++ program "let b = heap.new(1); let t = pick(audio, b, true); b.write(0); result(t)")
  "TASK_BUSY"
#guard rejects (choose ++ program "let b = heap.new(1); let t = pick(audio, b, false); audio.write(0); result(t)")
  "TASK_BUSY"

-- 自动等待覆盖循环跳出与提前返回。未绑定的外部实现也必须先过依赖检查。
#guard schedule (program "while true { let t = spawn(inspect, audio); break; } audio.write(42); audio.read()") ==
  some ["Start task 2@0","Join task 2@0","W audio = 42","F audio"]
#guard rejects ((decl.replace " mock spawn" "") ++
  mainFn "let a = heap.new(0); let t = spawn(inspect, a); a.write(1); result(t)") "TASK_BUSY"
def raw := "extern \"C\" struct Pending { release finish; }
  extern \"C\" fn finish: (move Pending) -> () sync;
  extern \"C\" fn start_read: (buf: shared Owned(i32)) -> Pending depends buf; "
#guard rejects (raw ++ mainFn "let a = heap.new(0); let t = start_read(a); a.write(1); 0") "TASK_BUSY"
#guard failsAtRun (raw ++ mainFn "let a = heap.new(0); let t = start_read(a); 0") "UNBOUND_FFI"
#guard rejects (decl ++ "extern \"C\" fn hide: (move Task) -> () with Thread mock consume; " ++ mainFn "0") "SYNC"
#guard rejects (decl ++ mainFn "let audio = heap.new(0); let t = spawn(inspect, audio);
  let n = result(t); let A = Array(i32, n); array_len(A)") "L2"
#guard rejects (one "let other = heap.new(0); while true { t = spawn(inspect, other); break; } result(t)")
  "TASK_BALANCE"
#guard (diff (raw ++ "pub fn use = a: ref Owned(i32) -> b: ref Owned(i32) -> Pending { start_read(a) }")
  (raw ++ "pub fn use = a: ref Owned(i32) -> b: ref Owned(i32) -> Pending { start_read(b) }")).any
  (·.contains "use sources +result[0] depends #2")

-- 使用标准库入口和旧的手写 FFI 声明，应得到相同的借读摘要和等待顺序。
private def sharedLib := include_str "../examples/tasks.ac"
private def ownedLib := include_str "../examples/task-owned.ac"
private def failedLib := include_str "../examples/task-failure.ac"
private def parallelLib := include_str "../examples/par.ac"
#guard schedule sharedLib == schedule demo
#guard diff sharedLib demo == some []
#guard (run ownedLib 1).map (·.value) == some 42
#guard (run failedLib 2).map (·.value) == some 41
#guard (run failedLib 3).map (·.value) == some 42
#guard result ("import std.concurrency.task; " ++ mainFn "42") == some 42
#guard rejects ("import std.concurrency.task; " ++ decl ++ mainFn "42") "IMPORT"
#guard rejects (include_str "../examples/invalid/task-busy.ac") "TASK_BUSY"
#guard rejects (include_str "../examples/invalid/task-escape.ac") "TASK_BUSY"
#guard rejects (include_str "../examples/invalid/task-worker.ac") "TASK_CAPABILITY"

private def usingTask (body : String) := "import std.concurrency.task; fn work = x: i32 -> i32 { add(x, 1) } " ++
  mainFn ("let audio = heap.new(41); let t = spawn(work, audio); " ++ body)
#guard schedule (usingTask "join(t); audio.write(42); audio.read()") ==
  some ["Start task 2@0","Join task 2@0","W audio = 42","F audio"]
#guard rejects (usingTask "join(t); result(t)") "MOVED"
#guard rejects (usingTask "let v = result(t); join(t); v") "MOVED"
#guard rejects (usingTask "let u = spawn(work, audio); join(t); audio.write(0); result(u)") "TASK_BUSY"
#guard rejects (usingTask "wait_task(t); 42") "release"
#guard rejects ((usingTask "audio.read()").replace "spawn(work, audio)" "spawn_owned(work, audio)") "MOVED"
#guard rejects (usingTask "let n = result(t); let A = Array(i32, n); array_len(A)") "L2"

-- 先启动两个任务，按声明顺序等待。非交换的合并函数可以区分反序取值。
#guard schedule parallelLib == some ["Start task 2@0","Start task 3@0","Join task 2@0","Join task 3@0"]
#guard (run parallelLib).map (·.value) == some 42
#guard (run (parallelLib.replace "upper, add" "upper, sub")).map (·.value) == some (-2)
#guard (run ("import std.concurrency.task; " ++ parallelLib)).map (·.value) == some 42
#guard rejects parallelLib "CAPABILITY"
#guard rejects (parallelLib.replace "import std.experiments.concurrency.par;" "import std.concurrency.task;") "MACRO"
#guard rejects (parallelLib.replace "fn lower" "extern \"C\" fn effect: i32 -> i32 with IO mock identity;
   fn lower" |>.replace "sub(x, 1)" "effect(x)") "TASK_CAPABILITY"

end TaskTests

namespace ContractTests

open Accord.LIR

-- 搜索器生成的路径和伪造的路径走同一个检查器。
def facts : List Edge := [⟨1,2,0⟩,⟨2,3,1⟩]
#guard prove facts ⟨1,3,1⟩
#guard !prove facts ⟨1,3,2⟩
#guard !replay facts ⟨1,3,1⟩ [⟨1,3,1⟩]
#guard !replay facts ⟨1,3,1⟩ facts.reverse
#guard !replay facts ⟨1,3,1⟩ [⟨1,2,0⟩]
#guard !replay facts ⟨1,3,1⟩ []
#guard !replay facts ⟨1,3,2⟩ facts

def clamp := "import std.lang.contract; pub fn clamp = (lo: i32, hi: i32, x: i32) -> i32
    requires!(lo <= hi) ensures!(lo <= out) ensures!(out <= hi) {
    if x < lo { return lo; }
    if x > hi { return hi; }
    x
  } "
#guard result (clamp ++ mainFn "clamp(0, 5, -1)") == some 0
#guard result (clamp ++ mainFn "clamp(0, 5, 3)") == some 3
#guard result (clamp ++ mainFn "clamp(0, 5, 9)") == some 5
#guard result (clamp ++ mainFn "clamp(5, 5, 5)") == some 5
#guard rejects (clamp ++ mainFn "clamp(5, 0, 3)") "clamp requires 已证违反"
#guard rejects (clamp.replace "lo <= out" "lo < out" ++ mainFn "0") "clamp ensures"
#guard rejects (clamp.replace "return hi;" "return x;" ++ mainFn "0") "clamp ensures"
#guard rejects (clamp.replace "    x\n" "    0\n" ++ mainFn "0") "clamp ensures"
def wrapper := "fn wrap = (a: i32, b: i32) -> i32 requires!(a < b)
    ensures!(a <= out) ensures!(out <= b) { clamp(a, b, 0) } "
#guard result (clamp ++ wrapper ++ mainFn "wrap(2, 9)") == some 2
#guard rejects (clamp ++ wrapper.replace "requires!(a < b)" "" ++ mainFn "wrap(2, 9)")
  "clamp requires 无法证明"
#guard rejects (clamp ++ mainFn "let alias = clamp; alias(5, 0, 3)") "暂只支持直接调用"
#guard rejects "import std.lang.contract; fn main = () -> i32 requires!(false) { 0 }" "main requires"
#guard rejects "import std.lang.contract; fn main = () -> i32 requires!(1) { 0 }" "TYPE"
#guard rejects (clamp.replace "lo <= hi" "lo <= out" ++ mainFn "0") "UNBOUND"
#guard rejects (clamp.replace "lo <= hi" "old(lo) <= hi" ++ mainFn "0") "old"
#guard rejects (clamp.replace "lo <= hi" "lo <= 2147483648" ++ mainFn "0") "OVERFLOW"

def positive := "total fn positive = n: i32 -> Bool { n > 0 } "
def required := "import std.lang.contract; " ++ positive ++ "fn use = n: i32 -> i32 requires!(positive(n)) { n } "
def guarded := "fn guarded = n: i32 -> i32 {
    if n <= 0 { return 0; }
    use(n)
  } "
#guard result (required ++ guarded ++ mainFn "guarded(42)") == some 42
#guard result (required ++ guarded ++ mainFn "guarded(0)") == some 0
#guard result (required ++ guarded.replace "n <= 0" "n <= 10" ++ mainFn "guarded(42)") == some 42
#guard result (required ++ mainFn "if positive(7) { return use(7); } 0") == some 7
#guard rejects (required ++ mainFn "use(0)") "use requires 已证违反"
#guard rejects (required.replace "total " "" ++ mainFn "use(1)") "LIR"
#guard rejects (positive.replace "n > 0" "positive(n)" ++ mainFn "0") "LIR"
#guard rejects (positive.replace "n > 0" "n + 1 > 0" ++ mainFn "0") "LIR"
#guard rejects (positive.replace "n > 0" "let a = heap.new(n); a.read() > 0" ++ mainFn "0") "LIR"
#guard rejects (positive.replace "n > 0" "while true {} true" ++ mainFn "0") "LIR"
#guard rejects ("extern \"C\" fn opaque: i32 -> i32; " ++ positive.replace "n > 0" "opaque(n) > 0" ++
  mainFn "0") "LIR"

def staged := required ++ mainFn "let n = use(2); let A = Array(i32, n); array_len(A)"
#guard result staged == some 2
#guard rejects (staged.replace "use(2)" "use(0)") "use requires"
def reset := "import std.lang.contract; fn reset = n: mut i32 -> () ensures!(n == 0) { n = 0; () } "
def writeBack := (required.replace "import std.lang.contract; " "") ++ guarded.replace "use(n)" "reset(n); use(n)" ++ mainFn "let a = 1; guarded(a)"
#guard rejects (reset ++ writeBack) "use requires 已证违反"
#guard rejects (reset.replace "ensures!(n == 0)" "" ++ writeBack) "use requires 无法证明"
#guard rejects (required ++ mainFn "let n = 1; { let n = 0; use(n); } 0") "use requires"
#guard rejects (required ++ mainFn "let n = 1; n = 0; use(n)") "use requires"
#guard rejects (required ++ mainFn "let n = 1; if true { n = 0; } use(n)") "use requires"
#guard rejects (required ++ mainFn "let n = 1; while n > 0 { n = 0; } use(n)") "use requires"
#guard result (required ++ mainFn "let n = 1; while n > 0 { use(n); n = 0; } 42") == some 42

def maintain := "import std.lang.contract; fn set = n: mut i32 -> () maintains!(n > 0) { n = 0; n = 1; () } "
def runSet := mainFn "let a = 2; set(a); a"
#guard result (maintain ++ runSet) == some 1
#guard rejects (maintain ++ runSet.replace "a = 2" "a = 0") "set maintains"
#guard rejects (maintain.replace "n = 1;" "" ++ runSet) "set maintains"
#guard rejects (maintain.replace "maintains!(n > 0)" "preserves!(n)" ++ runSet) "set preserves"
def restore := "import std.lang.contract; fn set = n: mut Bool -> () preserves!(n) { let saved = n; n = true; n = saved; () } "
#guard result (restore ++ mainFn "let a = false; set(a); if a { return 0; } 1") == some 1
#guard rejects (restore.replace "n = saved;" "" ++ mainFn "0") "set preserves"
def inc := "import std.lang.contract; fn inc = n: i32 -> i32 ensures!(out > old(n)) { n + 1 } "
#guard result (inc ++ mainFn "inc(41)") == some 42
#guard failsAtRun (inc ++ mainFn "inc(2147483647)") "OVERFLOW"
#guard rejects (inc.replace "n + 1" "n - 1" ++ mainFn "0") "inc ensures"
#guard rejects (inc.replace "n + 1" "wrapping_add(n, 1)" ++ mainFn "0") "inc ensures"

-- 业务分支中的调用仍然执行。只用于 requires 的调用不会进入运行轨迹。
def allocate := "import std.lang.contract; " ++ positive ++ "pub fn allocate = n: i32 -> Owned(i32) requires!(positive(n)) { heap.new(n) } "
def allocBody := mainFn "let a = allocate(42); a.read()"
#guard (runSource (allocate ++ allocBody) true).toOption ==
  (runSource (allocate.replace " requires!(positive(n))" "" ++ allocBody) true).toOption
#guard result (allocate ++ allocBody) == some 42
#guard rejects (allocate ++ allocBody.replace "42" "0") "allocate requires"
#guard rejects (allocate ++ mainFn "let a = allocate(42); let b = a; a.read()") "MOVED"
#guard (diff allocate (allocate.replace "n > 0" "n > 1")).any (·.any (·.contains "requires"))
#guard (diff clamp (clamp.replace " ensures!(out <= hi)" "")).any (·.any (·.contains "-ensures"))
#guard (Api.snapshot (clamp.replace "lo <= out" "lo < out")).toOption.isNone

-- 更新前的事实不适用于第二次堆读取，先保存实际要传入的值则可检查。
def readBody := "let a = heap.new(42); let n = a.read(); if n > 0 { return use(n); } 0"
#guard result (required ++ mainFn readBody) == some 42
#guard rejects (required ++ mainFn (readBody.replace "use(n)" "use(a.read())")) "无法证明"
#guard rejects (required ++ mainFn "let a = heap.new(42); use(a.read())") "无法证明"
def nonzero := "import std.lang.contract; fn nz = n: i32 -> i32 requires!(n != 0) { n }
  fn g = n: i32 -> i32 { if n == 0 { return 0; } nz(n) } "
#guard result (nonzero ++ mainFn "g(-1)") == some (-1)
#guard rejects (nonzero ++ mainFn "nz(0)") "nz requires 已证违反"
def step := "import std.lang.contract; fn step = n: i32 -> i32 requires!(n > 0) ensures!(out > 0) {
  if n <= 1 { return n; }
  step(n - 1)
} "
#guard result (step ++ mainFn "step(4)") == some 1
#guard rejects (step.replace "n - 1" "n - 2" ++ mainFn "step(4)") "step requires"
#guard rejects (required ++ mainFn "let a = 42; if false { let x = heap.new(a); let y = x; use(x.read()); } 0") "MOVED"
#guard diff (clamp.replace " ensures!(out <= hi)" "") clamp == some []
#guard diff allocate (allocate.replace " requires!(positive(n))" "") == some []
#guard (diff ("pub " ++ positive) ("pub " ++ positive.replace "total " "")).any
  (·.any (·.contains "-total"))
#guard (runSource (allocate ++ mainFn "if positive(42) { let a = allocate(42); return a.read(); } 0")
  true).toOption.map (fun o => o.events.toList.count "Call positive") == some 1


-- 约束模板交付的三项义务都要进入具体实例。用 ref 固定直接调用路径，再对照有无逻辑条件的轨迹。
private def checked := include_str "../examples/contract.ac"
private def unguarded := checked.replace "    requires!(x > 0)" "" |>.replace "    ensures!(out == old(x))" ""
#guard result checked == some 42
#guard result unguarded == some 42
#guard (runSource checked true).toOption.map (·.events) ==
  some #["Call checked_id[T=i32]","Return checked_id[T=i32]"]
private def directTrace (src : String) := (runSource (src.replace "x: T" "x: ref T") true).toOption
#guard (directTrace checked).isSome && directTrace checked == directTrace unguarded
#guard rejects (include_str "../examples/invalid/contract.ac") "checked_id[T=i32] requires 已证违反"
#guard rejects (checked.replace "    x\n" "    0\n") "checked_id[T=i32] ensures 已证违反"
#guard rejects (checked.replace "checked_id(42)" "let h = heap.new(42); let a = checked_id(h); a.read()")
  "缺少实现 Copy Owned(i32)"
#guard (Staging.contract checked).map (·.requirements) ==
  some ["Copy i32","requires 0 < #1","ensures #2 == #3"]
#guard (diff checked unguarded).any (·.any (·.contains "-ensures"))
#guard result (checked.replace "x > 0" "x == x" |>.replace "checked_id(42)"
  "if checked_id(true) { return checked_id(42); } 0") == some 42
#guard rejects (checked.replace "checked_id(42)" "if checked_id(true) { return checked_id(42); } 0") "TYPE"
#guard rejects (checked.replace "import std.lang.contract;" "import std.collections.vec;") "未声明的模板"
#guard Staging.denied checked "LIMIT" {expansions := 2}
#guard result ("import std.lang.contract; " ++ mainFn "let requires = 42; requires") == some 42

-- 单项模板不能暗中加第二项。模板不能写入函数体或让 impl 头承担值契约。
private def combined := "import std.lang.contract;
  fn positive_copy = A: Type -> n: Identifier -> Constraints {
      quote { restrict!(Copy, #A) requires!(#n > 0) ensures!(out == old(#n)) }
  }
  fn keep = x: T -> T positive_copy!(T, x) {x} " ++ mainFn "keep(42)"
#guard result combined == some 42
#guard result (combined.replace "restrict!(Copy, #A)" "implements(#A, Copy);") == some 42
#guard rejects (combined.replace "restrict!(Copy, #A)" "implements(Copy, #A);") "INTERFACE"
#guard rejects (combined.replace "keep(42)" "keep(0)") "keep[T=i32] positive_copy 已证违反"
#guard rejects (combined.replace "Constraints" "Constraint") "Constraint 需要一项"
#guard rejects (combined.replace "restrict!(Copy, #A)" "fn extra = () -> i32 {0}") "约束模板只能生成"
#guard rejects ("fn hole = () -> Constraints {quote {}} fn main = () -> i32 hole!() {42}") "至少需要一项"
#guard rejects ("import std.lang.contract; struct Z(T) {x:T} impl Copy for Z(T) requires!(true) {} " ++
  mainFn "42") "impl 头只接受接口约束"
#guard rejects ("import std.lang.contract; " ++ mainFn "requires!(true) 42") "需要标识符"
#guard rejects (maintain.replace "maintains!(n > 0)" "preserves!(n + 1)" ++ runSet) "单个名称"
#guard rejects (maintain.replace "maintains!(n > 0)" "preserves!(missing)" ++ runSet) "UNBOUND"

-- 同一个结果类型有两个解。类型限制可筛选，值契约不能参与选择。
private def ambiguous := include_str "../examples/invalid/ambiguous-type.ac"
private def choice (cl : String) := "import std.lang.contract; " ++
  ambiguous.replace "i32 { 0 }" ("i32 " ++ cl ++ " { 42 }")
#guard result (choice "restrict!(Copy, T)") == some 42
#guard rejects (choice "requires!(true)") "AMBIGUOUS"
private def explicitChoice := ambiguous.replace "x: Choice" "T: Type -> x: Choice"
#guard Aggregates.runs (explicitChoice.replace "ambiguous(h)" "ambiguous(i32, h)") 1 0 1
#guard Aggregates.runs (explicitChoice.replace "ambiguous(h)" "ambiguous(Owned(i32), h)") 1 0 1
#guard rejects (explicitChoice.replace "ambiguous(h)" "ambiguous(Bool, h)") "TYPE"

end ContractTests

namespace StandardLibrary

def checkSum (args : String) :=
  "import std.numeric.int; " ++ mainFn ("let r = checked_add(" ++ args ++ ");
    match r { Sum(n) => { return n; } Overflow => { return 91; } }")

#guard result (checkSum "7, 35") == some 42
#guard result (checkSum "2147483647, 0") == some 2147483647
#guard result (checkSum "2147483647, 1") == some 91
#guard result (checkSum "-2147483648, -1") == some 91
#guard rejects ("import std.numeric.int; " ++ mainFn
  "let r = checked_add(1, 2); match r { Sum(n) => { return n; } }") "MATCH"
#guard rejects ("import std.numeric.int; " ++ mainFn
  "let x: u8 = 7; let r = checked_add(x, 2); 0") "TYPE"
#guard rejects (mainFn "let r = checked_add(7, 35); 0") "UNBOUND"
#guard rejects ("import std.memory.mem; " ++ mainFn "let r = checked_add(7, 35); 0") "UNBOUND"
#guard rejects ("import std.unknown; " ++ mainFn "0") "IMPORT"
#guard rejects ("import std.numeric.int; import std.numeric.int; " ++ mainFn "0") "IMPORT"
#guard rejects (mainFn "0" ++ " import std.numeric.int;") "IMPORT"
#guard rejects ("import std.numeric.int;
fn checked_add = () -> i32 { 1 } " ++ mainFn "0") "2:4: IMPORT"
#guard rejects ("import std.numeric.int; struct Overflow { a: i32 } " ++ mainFn "0") "IMPORT"
#guard rejects ("import std.numeric.int; fn add_overflow = () -> i32 { 1 } " ++ mainFn "0") "IMPORT"
#guard rejects ("import std.memory.mem; fn replace = () -> i32 { 1 } " ++ mainFn "0") "IMPORT"
#guard result ("import std.numeric.int; " ++ mainFn "let checked_add = 42; checked_add") == some 42
#guard result ("import std.numeric.int; fn id = T: Type -> x: T -> T { x } " ++ mainFn
  "let r = checked_add(7, 35); match r { Sum(n) => { return id(i32, n); } Overflow => { return 0; } }") == some 42

def sample := include_str "../examples/stdlib.ac"
#guard (runSource sample (heapLimit := some 2)).toOption.map (·.value) == some 42
#guard rejects (include_str "../examples/invalid/stdlib-alias.ac") "5:27: ALIAS"
#guard rejects ("import std.memory.mem; " ++ mainFn
  "let a = heap.new(7); let b = heap.new(35); let old = exchange(a, b); b.read()") "MOVED"
#guard result ("import std.memory.mem; " ++ mainFn
  "let a = heap.new(7); let b = heap.new(35); let old = exchange(a, b); sub(a.read(), old.read())") == some 28
#guard (Api.snapshot sample).toOption.any fun s =>
  s.exports.map (·.name) == ["update"] &&
  s.exports.map (·.groups) == [[["writeback Owned(i32)","move Owned(i32)"]]]

-- 布局检查沿按值字段展开，只有 Owned 截断递归。
private def nodeDecl (ty : String) :=
  "import std.core.option; struct Node { value: i32, next: " ++ ty ++ " } "

#guard result (nodeDecl "Option(Owned(Node))" ++ mainFn "42") == some 42
#guard result (nodeDecl "Owned(Node)" ++ mainFn "42") == some 42
#guard result ("enum Link(T) { End, More(T) } struct N { tail: Link(Owned(N)) } " ++ mainFn "42") == some 42
#guard result ("import std.core.option; struct A { b: Option(B) } struct B { a: Owned(A) } " ++ mainFn "42") == some 42
#guard rejects (nodeDecl "Node" ++ mainFn "0") "按值递归"
#guard rejects (nodeDecl "ref Node" ++ mainFn "0") "PARAM"
#guard rejects (nodeDecl "Option(Owned(Node))" ++ "struct Bad { n: Bad } " ++ mainFn "0") "按值递归"
#guard rejects (nodeDecl "Option(Node)" ++ mainFn "0") "按值递归"
#guard rejects (nodeDecl "Option(Option(Node))" ++ mainFn "0") "按值递归"
#guard rejects (nodeDecl "Option(Owned(Missing))" ++ mainFn "0") "未知 Owned 目标类型"
#guard rejects (nodeDecl "Option" ++ mainFn "0") "缺少类型实参"
#guard rejects ("struct Node { next: Option(Owned(Node)) } " ++ mainFn "0") "未解析的类型构造器"
#guard rejects ("import std.core.option; struct Node { next: Option(Owned(Node)) } impl Copy for Node {} " ++ mainFn "0") "COPY"
#guard result (nodeDecl "Option(Owned(Node))" ++ mainFn "let n = Node(7, None); 0") == some 0
#guard result (nodeDecl "Option(Owned(Node))" ++ "fn f = n: Node -> i32 { 0 } " ++ mainFn "0") == some 0
#guard result (nodeDecl "Option(Owned(Node))" ++ "fn f = n: Owned(Node) -> i32 { 0 } " ++ mainFn "0") == some 0
#guard rejects (nodeDecl "Option(Owned(Node))" ++ mainFn "let x = Some(42); 0") "变体需要目标枚举类型"

end StandardLibrary

namespace GenericData

open Aggregates
private def exampleSrc := include_str "../examples/result.ac"
private def failure := exampleSrc.replace "update(a, false)" "update(a, true)"

-- 单槽预算同时排除深拷贝和为未激活变体分配。两个出口交回同一输入，分别清理一次。
#guard runs exampleSrc 1 42 1
#guard runs failure 1 7 1
#guard runs (failure.replace "e.original.read()" "e.code") 1 9 1
#guard rejects (exampleSrc.replace "current.read()" "a.read()") "MOVED"
#guard rejects (failure.replace "e.original.read()" "a.read()") "MOVED"
#guard rejects (exampleSrc.replace "Err(e)" "Ok(e)") "MATCH"
#guard (Api.snapshot exampleSrc).toOption.any fun s => s.exports.any fun f =>
  f.groups == [["move Owned(i32)","Bool"]] && f.result == "Result[Owned(i32), Failure[Owned(i32)]]" &&
  f.records.contains "Failure[Owned(i32)] { code: i32, original: Owned(i32) }"

private def opt (body : String) := "import std.core.option; " ++ mainFn body
private def pair (body : String) :=
  "import std.core.option; struct Pair(T) { left: T, right: T } " ++ mainFn body

#guard result (opt "let a: Option(i32) = Some(42); match a {Some(n) => {return n;} None => {}} 0") == some 42
#guard result (opt "let a = Option.Some(42); let b: Option(Bool) = Some(true);
  match b {Some(flag) => {if flag {match a {Some(x) => {return x;} None => {}}}} None => {}} 0") == some 42
#guard runs (opt "let v = heap.new(42); let a = Option.Some(v);
  match a { Some(x) => {return x.read();} None => {} } 0") 1 42 1
#guard runs (opt "let a: Option(Owned(i32)) = Option.None; 42") 0 42 0
#guard rejects (opt "let a = Some(42); 0") "目标枚举"
#guard rejects (opt "let a = Option.None; 0") "类型参数 T"
#guard rejects (opt "let a: Option(Bool) = Some(42); 0") "TYPE"
-- 零参调用和显式传入一个 Unit 必须保留不同的实参数量。
#guard result (opt "let a: Option(()) = None(); match a {None => {return 42;} Some(_) => {}} 0") == some 42
#guard rejects (opt "let a: Option(()) = Some(); 0") "ARITY"
#guard rejects (opt "let a: Option(()) = None(()); 0") "ARITY"
#guard rejects (opt "let a: Option(()) = Some; 0") "ARITY"
#guard rejects (opt "let a: Option(()) = None; match a {None(_) => {} Some(_) => {}} 0") "PATTERN"
#guard result (opt "let a: Option(()) = Some(()); match a {Some(u) => {let k = u; return 42;} None => {}} 0") == some 42
#guard result ("enum R { Ok(()), Empty } " ++ mainFn
  "let r: R = Ok(()); match r { Ok(u) => {return 42;} Empty => {}} 0") == some 42
#guard rejects ("enum R { Ok(()), Empty } " ++ mainFn "let r: R = Empty(()); 0") "ARITY"
#guard rejects ("enum R { Ok(()), Empty } " ++ mainFn "let r: R = Ok; 0") "ARITY"
#guard result ("import std.core.result; enum Other { Ok(i32), Err } " ++ mainFn
  "let a: Result(i32, Bool) = Ok(1); let b = Other.Ok(42); match b {Ok(n) => {return n;} Err => {}} 0") == some 42
#guard rejects ("import std.core.result; " ++ mainFn "let a = Result.Ok(42); 0") "类型参数 E"
#guard result ("import std.core.result; import std.core.option; " ++ mainFn
  "let r: Result(Option(i32), ()) = Ok(Some(42));
   match r { Ok(x) => { match x { Some(y) => {return y;} None => {} } } Err(_) => {} } 0") == some 42
#guard result ("import std.core.option; fn get = a: Option(i32) -> i32 {
  match a { Some(n) => {return n;} None => {return 0;} } } " ++ mainFn
  "let a = Option.Some(42); get(a)") == some 42
#guard rejects (pair "let p = Pair(Option.None, Option.Some(42)); 0") "类型参数 T"
#guard rejects (pair "let p = Pair(Option.Some(42), Option.None); 0") "类型参数 T"
#guard result (pair "let p: Pair(Option(i32)) = Pair(None, Some(42));
  let Pair(a, b) = p; match b {Some(x) => {return x;} None => {}} 0") == some 42
#guard rejects (pair "let p = Pair(1, true); 0") "不一致"
#guard rejects ("struct Id(T) { i: i32 } impl Copy for Id(T) {} " ++ mainFn "let a: Id(Bool) = Id(1); let b: Id(i32) = a; 0") "TYPE"
#guard rejects ("struct Bad(T) { v: T } impl Copy for Bad(T) {} " ++ mainFn "let a = heap.new(2); let b = Bad(a); 0") "COPY"
#guard rejects ("struct Bad(T) { next: Bad(T) } " ++ mainFn "0") "按值递归"
#guard rejects ("import std.core.option; struct Bad(T) { next: Option(Bad(T)) } " ++ mainFn "0") "按值递归"
#guard result ("import std.core.option; struct Node(T) { next: Option(Owned(Node(T))) }
  struct Root { n: Node(i32) } " ++ mainFn "42") == some 42
#guard result ("struct Phantom(T) { n: i32 } struct Good(T) { end: Phantom(Good(T)) } " ++ mainFn "42") == some 42
#guard rejects ("enum Bad(T, T) { Keep(T) } " ++ mainFn "0") "DUPLICATE"
#guard rejects ("import std.core.result; " ++ mainFn "let r: Result(i32) = Ok(2); 0") "ARITY"
#guard (runSource (opt "let a = Option.Some(1); let b = Option.Some(2); 42")
  (limits := {instances := 1})).toOption.map (·.value) == some 42
#guard (runSource (opt "let a = Option.Some(1); let b = Option.Some(true); 42")
  (limits := {instances := 1})).toOption.isNone

private def tryNew := "import std.memory.owned;
fn allocate = () -> Result(Owned(i32), i32) {
  match heap.try_new(42) { Ok(a) => {return Ok(a);} Err(_) => {return Err(9);} }
}
fn main = () -> i32 {
  let r = allocate();
  match r { Ok(a) => {return a.read();} Err(code) => {return code;} }
}"
#guard runs tryNew 1 42 1
#guard runs tryNew 0 9 0
#guard rejects ("struct Id(T) { i: i32 } impl Copy for Id(T) {} " ++ mainFn
  "let a: Id(Owned(Missing)) = Id(42); a.i") "TYPE"
#guard result ("import std.core.option; fn maybe = T: Type -> x: T -> Option(T) { Some(x) } " ++ mainFn
  "let r = maybe(i32, 42); match r { Some(n) => {return n;} None => {} } 0") == some 42
#guard rejects (opt "let a = Option.Some(true); let b: Option(i32) = a; 0") "TYPE"
#guard result (opt "let Some = 42; let a = Option.Some(Some);
  match a {Some(n) => {return n;} None => {}} 0") == some 42

end GenericData

namespace BindResult

open Aggregates

-- 两个出口都只用两份堆配额。失败时跳过写回，调用者拿到原对象，局部对象单独清理。
private def relay := "import std.core.result;
fn prepare = fail: Bool -> Result(Owned(i32), Owned(i32)) {
  let item = heap.new(9);
  if fail { return Err(item); }
  item.write(35);
  Ok(item)
}
fn forward = (fail: Bool, reached: mut i32) -> Result(i32, Owned(i32)) {
  let local = heap.new(7);
  let source = prepare(fail);
  let item: Owned(i32) = source.try!();
  reached = 1;
  let moved = local;
  let local = moved.read();
  let n = item.read();
  Ok(add(local, n))
}
fn main = () -> i32 {
  let reached = 0;
  let r = forward(false, reached);
  match r {
    Ok(n) => { if reached != 1 { return -1; } return n; }
    Err(old) => { if reached != 0 { return -2; } return old.read(); }
  }
}"

#guard runs relay 2 42 2
#guard runs (relay.replace "forward(false, reached)" "forward(true, reached)") 2 9 2
-- 成功后的代码仍在原作用域。移交后可以复用名字，仍存活的名字不能被遮蔽。
#guard rejects (relay.replace "reached = 1;" "let again = source.try!();") "MOVED"
#guard rejects (relay.replace "reached = 1;" "let local = 0;") "DUPLICATE"

private def step := "import std.core.result; fn step = () -> Result(i32, i32) { Ok(42) } "
private def direct := step ++ "fn read = () -> Result(i32, i32) { let n = step().try!(); Ok(n) } " ++
  mainFn "let r = read(); match r { Ok(x) => { return x; } Err(_) => { return -1; } }"

#guard result direct == some 42
#guard rejects (direct.replace "let n = step().try!(); Ok(n)" "let n: Bool = step().try!(); Ok(42)") "TYPE"
#guard rejects (direct.replace "fn read = () -> Result(i32, i32)" "fn read = () -> Result(i32, Bool)") "RESULT"
#guard rejects (step ++ mainFn "let n = step().try!(); n") "RESULT"
#guard rejects (step ++ mainFn "let n = 42.try!(); n") "RESULT"
#guard rejects ("import std.core.result;
  fn use = input: ref Result(Owned(i32), i32) -> Result(i32, i32) {
    let x = input.try!(); Ok(1)
  } " ++ mainFn "0") "BALANCE"

-- 泛化的两臂绑定不依赖 Result 的类型名、变体名和声明顺序。
private def tagged := include_str "fixtures/match-binding.ac"
#guard result tagged == some 42
#guard rejects (tagged.replace "Stop(code)" "Next(code)") "PATTERN"
#guard rejects (tagged.replace "Stop(i32)," "Stop(i32), Extra,") "PATTERN"
#guard rejects (tagged.replace "Early(i32)" "Early(Bool)") "RESULT"
#guard rejects (tagged.replace "Next(n) => n" "Next(n) => code") "需要 'n'"
private def optional := "import std.core.option;
  fn keep = input: Option(i32) -> Option(i32) {
    let x = match input { Some(v) => v, None => { return None; } };
    Some(x)
  }
  fn main = () -> i32 {
    let x: Option(i32) = Some(42);
    match keep(x) { Some(n) => { return n; } None => { return 7; } }
  }"
#guard result optional == some 42
#guard result (optional.replace "Some(42)" "None") == some 7
#guard rejects (optional.replace "None => { return None;" "None(n) => { return None(n);") "PATTERN"
#guard result (direct.replace "step().try!()" "try!(step())") == some 42
#guard result (direct.replace "step().try!()" "match step() { Ok(x) => x, Err(e) => { return Err(e); } }") == some 42

#guard Staging.denied direct "LIMIT" {expansions := 0}
#guard rejects (direct.replace "import std.core.result;" "enum Result(T, E) { Ok(T), Err(E) }") "RESULT"
#guard rejects (direct.replace "let n = step().try!();" "step().try!(); let n = 42;") "TYPE"

end BindResult

namespace Allocation
open Aggregates

-- 同一个请求穿过标准库、接口特化和 E。Buffer → Owned 不能额外占用堆槽。
def point := include_str "../examples/allocator.ac"
#guard runs point 1 42 1
#guard runs point 0 (-1) 0
#guard (Api.snapshot point).toOption.any fun s =>
  s.exports.map (·.name) == ["make"] &&
  s.exports.map (·.result) == ["Result[Owned(Point), AllocError]"]
#guard (runSource point true (heapLimit := some 1)).toOption.any fun r =>
  r.events.contains "Request Buffer size=8 align=4" &&
  (r.events.filter fun e => e.startsWith "C " && e != "C heap").size == 1
#guard runs ("import std.memory.alloc; import std.core.result; " ++ point) 1 42 1
#guard rejects (include_str "../examples/invalid/allocator-moved.ac") "MOVED"
#guard rejects (point.replace "HeapAlloc()" "42") "INTERFACE"
#guard rejects (point.replace "impl Copy for Point {}" "") "COPY"
#guard rejects (point.replace "try_new(Point, allocator, p)" "try_new(i32, allocator, p)") "TYPE"
#guard rejects ("import std.memory.owned; fn buffer_size = () -> i32 { 0 } " ++ mainFn "0") "IMPORT"
#guard runs (point.replace "let moved = item;" "let moved = clone(item);
    let q = Point(-7, 49); moved.write(q);
    let orig = item.read(); if orig.x != 7 {return 1;}") 2 42 2
#guard runs ((point.replace "x: i32" "x: i8").replace "Point(7, 35)" "Point(-7, 35)" |>.replace
    "return add(point.x, point.y);" "if point.x == -7 {return 42;} return 1;") 1 42 1

private def alloc (shape body : String) := "import std.memory.alloc; " ++ mainFn
  ("let h = HeapAlloc(); let l = Layout(" ++ shape ++ "); let r = allocate(h, l);
    match r {Ok(bytes) => {" ++ body ++ "} Err(e) => {
      match e { InvalidLayout => {return -2;} OutOfMemory => {return -1;} } }}")

#guard runs (alloc "32, 8" "if buffer_size(bytes) == 32 {
    if buffer_align(bytes) == 8 { if buffer_byte(bytes, 31) == 0 {return 42;} }
  } return 1;") 1 42 1
#guard runs (alloc "0, 8" "return 1;") 0 (-2) 0
#guard runs (alloc "32, 3" "return 1;") 1 (-2) 0
#guard runs (alloc "32, 0" "return 1;") 1 (-2) 0
#guard runs (alloc "32, 8" "return 1;") 0 (-1) 0
#guard failsAtRun (alloc "32, 8" "let byte = buffer_byte(bytes, 32); return 0;") "BOUNDS"
#guard failsAtRun (alloc "2, 4" "let x = init_buffer(bytes, 42); return x.read();") "LAYOUT"
#guard failsAtRun (alloc "4, 1" "let x = init_buffer(bytes, 42); return x.read();") "LAYOUT"
#guard rejects (alloc "32, 8" "let x = clone(bytes); return 0;") "COPY"
#guard rejects (alloc "32, 8" "return bytes.read();") "TYPE"
#guard rejects (alloc "32, 8" "bytes.write(1); return 0;") "TYPE"
#guard rejects (mainFn "let x = heap.new(7); let q = init_buffer(x, 42); 0") "TYPE"

-- 故意违反调用者要求。必须先验证实际收到的块，再写入。失败也只清理一次。
private def custom (shape : String) := "import std.memory.owned;
  struct Small {} impl Copy for Small {}
  impl Allocator for Small {
    fn allocate = self: mut Small -> request: Layout -> Result(Buffer, AllocError) {
      let h = HeapAlloc(); let short = Layout(" ++ shape ++ "); allocate(h, short)
    }
  }
  fn main = () -> i32 {
    let s = Small(); let r = try_new(i32, s, 42);
    match r {
      Ok(x) => {return x.read();}
      Err(e) => {match e {InvalidLayout => {return -2;} OutOfMemory => {return -1;}}}
    }
  }"
#guard runs (custom "2, 4") 1 (-2) 1
#guard runs (custom "4, 1") 1 (-2) 1
#guard runs (custom "8, 8") 1 42 1
#guard runs (custom "4, 4") 0 (-1) 0

private def roundTrip (ty value : String) := "import std.memory.owned; " ++ mainFn
  ("let h = HeapAlloc(); let v: " ++ ty ++ " = " ++ value ++ ";
    let r = try_new(" ++ ty ++ ", h, v);
    match r {Ok(x) => {if x.read() == v {return 42;} return 1;} Err(_) => {return 0;}}")
#guard runs (roundTrip "u64" "18446744073709551615") 1 42 1
#guard runs (roundTrip "i64" "-9223372036854775808") 1 42 1
#guard runs (roundTrip "u8" "255") 1 42 1
#guard runs (roundTrip "Bool" "true") 1 42 1

end Allocation

namespace NestedOwned
open Aggregates

def audio := include_str "../examples/owned-audio.ac"
def list := include_str "../examples/owned-list.ac"
def dropList := list.replace "    sum(head)" "    42"

-- 包装前后共用原来的 samples。外层申请失败时，已移入的初值仍由被调函数清理。
#guard runs audio 2 42 2
#guard runs audio 1 (-1) 1
#guard rejects (include_str "../examples/invalid/owned-moved.ac") "MOVED"
#guard rejects (audio.replace "match result" "let stale = audio.volume; match result") "MOVED"
#guard rejects (audio.replace "let moved = item;" "let moved = clone(item);") "CLONE"
#guard rejects (audio.replace "let moved = item;" "let moved = item.read();") "COPY"
#guard rejects (audio.replace "return add(volume, data.read())" "let Audio(_, _) = moved; return add(volume, data.read())") "MOVED"
#guard (Api.snapshot audio).toOption.any fun s =>
  s.exports.map (·.groups) == [[["move Audio"]]] &&
  s.exports.map (·.result) == ["Result[Owned(Audio), AllocError]"]

-- 同一程序按数据决定长度。逐层移出与整棵树销毁都只能释放真实节点。
#guard runs list 3 42 3
#guard runs (list.replace "i < 28" "i < 14") 1 7 1
#guard runs dropList 3 42 3
#guard (runSource dropList true (heapLimit := some 3)).toOption.any fun r =>
  (r.events.filter (·.startsWith "F ")) ==
    #["F head child depth=2","F head child depth=1","F head","F heap"]
#guard match runSource (dropList.replace "    42" "    let extra = heap.new(0); 42")
    (heapLimit := some 3) with
  | .error why => why.contains "OOM: extra"
  | .ok _ => false
#guard runs (list.replace "i < 28" "i < 42") 5 105 5

private def direct (body : String) := "struct Audio { volume: i32, samples: Owned(i32) } " ++
  mainFn ("let x = heap.new(35); let a = Audio(7, x); " ++ body)

private def attempt := "match heap.try_new(a) {
    Ok(x) => {let Audio(v, s) = x; return add(v, s.read());} Err(_) => {return -1;}}"
#guard runs ("import std.memory.owned; " ++ direct attempt) 2 42 2
#guard runs ("import std.memory.owned; " ++ direct attempt) 1 (-1) 1
#guard rejects ("import std.memory.owned; " ++ direct (attempt.replace "return -1" "return a.volume")) "MOVED"
#guard runs (direct "let h = heap.new(a); let two = heap.new(32); let b = Audio(10, two);
  h = heap.new(b); let Audio(v, d) = h; add(v, d.read())") 4 42 4
#guard runs (direct "let h = heap.new(a); let Audio(_, data) = h;
  let other = heap.new(7); add(other.read(), data.read())") 2 42 3
#guard rejects (direct "let h = heap.new(a); let m = h; let Audio(_, d) = h; 42") "MOVED"
#guard rejects ("struct Other { volume: i32, samples: Owned(i32) } " ++ direct
  "let h = heap.new(a); let Other(_, _) = h; 42") "TYPE"
#guard rejects (direct "let h = heap.new(a); let b = heap.new(h.read()); 0") "COPY"
#guard runs ("struct Pair { first: Audio, second: Owned(i32) } " ++ direct
  "let y = heap.new(8); let pair = Pair(a, y); let h = heap.new(pair);
   let Pair(aa, _) = h; add(aa.volume, aa.samples.read())") 3 42 3

private def tooSmall := audio.replace "heap.try_new(audio)" "let allocator = Small(); allocator.try_new(audio)"
#guard runs (tooSmall.replace "pub fn wrap" "struct Small {} impl Copy for Small {}
  impl Allocator for Small {
    fn allocate = self: mut Small -> request: Layout -> Result(Buffer, AllocError) {
      let h = HeapAlloc(); let short = Layout(1, 1); allocate(h, short)
    }
  }
  pub fn wrap") 2 (-1) 2

-- 嵌套调用里的分配不能被提到 while 之前。
#guard rejects ("fn keep = item: Owned(Audio) -> Bool { false } " ++
    direct "while keep(heap.new(a)) {} 42") "TYPE"

end NestedOwned

namespace Arenas
open Aggregates

def pair := include_str "../examples/arena.ac"
def escape := include_str "../examples/invalid/arena-escape.ac"

-- 返回列按子、父排列，按逆序退出会先释放父。核对重排后的真实轨迹。
#guard runs pair 2 42 2
#guard runs pair 1 (-1) 1
#guard runs pair 0 (-1) 0
#guard runs (pair.replace "Arena.try_new(8)" "Arena.try_new(0)") 2 (-1) 0
#guard (runSource pair true).toOption.any fun r =>
  let frees := r.events.toList.filter (·.startsWith "F ")
  r.events.contains "Depend slot=2 parent=1" && match frees with
    | ["F item",parent,"F heap"] => parent.endsWith ".backing"
    | _ => false
#guard rejects escape "ARENA_ESCAPE"
#guard rejects (escape.replace "Owned(i32) { x }" "Owned(i32) { if false { return pass(x); } x }") "ARENA_ESCAPE"

-- 只改一个实参。a 在调用者中，b 是局部实例，两者的类型和容量都相同。
def twoPools := "import std.memory.owned;
import std.memory.arena;

fn make = a: mut Arena -> Result(Owned(i32), AllocError) {
    let pool = Arena.try_new(4);
    match pool {
        Ok(b) => { return a.try_new(42); }
        Err(err) => { return Err(err); }
    }
}

fn main = () -> i32 {
    let pool = Arena.try_new(4);
    match pool {
        Ok(a) => {
            let r = make(a);
            match r { Ok(x) => { return x.read(); } Err(_) => {return -1;} }
        }
        Err(_) => {return -2;}
    }
}"
#guard runs twoPools 3 42 3
#guard rejects (twoPools.replace "a.try_new(42)" "b.try_new(42)") "ARENA_ESCAPE"
#guard rejects ((twoPools.replace "fn make" "fn pick = flag: Bool -> a: mut Arena -> b: mut Arena ->
  Result(Owned(i32), AllocError) {
    if flag { return a.try_new(42); } return b.try_new(7);
  } fn make").replace "Ok(b) => { return a.try_new(42);" "Ok(b) => { return pick(true, a, b);") "ARENA_ESCAPE"

private def withPool (body : String) :=
  "import std.memory.arena; import std.memory.owned; " ++ mainFn ("let pool = Arena.try_new(8);
    match pool { Ok(poolValue) => {" ++ body ++ "} Err(_) => {return -2;} }")

-- 失败请求不能推进游标。最后一块跳过填充，刚好填到末尾。
def ranges := withPool "
  let first = Layout(1, 1);
  let raw = allocate(poolValue, first);
  match raw {
    Ok(block) => {
      if buffer_byte(block, 0) != 0 {return -5;}
      let large = Layout(8, 8);
      let failed = allocate(poolValue, large);
      match failed { Ok(_) => {return -4;} Err(_) => {} }
      let r = poolValue.try_new(42);
      match r { Ok(x) => {return x.read();} Err(_) => {return -3;} }
    }
    Err(_) => {return -1;}
  }"
#guard (runSource ranges true).toOption.any fun r =>
  r.value == 42 && r.events.contains "Arena [0,1)" && r.events.contains "Arena full cursor=1" &&
  r.events.contains "Arena [4,8)"
#guard runs (ranges.replace "Arena.try_new(8)" "Arena.try_new(7)") 3 (-3) 2
#guard runs (ranges.replace "Layout(1, 1)" "Layout(1, 3)") 3 (-1) 1

-- 每轮退出归还一个逻辑槽，游标不回退。第三次失败。
#guard runs (withPool "let i = 0;
  while i < 3 {
    let r = poolValue.try_new(i);
    match r { Ok(x) => {i = add(i, 1);} Err(_) => {return i;} }
  } return 0;") 2 2 3

#guard rejects (withPool "let r = poolValue.try_new(42);
  let other = Arena.try_new(4);
  match other { Ok(b) => { poolValue = b; } Err(_) => { return -1; } }
  match r { Ok(x) => { return x.read(); } Err(_) => {return -1;} }") "ARENA_ESCAPE"
#guard rejects (withPool "let r = poolValue.try_new(42);
  match r { Ok(x) => {
    let Arena(b) = poolValue;
    let corrupt = init_buffer(b, 0);
    return x.read();
  } Err(_) => {return -1;} }") "ARENA_ESCAPE"
#guard rejects ((((escape.replace "fn escape" "struct Wrap { data: Owned(i32) } fn escape").replace
  "Result(Owned(i32), AllocError)" "Result(Owned(Wrap), AllocError)").replace "return Ok(y);"
    "let wrap = Wrap(y); let obj = heap.new(wrap); return Ok(obj);").replace
      "return x.read();" "return 42;") "ARENA_ESCAPE"

-- 调用者原来让 a 依赖局部 Arena。交换以后只有 b 不能单独返回。
private def swapped := include_str "../examples/mut-swap-arena.ac"
#guard [swapped,swapped.replace "swap(a, b);" "swap(b, a);"].all fun s =>
  runs s 3 35 3 && rejects (s.replace "return Ok(a);" "return Ok(b);") "ARENA_ESCAPE"

-- 只有一支交换。两个位置都要写回，两个候选子块都要早于 Arena 清理。
private def conditional := include_str "../examples/mut-swap-branch.ac"
private def bothPaths (src : String) (yes no : Int) : Bool :=
  runs src 3 yes 3 && runs (src.replace "make(true)" "make(false)") 3 no 3

#guard bothPaths conditional 35 7
#guard bothPaths (conditional.replace "a.read" "b.read") 7 35
#guard rejects (conditional.replace "y = exchange" "let old = exchange") "SCOPE"
#guard [conditional,conditional.replace "make(true)" "make(false)"].all fun s =>
  (runSource s true).toOption.any fun r =>
    match r.events.toList.filter (·.startsWith "F ") with
    | ["F b",a,pool,"F heap"] => a.endsWith ".Ok" && pool.endsWith ".backing"
    | _ => false

-- 改为交出对象。任一固定位置都可能依赖局部 Arena。
private def returning (body : String) :=
  let src := conditional.replace "Result(i32, AllocError)" "Result(Owned(i32), AllocError)"
  let src := src.replace "return x;" "return x.read();"
  let src := src.replace "maybe_swap(a, b, flip);" ""
  src.replace "return Ok(a.read());" body

#guard rejects (returning "maybe_swap(a, b, flip); return Ok(a);") "ARENA_ESCAPE"
#guard rejects (returning "maybe_swap(a, b, flip); return Ok(b);") "ARENA_ESCAPE"

-- 当前摘要不保留条件关联。把交接放在汇合前，两条路径都可交出堆对象。
#guard rejects (returning "maybe_swap(a, b, flip); if flip { return Ok(a); } return Ok(b);") "ARENA_ESCAPE"
#guard rejects (returning "if flip { b = exchange(a, b); } if flip { return Ok(a); } return Ok(b);") "ARENA_ESCAPE"
#guard bothPaths (returning "if flip { b = exchange(a, b); return Ok(a); } return Ok(b);") 35 35

end Arenas

namespace AllocationCalls
open Aggregates

-- 通配、具名和先绑定三种写法申请相同布局，并且只申请一次。
#guard [attempt, attempt.replace "match heap.try_new(42)" "let r = heap.try_new(42); match r",
    attempt.replace "Err(_)" "Err(reason)"].all fun src =>
  runs src 0 (-1) 0 && runs src 1 42 1 &&
  (runSource src true).toOption.any fun r =>
    (r.events.filter (· == "Request Buffer size=4 align=4")).size == 1

#guard runs ("import std.memory.owned; " ++ mainFn "match heap.try_new(42) {
  Err(_) => { return -1; } Ok(a) => { return a.read(); } }") 1 42 1
#guard rejects ("import std.collections.vec; struct Empty {} " ++
  mainFn "let unused = Vec.try_new(Empty, 1); 0") "LAYOUT"
#guard result ("fn element_prepare = (x: i32, y: i32) -> i32 {x + y} " ++
  mainFn "element_prepare(20, 22)") == some 42
#guard rejects (mainFn "element_stride(i32)") "UNBOUND"

private def namedError := "import std.memory.owned; " ++ mainFn "match heap.try_new(42) {
  Ok(item) => { return item.read(); }
  Err(reason) => {
    match reason { OutOfMemory => { return -1; } InvalidLayout => { return -2; } }
  }
}"
#guard runs namedError 0 (-1) 0
#guard runs namedError 1 42 1

def mixed := include_str "../examples/try-new-result.ac"
#guard runs mixed 3 42 3
#guard runs mixed 2 (-3) 2
#guard runs mixed 1 (-2) 1
#guard runs mixed 0 (-1) 0

-- Arena 是类型，arena 可以是池实例。实例和默认堆都走普通 Allocator 特化。
#guard runs (mixed.replace "pool" "arena") 3 42 3
#guard rejects (mixed.replace "pool.try_new" "missing.try_new") "UNBOUND"
#guard rejects (mixed.replace "std.memory.arena" "std.memory.owned") "IMPORT"
#guard rejects (mixed.replace "Ok(pool) => {" "Ok(pool) => { let bogus = 42; let r = bogus.try_new(1);") "INTERFACE"
#guard rejects (mixed.replace "heap.try_new(7)" "heap.try_new(7, 8)") "ARITY"
#guard rejects ("import std.memory.arena; " ++ mainFn "let r = try_arena(8); return 0;") "UNBOUND"

def typed := "import std.memory.owned; " ++ mainFn "
  let n: u8 = 42;
  let r = heap.try_new(n);
  match r {
    Ok(value) => {if value.read() == n {return 42;} return 0;}
    Err(e) => {match e {OutOfMemory => {return -1;} InvalidLayout => {return -2;}}}
  }"
#guard runs typed 1 42 1
#guard runs typed 0 (-1) 0
#guard runs (typed.replace "let n:" "let HeapAlloc = 1; let n:") 1 42 1
#guard runs (typed.replace "let r = heap.try_new(n);" "let h = HeapAlloc(); let r = h.try_new(n);") 1 42 1
#guard rejects (typed.replace "import std.memory.owned;" "") "IMPORT"
#guard (runSource typed true).toOption.any (·.events.contains "Request Buffer size=1 align=1")

#guard runs ("import std.memory.owned; struct Point { x: i32 } impl Copy for Point {} " ++ mainFn "
  let p = Point(42);
  let Point = 1;
  let r = heap.try_new(p);
  match r {
    Ok(item) => {let a = item.read(); return a.x;}
    Err(_) => {return -1;}
  }") 1 42 1
#guard runs (typed.replace "let r = heap.try_new(n);\n  match r" "match heap.try_new(n)") 0 (-1) 0

end AllocationCalls


namespace Vectors
open Aggregates

def small := include_str "../examples/vec.ac"
def owned := include_str "../examples/vec-owned.ac"
def escapes := include_str "../examples/invalid/vec-arena-escape.ac"
def moved := include_str "../examples/invalid/vec-moved.ac"

-- 用真实特化后的操作数核对交接，防止移动端口后只保留整块读写。
#guard (checkSource owned).toOption.any fun ps =>
  ps.all (fun p => Architecture.agrees p.code p.code.project) &&
  ps.any (fun p => !p.code.allOps fun op => match op with
    | .elements (.append _ id ty) _ => !ty.resource || op.effects != [.free id]
    | _ => true) &&
  ps.any (fun p => !p.code.allOps fun op => match op with
    | .elements (.take _ id ty slot) _ => !ty.resource || op.effects != [.create id slot 0]
    | _ => true)

-- 配额只计活槽。新旧两块必须能短暂共存。
#guard runs small 0 (-1) 0
#guard runs small 1 35 1
#guard runs small 2 42 2
#guard runs owned 3 35 3
#guard runs owned 4 7 4
#guard (runSource owned true).toOption.any fun r =>
  r.events.contains "F #old" &&
  (r.events.filter (·.endsWith " child depth=1")).size == 1
#guard rejects escapes "ARENA_ESCAPE"
#guard rejects moved "MOVED"
#guard rejects (owned.replace "vec.pop(v)" "vec.get(v, 0)") "COPY"

private def withVec (body : String) (ty := "i32") (n := "1") :=
  "import std.collections.vec; " ++ mainFn ("let made = Vec.try_new(" ++ ty ++ ", " ++ n ++ ");
    match made {Ok(v) => {" ++ body ++ "} Err(_) => {return -1;}}")

#guard rejects (withVec "v.len = 3; return 0;") "VEC_PRIVATE"
#guard rejects (withVec "let Vec(b, n) = v; return 0;") "VEC_PRIVATE"
#guard rejects (withVec "let forged: Vec(i32) = Vec(v.buffer, 3); return 0;") "VEC_PRIVATE"
#guard rejects (withVec "let r = vec.try_push(v, true); return 0;") "TYPE"
#guard rejects (withVec "let r = vec.pop(i32, v); return 0;") "ARITY"
#guard rejects ("import std.collections.vec; " ++ mainFn "let r = Vec.try_new(1); 0") "ARITY"
#guard runs ((withVec "if vec.len(v) == 0 {return num(T(42));} return 0;").replace "fn main"
  "struct T { n: i32 } impl Copy for T {} fn num = x: T -> i32 { x.n } fn main") 1 42 1
#guard rejects (withVec "let r: Option(u8) = vec.pop(v); return 0;") "TYPE"
#guard runs (withVec "return 1;" "i32" "0") 1 (-1) 0
#guard runs (withVec "return 1;" "i32" "18446744073709551615") 1 (-1) 0
#guard runs (withVec "let r = vec.try_push(v, 42);
let outside = vec.get(v, 1);
match outside { Some(_) => {return -2;} None => {} }
let popped = vec.pop(v);
let gone = vec.pop(v);
match gone { Some(_) => {return -3;} None => {} }
match popped { Some(x) => {return x;} None => {return -4;} }" "i32" "4") 1 42 1
#guard runs (withVec "let x = vec.try_push(v, true); let y = vec.get(v, 0);
  match y {Some(z) => {if z {return 42;} return 0;} None => {return -2;}}"
  "Bool") 1 42 1
#guard runs (withVec "let x = vec.try_push(v, 18446744073709551615);
  let y = vec.get(v, 0);
  match y {Some(z) => {if z == 18446744073709551615 {return 42;} return 0;} None => {return -2;}}"
  "u64") 1 42 1
#guard runs "import std.collections.vec;
fn main = () -> i32 {
  let made = Vec.try_new(i32, 1);
  match made {
    Ok(v) => {
      let i = 0;
      while i < 12 {
        let r = vec.try_push(v, i);
        match r {Ok(_) => {} Err(_) => {return -3;}}
        i = i + 1;
      }
      if vec.len(v) != 12 {return -5;}
      if vec.capacity(v) != 16 {return -6;}
      let sum = 0;
      while vec.len(v) > 0 {
        let popped = vec.pop(v);
        match popped {
          Some(x) => {i = i - 1; if x != i {return -7;} sum = sum + x;}
          None => {return -4;}
        }
      }
      return sum;
    }
    Err(_) => {return -1;}
  }
}" 2 66 5
#guard runs "import std.collections.vec;
fn count = T: Type -> v: ref Vec(T) -> usize { vec.len(v) }
fn main = () -> i32 {
  let m = Vec.try_new(i32, 1);
  match m {
    Ok(v) => {if count(i32, v) == 0 {return 42;} return -1;}
    Err(_) => {return 0;}
  }
}" 1 42 1
#guard runs "import std.memory.arena;
import std.collections.vec;
fn main = () -> i32 {
  let r = Arena.try_new(16);
  match r {
    Ok(a) => {
      let m = Vec.try_new(Owned(i32), 1);
      match m {Ok(v) => {
        let o = a.try_new(42);
        match o { Ok(x) => {
          let result = vec.try_push(v, x);
          let back = vec.pop(v);
          match back {Some(y) => {return y.read();} None => {return -4;}}
        } Err(_) => {return -3;} }
      } Err(_) => {return -2;}}
    }
    Err(_) => {return -1;}
  }
}" 3 42 3


-- stride 12，alignment 4。若误用 stride 作为对齐，第一次申请就会失败。
private def points := "import std.collections.vec;
struct Point { x: i32, y: i32, z: i32 } impl Copy for Point {}

fn main = () -> i32 {
    let r = Vec.try_new(Point, 1);
    match r {
        Ok(v) => {
            let p = Point(7, 14, 21);
            let a = vec.try_push(v, p);
            let b = vec.try_push(v, p);
            let item = vec.get(v, 1);
            match item {
                Some(q) => { return add(add(q.x, q.y), q.z); }
                None => { return -2; }
            }
        }
        Err(_) => { return -1; }
    }
}"
#guard runs points 2 42 2
#guard (runSource points true).toOption.any fun r =>
  r.events.contains "Request Buffer size=12 align=4" &&
  r.events.contains "Request Buffer size=24 align=4"
#guard rejects (points.replace "impl Copy for Point {}" "") "COPY"
#guard (runSource (withVec "return 0;" "i32" "16384")
  (target := {wordSize := .bits16})).toOption.any (·.value == -1)
#guard (runSource (withVec "return 0;" "i32" "16383")
  (target := {wordSize := .bits16})).toOption.any (·.value == 0)

-- 失败时只消耗待插入项。旧缓冲区容量、长度、值都不能变。
#guard runs (owned.replace "let old =" "if vec.len(v) != 1 {return -5;}
  if vec.capacity(v) != 1 {return -6;} let old =") 3 35 3
#guard runs (owned.replace "let top = vec.pop(v);" "let temp = v;
  let top = vec.pop(temp);") 4 7 4

#guard runs (withVec "let first = vec.try_push(v, 35);
  if vec.set(v, 1, 4) {return -2;}
  if vec.set(v, 0, 42) {
    let top = vec.pop(v);
    match top {Some(n) => {return n;} None => {return -3;}}
  } return -4;" "i32" "2") 1 42 1
#guard rejects (withVec "let x = heap.new(42); let ok = vec.set(v, 0, x);
  return 0;" "Owned(i32)") "COPY"

end Vectors

namespace SharedHandles
open Aggregates

private def scopeCase := include_str "../examples/rc.ac"
private def escaped := include_str "../examples/rc-return.ac"
private def moved := include_str "../examples/invalid/rc-moved.ac"
private def hidden := include_str "../examples/invalid/rc-private.ac"

-- 一个条目占用载荷和链表节点两份配额。查询会重建节点，不应把节点释放误计为载荷回收。
#guard Calls.oom scopeCase 1
#guard runs scopeCase 2 42 7
#guard runs escaped 2 42 6
#guard (checkSource escaped).toOption.any fun ps =>
  (Boundary.summarize ps "keep").needs == ["Alloc"] && (Boundary.summarize ps).needs == ["Alloc"]
#guard runs (scopeCase.replace "fn main" "fn value_size = x: i32 -> usize {0} fn main") 2 42 7

private def log (s : String) (limit : Nat) :=
  (runSource s true (heapLimit := some limit)).toOption.map fun out =>
    out.events.filter fun e =>
      ["Call rc_new","Call rc_share","Call rc_settle","F value","Return keep"].contains e

private def lifetime := #["Call rc_new","Call rc_share","Call rc_settle","Call rc_settle","F value"]
#guard log scopeCase 2 == some lifetime
#guard log escaped 2 == some #["Call rc_new","Call rc_share","Call rc_settle","Return keep",
  "Call rc_settle","F value"]

private def withHandle (body : String) (pre := "") :=
  "import std.runtime.rc; " ++ pre ++ mainFn
    ("let serial = 0; let pool = rc_runtime(serial); let a = rc_new(pool, 42); " ++ body)

#guard rejects moved "MOVED"
#guard rejects hidden "RC_PRIVATE"
#guard rejects (withHandle "let Strong(tag, id) = a; 0") "RC_PRIVATE"
#guard rejects (withHandle "let forged = Strong(1, 1); 0") "RC_PRIVATE"
#guard rejects (withHandle "let b = clone(a); 0") "RC_PRIVATE"
#guard rejects (withHandle "rc_settle(pool, a); 0") "PRIVATE"
#guard rejects (withHandle "let x: u8 = rc_count(pool, a); 0") "TYPE"
#guard rejects (withHandle "0" "struct Bad { bad: Strong } impl Copy for Bad {} ") "COPY"
#guard rejects (withHandle "let h = heap.new(a); 0") "PARENT"
#guard rejects (withHandle "pool = rc_runtime(serial); 0") "PARENT"
#guard rejects (withHandle "let x = heap.new(42); let h = rc_new(pool, x); 0") "TYPE"
#guard rejects (withHandle "let h = rc_new(pool, true); 0") "TYPE"
#guard rejects (withHandle "let w = Wrapper(a); 0" "struct Wrapper { nested: Strong } ") "RC_PRIVATE"
#guard rejects (escaped.replace " parent!(pool)" "") "PARENT"
#guard runs (withHandle "twice(pool, a, a)" "fn twice = (pool: mut RcRuntime, a: ref Strong, b: ref Strong) -> i32 {
  let x = rc_read(pool, a);
  let y = rc_read(pool, b);
  match x {
    Some(i) => { match y { Some(j) => { return i + j; } None => { return -1; } } }
    None => { return -2; }
  }
}") 2 84 4
#guard runs (withHandle "let b = pass(a); rc_count(pool, b)"
  "fn pass = h: Strong -> Strong { h } ") 2 1 3

-- 每一轮只归还该轮的增持。替换 Option 时也必须归还原活动载荷。
private def repeated := withHandle "let i = 0;
  while i < 200 {
    let b = rc_share(pool, a);
    if rc_count(pool, a) != 2 { return -3; }
    i = i + 1;
  }
  if rc_count(pool, a) != 1 { return -4; }
  42"
#guard (log repeated 2).any fun events =>
  (events.filter (· == "Call rc_settle")).size == 201 && (events.filter (· == "F value")).size == 1
private def overwrite := withHandle "let b = rc_share(pool, a);
  b = rc_share(pool, a);
  if rc_count(pool, a) != 2 { return -2; }
  42"
#guard runs overwrite 2 42 7
#guard log overwrite 2 == some #["Call rc_new","Call rc_share","Call rc_share",
  "Call rc_settle","Call rc_settle","Call rc_settle","F value"]

-- 错池返回 None，非活动载荷不得触发归还。
private def inactive := withHandle "let other = rc_runtime(serial);
  let missing = rc_share(other, a);
  42"
#guard runs inactive 2 42 2
#guard log inactive 2 == some #["Call rc_new","Call rc_share","Call rc_settle","F value"]

-- 替换成功臂中的凭证会先归还旧份额，原件仍能读到 35。
private def replace := "import std.runtime.rc;
fn main = () -> i32 {
    let serial = 0;
    let pool = rc_runtime(serial);
    let a = rc_new(pool, 35);
    let b = rc_new(pool, 7);
    let copy = rc_share(pool, a);
    match copy {
        None => { return -1; }
        Some(old) => {
            old = b;
            if rc_count(pool, a) != 1 { return -2; }
            let x = rc_read(pool, a);
            let y = rc_read(pool, old);
            match x {
                Some(i) => { match y { Some(j) => { return i + j; } None => { return -3; } } }
                None => { return -4; }
            }
        }
    }
}"
#guard runs replace 4 42 13
#guard log replace 4 == some #["Call rc_new","Call rc_new","Call rc_share","Call rc_settle",
  "Call rc_settle","F value","Call rc_settle","F value"]

-- 非末次归还不腾出配额。末次归还后下一个对象可以复用两份配额。
#guard Calls.oom (withHandle "{ let copy = rc_share(pool, a); } let b = rc_new(pool, 7); rc_count(pool, b)") 2
private def reuse := "import std.runtime.rc;
fn main = () -> i32 {
    let serial = 0;
    let pool = rc_runtime(serial);
    {
        let a = rc_new(pool, 35);
        { let copy = rc_share(pool, a); }
        if rc_count(pool, a) != 1 { return -1; }
    }
    let last = rc_new(pool, 42);
    let answer = rc_read(pool, last);
    match answer { Some(x) => { return x; } None => { return -2; } }
}"
#guard runs reuse 2 42 8
#guard log reuse 2 == some (lifetime ++ #["Call rc_new","Call rc_settle","F value"])
#guard result (scopeCase.replace "rc.new(pool, 42)" "rc.new(pool, -42)") == some (-42)

end SharedHandles

namespace Graphs
open Aggregates

private def demo := include_str "../examples/graph.ac"
private def holes := include_str "../examples/slotmap.ac"
private def privateGraph := include_str "../examples/invalid/graph-private.ac"
private def moved := include_str "../examples/invalid/graph-moved.ac"

-- 建图的第二块申请失败时，前一块由作用域清理。成功时复用同一槽，不再扩容。
#guard runs demo 0 (-1) 0
#guard runs demo 1 (-1) 1
#guard runs demo 2 42 2
#guard runs holes 1 42 1
#guard (runSource demo true (target := {wordSize := .bits16})).toOption.any (·.value == 42)
#guard (runSource demo true).toOption.any fun r =>
  (r.events.filter (· == "Buffer set index=1")).size == 2 &&
  (r.events.filter (·.startsWith "Buffer grow")).isEmpty
#guard rejects privateGraph "GRAPH_PRIVATE"
#guard rejects moved "MOVED"
#guard rejects (holes.replace "let x =" "map.free = 10; let x =") "SLOTMAP_PRIVATE"
#guard rejects (demo.replace "graph.remove(g, old)" "slotmap.remove(g.nodes, old)") "GRAPH_PRIVATE"

-- 同一旧 ID 在新节点已经占用原槽位后也不能删除节点或连接边。
#guard runs (demo.replace "let stale =" "let duplicate = graph.remove(g, old);
    match duplicate {Some(_) => {return -20;} None => {}}
    let rejected = graph.try_connect(g, a, old);
    match rejected {Ok(linked) => {if linked {return -21;}} Err(_) => {return -22;}}
    let stale =") 2 42 2

-- 初始容量一。触发一次节点扩容、两次边扩容，删除时保留末项换位后的非关联自环。
private def edges := "import std.experiments.collections.graph;

fn test = g: Graph -> a: NodeId -> b: NodeId -> i32 {
    let first = graph.try_connect(g, a, b);
    let tail = graph.try_connect(g, b, b);
    let loop = graph.try_connect(g, a, a);
    let back = graph.try_connect(g, b, a);
    if graph.edge_count(g) != 4 { return -1; }
    let dup = graph.try_connect(g, a, b);
    match dup { Ok(added) => { if added {return -2;} } Err(_) => {return -3;} }
    let val = graph.remove(g, a);
    match val {Some(old) => { if old != 35 {return -4;} } None => {return -5;} }
    if graph.edge_count(g) != 1 {return -6;}
    if graph.has_edge(g, b, b) {
        let old = graph.remove(g, a);
        match old {None => {} Some(_) => {return -7;}}
        let stale = graph.try_connect(g, b, a);
        match stale { Ok(added) => { if added {return -8;} } Err(_) => {return -9;} }
        let invalid = NodeId(100, 1);
        let missing = graph.try_connect(g, invalid, a);
        match missing { Ok(added) => { if added {return -10;} } Err(_) => {return -11;} }
        if graph.edge_count(g) == 1 {return 42;}
    }
    return -12;
}

fn main = () -> i32 {
    let made = Graph.try_new(1);
    match made {
        Ok(g) => {
            let first = graph.try_add(g, 35);
            let second = graph.try_add(g, 99);
            match first {
                Ok(a) => {
                    match second {
                        Ok(b) => { return test(g, a, b); }
                        Err(_) => { return -3; }
                    }
                }
                Err(_) => { return -2; }
            }
        }
        Err(_) => { return -1; }
    }
}"
#guard runs edges 3 42 5

-- 复用两个空槽后再扩容，失败时保留两个新值。
private def freeChain := "import std.experiments.collections.slotmap;
fn main = () -> i32 {
    let made = SlotMap.try_new(2);
    match made {
        Ok(map) => {
            let first = slotmap.try_insert(map, 5);
            let second = slotmap.try_insert(map, 7);
            let x = slotmap.remove(map, NodeId(0, 1));
            let y = slotmap.remove(map, NodeId(1, 1));
            let z = slotmap.remove(map, NodeId(1, 1));
            match z {Some(_) => {return -2;} None => {}}
            let n = slotmap.try_insert(map, 7);
            let m = slotmap.try_insert(map, 35);
            let out = slotmap.try_insert(map, 1);
            match out {Ok(_) => {return -3;} Err(_) => {}}
            let a = slotmap.get(map, NodeId(1, 2));
            let b = slotmap.get(map, NodeId(0, 2));
            match a {
                Some(left) => {
                    match b {Some(right) => {return left + right;} None => {return -4;}}
                }
                None => {return -5;}
            }
        }
        Err(_) => {return -1;}
    }
}"
#guard runs freeChain 1 42 1

-- 节点扩容失败后，已有节点和边都应保持有效。
private def failed := "import std.experiments.collections.graph;
fn main = () -> i32 {
    let made = Graph.try_new(1);
    match made {
        Ok(g) => {
            let added = graph.try_add(g, 42);
            let id = NodeId(0, 1);
            let link = graph.try_connect(g, id, id);
            let extra = graph.try_add(g, 7);
            match extra { Ok(_) => {return -2;} Err(_) => {} }
            if graph.has_edge(g, id, id) {
                let old = graph.remove(g, id);
                match old { Some(n) => { return n; } None => {} }
            }
            return -3;
        }
        Err(_) => {return -1;}
    }
}"
#guard runs failed 2 42 2

-- 边界夹具仅提高首个世代，仍用标准库源码中的删除、复用和退役逻辑。
private def nearLimit :=
  let source := include_str "../stdlib/experiments/collections/slotmap.ac"
  let seeded := (source.replace "NodeSlot(1, true, value, 0)" "NodeSlot(4294967294, true, value, 0)").replace
    "NodeId(length - 1, 1)" "NodeId(length - 1, 4294967294)"
  (seeded ++ "fn main = () -> i32 {
    let made = SlotMap.try_new(2);
    match made {
        Ok(map) => {
            let a = map.try_insert(1);
            let b = map.remove(NodeId(0, 4294967294));
            let c = map.try_insert(2);
            let d = map.remove(NodeId(0, 4294967295));
            match d { Some(n) => { if n != 2 {return -2;} } None => {return -3;} }
            let e = map.try_insert(3);
            match e {
                Ok(new) => { if new.index == 1 {return 42;} return -4; }
                Err(_) => {return -5;}
            }
        }
        Err(_) => { return -1; }
    }
}").replace "slotmap." "slotmap_"
#guard runs nearLimit 1 42 1

end Graphs

namespace ConditionalInterfaces
open Aggregates

private def exampleSrc := include_str "../examples/interfaces.ac"
private def needCopy := include_str "../examples/invalid/copy-required.ac"
private def pair := "import std.lang.contract; struct Pair(T) { left: T, right: T }
  impl Copy for Pair(T) restrict!(Copy, T) {} "

#guard result exampleSrc == some 42
#guard result (exampleSrc.replace "same(p, q)" "equal(p, q)") == some 42
#guard result (exampleSrc.replace "duplicate(p)" "Pair(21, 22)") == some 0
#guard result (exampleSrc.replace "same(p, q)" "same(Pair(p, p), Pair(q, q))") == some 42
#guard result ("import std.core.eq; " ++ mainFn
  "if equal(true, false) {return 0;} if equal(false, false) {return 42;} 0") == some 42
#guard result (pair ++ mainFn "let a = Pair(21, 21); let b = a; add(a.left, b.right)") == some 42
#guard result ("import std.lang.contract; struct P(T, U) { x: T, y: U } impl Copy for P(T, U) restrict!(Copy, T) restrict!(Copy, U) {} " ++
  mainFn "let a = P(42, true); let b = a; if a.y {return b.x;} 0") == some 42
#guard result ("struct Id(T) { x: i32 } impl Copy for Id(T) {} " ++
  mainFn "let a: Id(Owned(i32)) = Id(21); let b = a; add(a.x, b.x)") == some 42
#guard result ("import std.lang.contract; fn dup = x: T -> T restrict!(Copy, T) { x } " ++ mainFn "dup(42)") == some 42
#guard rejects needCopy "缺少实现 Copy Pair(Owned(i32))"
#guard runs (needCopy.replace "duplicate(p)" "p") 2 0 2
#guard rejects (needCopy.replace "duplicate(p)" "p; let r = p") "MOVED"
#guard rejects (exampleSrc.replace "import std.core.eq;" "interface Eq { fn equal: Self -> Self -> Bool; }")
  "缺少实现 Eq i32"
#guard rejects (pair ++ "impl Copy for Pair(i32) {} " ++ mainFn "0") "DUPLICATE"
#guard rejects (pair.replace "restrict!(Copy, T) {}" "restrict!(Copy, U) {}" ++ mainFn "0") "INTERFACE"
#guard rejects (pair.replace "restrict!(Copy, T) {}" "restrict!(Unknown, T) {}" ++ mainFn "0") "INTERFACE"
#guard rejects (pair.replace " restrict!(Copy, T)" "" ++ mainFn "0") "COPY"
#guard rejects ((pair.replace "import std.lang.contract;" "struct T {} impl Copy for T {} ").replace " restrict!(Copy, T)" "" ++ mainFn "0") "COPY"
#guard rejects ("struct X: Copy { x: i32 } " ++ mainFn "0") "impl Copy for X"
#guard rejects ("interface Copy {} impl Copy for Owned(i32) {} " ++ mainFn "0") "COPY"
#guard rejects ("impl Copy for Owned(i32) {} " ++ mainFn "0") "COPY"
#guard rejects ("impl Copy for i32 {} " ++ mainFn "0") "COPY"
#guard rejects ("struct X {} impl Copy for X { fn fake = () -> i32 { 0 } } " ++ mainFn "0") "COPY"
#guard rejects (pair.replace "Pair(T) restrict!(Copy, T)" "Pair(i32)" ++
  mainFn "let a = Pair(true, true); let b = a; let c = a; 0") "MOVED"
-- 两次直接调用共享一次方法特化，模板仍遵守实例预算。
private def twice := exampleSrc.replace "let q = duplicate(p);" "let q = p; if equal(p, q) { }"
  |>.replace "if same(p, q)" "if equal(p, q)"
#guard (runSource twice (limits := {instances := 1})).toOption.map (·.value) == some 42
#guard (checkSource exampleSrc (limits := {instances := 1})).toOption.isNone

end ConditionalInterfaces

namespace Reflection

-- 声明生成物可用预置模板，不能借此重入声明生成器或重置展开次数。
private def output := "import std.lang.reflect; import std.core.result;
  fn generate = f: Identifier -> Decl {
    return quote { fn #f = r: Result(i32, i32) -> Result(i32, i32) {
      let x = r.try!(); Ok(x)
    } };
  }
  generate!(fwd);
  fn main = () -> i32 {
    let r: Result(i32, i32) = Ok(42);
    match fwd(r) { Ok(x) => { return x; } Err(e) => { return e; } }
  }"
#guard (runSource output (limits := {expansions := 2})).toOption.map (·.value) == some 42
#guard Staging.denied output "LIMIT" {expansions := 1}
#guard rejects (output.replace "r.try!()" "generate!(fwd)") "REFLECT"
-- 后缀宏也不能绕过单声明边界。
#guard rejects (output.replace "let x = r.try!(); Ok(x)"
  "let x = r.try!(); Ok(x) } fn extra = () -> i32 { 0") "单个声明"

private def columnDecl := "import std.experiments.collections.ecs;
  struct Item { price: i32 } impl Copy for Item {}
  ecs!(Item, Items); fn main = () -> i32 { 0 }"
#guard result columnDecl == some 0
#guard rejects (columnDecl.replace "impl Copy for Item {}" "") "REFLECT"
#guard rejects (columnDecl.replace "price: i32" "") "REFLECT"

private def derived := include_str "../examples/derive.ac"
private def access := include_str "../examples/reflect.ac"
private def dog := include_str "../examples/oop.ac"
private def removed := dog.replace "impl Speak for Dog { fn speak = d: ref Dog -> i32 { 40 } }" ""

#guard result derived == some 42
#guard result (derived.replace "Point(20, 99)" "Point(21, 22)") == some 42
#guard result (derived.replace "Point(20, 99)" "Point(20, 22)") == some (-1)
#guard result (((derived.replace "Point { x: i32, y: i32 }" "Point(T) { x: T, y: T }").replace
  "derive!(Copy, Point);" "derive!(Copy, Point(i32));").replace "derive!(Eq, Point);" "derive!(Eq, Point(i32));") == some 42
#guard rejects (include_str "../examples/invalid/derive-owned.ac") "COPY"
#guard rejects (include_str "../examples/invalid/reflect-moved.ac") "MOVED"
#guard rejects (derived.replace "derive!(Eq, Point);" "derive!(Copy, Point);") "DUPLICATE"
#guard rejects (derived.replace "import std.core.eq;" "") "INTERFACE"
#guard rejects (derived.replace "derive!(Copy, Point);" "derive!(Copy, Missing);") "TYPE"

-- 同一个生成器实际运行向量的申请、写入、读取和隐式清理。L1 不需要堆。
#guard (runSource access (limits := {heap := 1}) (heapLimit := some 0)).toOption.map (·.value) == some 42
#guard result (access.replace "for item in fields_of(T)" "for item in fields") == some 42
#guard result (access.replace "vec.get(items, 0)" "vec.get(items, 1)") == some 7
#guard (checkSource access (limits := {heap := 0})).toOption.isNone
#guard rejects (access.replace "first_field!(Point)" "first_field!(Vec(i32))") "字段不公开"
#guard rejects (access.replace "let name = field.name" "let name = Identifier(1)") "REFLECT"
#guard rejects (access.replace "let fields = fields_of(T);" "let fields = fields_of(T); let bad = field_at(fields, 2);") "越界"
#guard rejects (access.replace "let fields = fields_of(T);" "let x = heap.new(1); let a = x; let b = x; let fields = fields_of(T);") "MOVED"
#guard (checkSource derived (limits := {steps := 1})).toOption.isNone
#guard (checkSource derived (limits := {tokens := 2})).toOption.isNone
#guard (checkSource derived (limits := {expansions := 1})).toOption.isNone

-- 生成器只能看到调用点之前的实现。返回的只有普通声明。
private def query := "import std.lang.reflect;
  struct P { x: i32 }
  fn test = T: Type -> Decl {
      if implements(T, Copy) { return quote {fn answer = () -> i32 {42}}; }
      quote {fn answer = () -> i32 {7}}
  }
  derive!(Copy, P); test!(P);
  fn main = () -> i32 { answer() }"
#guard result query == some 42
#guard result (query.replace "derive!(Copy, P); test!(P);" "test!(P); derive!(Copy, P);") == some 7
#guard rejects (query.replace "answer()" "fields_of(42)") "找不到函数 fields_of"
#guard rejects (query.replace "test!(P);" "test!(P); test!(P);") "DUPLICATE"
#guard rejects (query.replace "if implements" "let v = foreign_api(); if implements") "UNBOUND"
-- 和手写同名实现对照完整调用、移交和释放轨迹。
private def manual := ((dog.replace "import std.lang.oop;" "").replace
  "inherit!(Dog, base, Speak);" "").replace "inherit!(Dog, base, Age);"
    "impl Age for Dog { fn age = self: ref Dog -> i32 { age(self.base) } }"
  |>.replace "add(x.speak(), x.age())" "add(speak(x), age(x))"
#guard (runSource dog true).toOption == (runSource manual true).toOption
#guard result removed == some 3
#guard result (dog.replace "add(x.speak(), x.age())" "add(speak(x), age(x))") == some 42
#guard rejects (dog.replace "base, Age" "missing, Age") "REFLECT"
#guard rejects (dog.replace "fn age: ref Self -> i32" "fn age: ref Self -> i32 -> i32"
  |>.replace "age = a: ref Animal -> i32" "age = a: ref Animal -> b: i32 -> i32") "REFLECT"
#guard (runSource dog true (heapLimit := some 1)).toOption.any fun r =>
  r.value == 42 && r.events.contains "Call #impl[Speak,Dog].speak" &&
  !r.events.contains "Call #impl[Speak,Animal].speak" &&
  r.events.contains "Call #impl[Age,Dog].age" && r.events.contains "Call #impl[Age,Animal].age" &&
  (r.events.filter (fun s => s.startsWith "F " && s != "F heap")).size == 1

end Reflection

namespace SlotTests

-- CLI 走普通写回。共享借读期间不能拿它冒充原子操作。
private def swap := include_str "../examples/slot-swap.ac"
private def busy := include_str "../examples/invalid/slot-busy.ac"

#guard result swap == some 42
#guard result (swap.replace "heap.new(42)" "heap.new(29)") == some 29
#guard result (swap.replace "heap.new(12)" "heap.new(19)") == some 0
#guard rejects busy "TASK_BUSY"
#guard (runSource (busy.replace "let old" "join(reader); let old")
  (grants := ["Thread"])).toOption.any (·.value == 42)

-- 单态平台句柄装进普通泛型记录。这里只测封装与交接，不提供交换指令。
private def wrapper := include_str "../examples/slot-handle.ac"
#guard (runSource wrapper true).toOption.any fun r =>
  r.value == 42 && (r.events.filter (· == "FFI unregister")).size == 1
#guard rejects (wrapper.replace "read_key(other.key)" "read_key(slot.key)") "MOVED"
#guard rejects (wrapper.replace "let other =" "let other: Atomic(i32) =") "TYPE"
#guard rejects (wrapper.replace "fn make" "impl Copy for Atomic(Owned(i32)) {} fn make") "COPY"

-- 普通外部声明仍不能凭一个签名换出 Owned。
#guard rejects (wrapper.replace "struct Atomic(T)"
  "extern \"C\" fn swap: (shared Key, move Owned(i32)) -> Owned(i32) mock swap;
   struct Atomic(T)") "不支持的返回类型 Owned(i32)"

-- 给同一记录加上标准库的字段封装后，拒绝库外构造与拆读。
private def privateError (src : String) : Bool :=
  match (do
    let m ← Stage.prepare src
    compile {m with privateFields := [("Atomic","atomic")]}) with
  | .error err => err.contains "ATOMIC_PRIVATE"
  | .ok _ => false

#guard privateError wrapper
private def probe := "extern \"C\" struct Key { release close; }
  extern \"C\" fn close: (move Key) -> () mock release;
  extern \"C\" fn read_key: (shared Key) -> i32 mock read;
  struct Atomic(T) { key: Key }
  fn peek = x: Atomic(Owned(i32)) -> i32 { read_key(x.key) }
  fn main = () -> i32 { 0 }"
#guard result probe == some 0
#guard privateError probe

end SlotTests

namespace ReleaseTests

private def source := include_str "../examples/release.ac"
private def manual := include_str "../examples/invalid/release-manual.ac"

private def run (src : String) :=
  (runSource src true (grants := ["Audio","Thread"])).toOption

private def calls (src : String) : Option (List String) :=
  (run src).map fun r => r.events.toList.filter fun e =>
    e.startsWith "Call #impl[Release," || e.startsWith "FFI "

private def hook := "Call #impl[Release,Audio].release"
#guard rejects source "CAPABILITY"
#guard (Api.snapshot source).toOption.any fun api =>
  api.exports.any fun f => f.name == "play" && f.capabilities == ["Alloc","Audio"] &&
    f.trusted == ["handoff"]
#guard (run source).any fun r =>
  r.value == 42 && r.events.toList.filter (·.startsWith "F ") ==
    ["F scratch","F samples","F handoff","F scratch","F heap"]
#guard calls source == some [hook,hook,"FFI handoff"]
#guard calls (source.replace "make(0)" "make(1)") == some [hook,"FFI handoff",hook,"FFI handoff"]
#guard rejects (source.replace "handoff(samples);" "handoff(samples); handoff(samples);") "MOVED"
#guard rejects manual "RELEASE"
#guard rejects (manual.replace "release(p);" "let Packet(x) = p;") "RELEASE"
#guard rejects (manual.replace "release(p);" "let box = heap.new(p);") "RELEASE"
private def valid := manual.replace "release(p);" ""
#guard rejects (valid.replace "impl Release" "impl Copy for Packet {} impl Release") "RELEASE"
#guard rejects (valid.replace "-> () { () }" "-> i32 { 42 }") "INTERFACE"
#guard rejects (valid.replace "-> () { () }" "-> () { let again = self; () }") "RELEASE"

private def packet := (manual.splitOn "fn main").head!
private def mk := "let p = Packet(heap.new(42)); "
private def packetHook := "Call #impl[Release,Packet].release"
#guard calls (packet ++ mainFn (mk ++ "let q = p; 42")) == some [packetHook]
#guard calls (packet ++ "fn pass = x: Packet -> Packet { x }" ++
  mainFn (mk ++ "p = pass(p); pass(p); 42")) == some [packetHook]
#guard calls (packet ++ mainFn ("let i = 0; while i < 2 { " ++ mk ++
  "i = add(i, 1); if i == 1 { continue; } break; } 42")) == some [packetHook,packetHook]
#guard calls (packet ++ "struct Outer { p: Packet }
  impl Release for Outer { fn release = self: Outer -> () { () } }" ++
  mainFn (mk ++ "let obj = Outer(p); 42")) == some ["Call #impl[Release,Outer].release",packetHook]
#guard rejects ("import std.concurrency.task; " ++ packet ++ "fn work = n: i32 -> i32 { n }" ++
  mainFn (mk ++ "let reader = spawn(work, p.payload); p = Packet(heap.new(1)); 0")) "TASK_BUSY"

private def choice := "import std.core.result; " ++ packet ++
  "fn build = ok: Bool -> Result(Packet, i32) {
     if ok { " ++ mk ++ "return Ok(p); } Err(7)
   }"
#guard calls (choice ++ mainFn "let r = build(false); 42") == some []
#guard calls (choice ++ mainFn "let r = build(true); r = build(false); 42") == some [packetHook]
#guard calls (choice ++ mainFn "let r = build(false); r = build(true); 42") == some [packetHook]
#guard calls (choice ++ mainFn "let r = build(true); match r {
  Ok(item) => { let moved = item; return 42; } Err(e) => { return e; } }") == some [packetHook]

-- 仅成功路径上的绑定取得 Packet，传播 Err 时不能对空槽执行 Release。
private def bindPacket := choice ++
  "fn use = ok: Bool -> Result(i32, i32) { let p = build(ok).try!(); Ok(42) } " ++
  mainFn "let r = use(true); match r { Ok(n) => { return n; } Err(e) => { return e; } }"
#guard calls bindPacket == some [packetHook]
#guard calls (bindPacket.replace "use(true)" "use(false)") == some []

#guard rejects (valid.replace "-> () { () }" "-> () { self = Packet(heap.new(7)); () }") "RELEASE"

#guard calls "import std.core.release;
extern \"C\" struct Device { release close_device; }
extern \"C\" fn open: () -> Device mock open 7;
extern \"C\" fn close_device: (move Device) -> () mock release;
extern \"C\" fn stop: (shared Device) -> i32 mock read;
struct Speaker { device: Device, buf: Owned(i32) }
impl Release for Speaker {
    fn release = self: Speaker -> () {
        stop(self.device);
        ()
    }
}
fn main = () -> i32 {
    let dev = open();
    let b = heap.new(42);
    let s = Speaker(dev, b);
    s.buf.read()
}" == some ["FFI open","Call #impl[Release,Speaker].release","FFI stop","FFI close_device"]

#guard calls "import std.core.release;
import std.concurrency.task;
struct Worker { h: Task }
impl Release for Worker { fn release = self: Worker -> () { () } }
fn go = x: i32 -> i32 { x }
fn main = () -> i32 {
    let a = heap.new(42);
    let t = spawn(go, a);
    let w = Worker(t);
    42
}" == some ["FFI spawn","Call #impl[Release,Worker].release","FFI wait_task"]

-- 带弱编号的外层对象可自定义清理。销毁 Holder 不改变强份额。
#guard (run "import std.runtime.rc;
import std.core.release;
struct Holder { key: Weak, buf: Owned(i32) }
impl Release for Holder {
    fn release = self: Holder -> () { () }
}
fn main = () -> i32 {
    let serial = 0;
    let pool = rc_runtime(serial);
    let a = rc_new(pool, 42);
    {
        let key = rc_weak(a);
        let held = Holder(key, heap.new(7));
    }
    if rc_count(pool, a) != 1 { return -1; }
    let answer = rc_read(pool, a);
    match answer { Some(x) => { return x; } None => { return -2; } }
}").any (·.value == 42)

-- 借给闭包的完整对象先归还，再由原位置调用一次用户的 Release。
private def captured := "import std.core.release;
extern \"C\" fn handoff: (move Owned(i32)) -> () with Audio mock consume;
struct Audio { n: i32, buf: Owned(i32) }
impl Release for Audio { fn release = self: Audio -> () { let Audio(n, buf) = self; handoff(buf); () } }
fn step = a: mut Audio -> k: i32 -> () { a.n = add(a.n, k); a.buf.write(add(a.buf.read(), k)); () }
fn main = () -> i32 { let a = Audio(1, heap.new(7)); let f = step(a); f(17); 42 }"
#guard calls captured == some [hook,"FFI handoff"]
#guard (run captured).any fun r => r.events.toList.filter (·.startsWith "F ") == ["F handoff","F heap"]

end ReleaseTests

namespace ScopedReleaseTests

private def demo := include_str "../examples/release-route.ac"

private def trial (s : String) (grants : List String := []) : Check Output := do
  let ps ← ScopedRelease.checkSource s ⟨"sample","issue","settle"⟩ grants
  interpret ps true (grants := grants)

-- 仅生成的归还调用需要 Audio。不能复用生成前的授权结果。
#guard result demo == some 1
#guard match trial demo with
  | .error e => e.contains "CAPABILITY" && e.contains "Audio"
  | .ok _ => false
#guard (trial demo ["Audio"]).toOption.any fun r =>
  r.value == 0 && r.events.toList.filter (fun e => e == "Call settle" || e.startsWith "FFI ") ==
    ["Call settle","FFI handoff"]

-- 交出去的是旧凭证。清理期间新建的资源仍须独立回收。
private def fresh := demo.replace "handoff(item);" "let fresh = heap.new(19); handoff(item);"
#guard (trial fresh ["Audio"]).toOption.any fun r =>
  r.events.toList.filter (fun e => ["Call settle","FFI handoff","F fresh","Return settle"].contains e) ==
    ["Call settle","FFI handoff","F fresh","Return settle"]

private def readOnly := (demo.replace "p: mut Pool, h" "p: ref Pool, h").replace "p.count = 0;" ""
#guard result readOnly == some 1
#guard match trial readOnly ["Audio"] with
  | .error e => e.contains "RELEASE_ROUTE"
  | .ok _ => false

end ScopedReleaseTests

namespace ParameterTests

open Aggregates

-- 相同的函数体，签名决定在哪个位置写入。声明与调用均不依赖是否再次使用实参。
private def inc (modifier : String) := "fn inc = x: " ++ modifier ++
  "i32 -> () { x = add(x, 1); () } " ++ mainFn "let n = 41; inc(n); n"
#guard result (inc "") == some 41
#guard result (inc "mut ") == some 42
#guard rejects (inc "ref ") "ACCESS"
#guard rejects "struct Bad { x: ref i32 } fn main = () -> i32 { 0 }" "PARAM"
#guard rejects "fn bad = x: i32 -> mut i32 { x } fn main = () -> i32 { 0 }" "PARAM"
#guard rejects "interface Read { fn read: ref Self -> i32; }
  impl Read for i32 { fn read = x: mut i32 -> i32 { x } } fn main = () -> i32 { 0 }" "INTERFACE"
#guard result "fn swap = (x: mut i32, y: mut i32) -> () { let t = x; x = y; y = t; () }
  fn main = () -> i32 { let a = 10; let b = 42; swap(a, b); a }" == some 42
#guard rejects "fn probe = x: ref i32 -> y: mut i32 -> i32 { y = 0; x }
  fn main = () -> i32 { let n = 42; probe(n, n) }" "ALIAS"
#guard rejects "fn probe = x: mut i32 -> y: ref i32 -> i32 { x = 0; y }
  fn main = () -> i32 { let n = 42; probe(n, n) }" "ALIAS"
#guard rejects "fn write_it = x: mut i32 -> () { x = 0; () }
  fn read_it = y: ref i32 -> () { write_it(y); () } fn main = () -> i32 { 42 }" "ACCESS"

private def peek := "fn peek = a: Owned(i32) -> i32 { a.read() } "
#guard runs (peek ++ mainFn "let a = heap.new(42); peek(a)") 1 42 1
#guard rejects (peek ++ mainFn "let a = heap.new(42); let x = peek(a); a.read()") "MOVED"
#guard runs (peek.replace "a: Owned" "a: ref Owned" ++
  mainFn "let a = heap.new(42); let x = peek(a); a.read()") 1 42 1
#guard rejects "fn bad = a: ref Owned(i32) -> () { a.write(42); () } fn main = () -> i32 { 0 }" "ACCESS"
#guard rejects "fn bad = a: mut Owned(i32) -> Owned(i32) { a } fn main = () -> i32 { 0 }" "BALANCE"
#guard runs "import std.core.result;
  fn edit = x: mut Owned(i32) -> Result(i32, i32) { x = heap.new(42); return Err(1); }
  fn main = () -> i32 { let a = heap.new(7); let r = edit(a); a.read() }" 2 42 2
#guard rejects "import std.core.result;
  fn bad = x: mut Owned(i32) -> Result(i32, Owned(i32)) { return Err(x); }
  fn main = () -> i32 { 0 }" "BALANCE"

-- 没有堆字段的 Move 结构同样有原绑定，Copy 结构的字段修改遵循形参模式。
private def point := "struct Point { x: i32 } fn get = p: Point -> i32 { p.x } " ++
  mainFn "let a = Point(42); let b = get(a); a.x"
#guard rejects point "MOVED"
#guard result (point.replace "p: Point" "p: ref Point") == some 42
#guard rejects "struct Point { x: i32 }
  fn use = p: Point -> n: i32 -> i32 { add(p.x, n) }
  fn main = () -> i32 { let a = Point(40); let f = use(a); let b = f(1); f(2) }" "MOVED"
#guard result "fn use = n: i32 -> x: ref i32 -> i32 { add(n, x) }
  fn main = () -> i32 { let a = 40; let f = use(2); f(a) }" == some 42
private def setPoint := "struct Point { x: i32, y: i32 } impl Copy for Point {}
  fn set = p: mut Point -> () { p.x = 40; () } " ++ mainFn "let p = Point(0, 2); set(p); add(p.x, p.y)"
#guard result setPoint == some 42
#guard result (setPoint.replace "mut " "") == some 2
#guard rejects (setPoint.replace "mut " "ref ") "ACCESS"

private def step := "fn step = x: mut Owned(i32) -> k: i32 -> i32 {
  x.write(add(x.read(), k)); x.read() } "
private def captureBlock (body : String) := step ++ mainFn
  ("let a = heap.new(7); { let f = step(a); " ++ body ++ " } a.read()")
#guard runs (captureBlock "") 1 7 1
#guard runs (captureBlock "let g = f; let u = g(20); let v = g(15);") 1 42 1
#guard runs (captureBlock "let a = 0; let u = f(35);") 1 42 1
#guard rejects (captureBlock "let r = a.read();") "CAPTURE_BUSY"
#guard rejects (captureBlock "let b = clone(f);") "CLONE"
#guard rejects ((captureBlock "").replace "mut " "") "SCOPE"
#guard rejects (include_str "../examples/invalid/capture-ref.ac") "CAPTURE_REF"
#guard rejects (step ++ "fn escape = x: mut Owned(i32) -> (i32 -> i32) { let f = step(x); f } " ++
  mainFn "0") "CAPTURE_ESCAPE"
#guard runs (step ++ "fn adjust = x: mut Owned(i32) -> () {
  let f = step(x); let r = f(35); if r == 42 { return (); } () } " ++
  mainFn "let a = heap.new(7); adjust(a); a.read()") 1 42 1
#guard runs (step ++ mainFn "let a = heap.new(7); while true {
  let f = step(a); let r = f(35); break; } a.read()") 1 42 1
private def scalarStep := "fn step = x: mut i32 -> k: i32 -> i32 { x = add(x, k); x } "
#guard result (scalarStep ++ mainFn "let a = 7; while a < 42 {
  let f = step(a); let r = f(35); continue; } a") == some 42
#guard rejects (scalarStep ++ mainFn "let f = step(7); f(35)") "ARG"
#guard rejects (scalarStep ++ "fn bad = a: ref i32 -> () { let f = step(a); () } " ++ mainFn "0") "ACCESS"
#guard runs "struct Audio { n: i32, buf: Owned(i32) }
fn step = a: mut Audio -> k: i32 -> () { a.n = add(a.n, k); a.buf.write(add(a.buf.read(), k)); () }
fn main = () -> i32 { let a = Audio(1, heap.new(7)); { let f = step(a); f(17); } add(a.n, a.buf.read()) }" 1 42 1

#guard runs "fn step = a: mut i32 -> b: mut Owned(i32) -> x: i32 -> () {
  a = add(a, x); b.write(add(b.read(), x)); () }
  fn main = () -> i32 { let a = 1; let b = heap.new(7); { let g = step(a, b); g(17); }
    add(a, b.read()) }" 1 42 1

end ParameterTests

namespace DeclarationTests

private def injected := include_str "../examples/inject.ac"

-- 两份词法绑定、写回和清理必须与显式传参的执行轨迹完全一致。
private def explicitCalls := "
  struct Counter { cell: Owned(i32) }
  fn bump = counter: mut Counter -> n: i32 -> i32 {
    counter.cell.write(add(counter.cell.read(), n));
    counter.cell.read()
  }
  fn step = counter: mut Counter -> i32 { bump(counter, 1) }
  fn main = () -> i32 {
    let counter = Counter(heap.new(39));
    let first = step(counter);
    {
      let counter = Counter(heap.new(6));
      let inner = step(counter);
      if inner != 7 { return -1; }
    }
    if first != 40 { return -2; }
    bump(counter, 2)
  }"

#guard result injected == some 42
#guard (runSource injected true).toOption == (runSource explicitCalls true).toOption
#guard result (injected.replace "inner != 7" "inner != 8") == some (-1)
#guard rejects (injected.replace "let counter = Counter(heap.new(39));" "") "TYPE"
#guard rejects (injected.replace "let inner" "let gone = counter; let inner") "MOVED"
#guard rejects (injected.replace "fn bump = " "fn bump = counter: mut Counter -> ") "DUPLICATE"
#guard rejects (injected.replace "let first" "let closure = step; let first") "REFLECT"
#guard rejects (((injected.replace "fn bump = " "fn bump = other: mut Counter -> ").replace
  "bump(1)" "bump(counter, 1)").replace "bump(2)" "bump(counter, 2)") "ALIAS"
#guard (checkSource injected (limits := {tokens := 4})).toOption.isNone
#guard (checkSource injected (limits := {steps := 4})).toOption.isNone

-- 原有声明、局部函数值和另一作用域中的同名调用都不能被误改。
#guard result "import std.lang.di;
fn base = n: i32 -> i32 { add(1, n) }
inject!(value, i32);
fn read = () -> i32 { value }
fn main = () -> i32 {
    let value = 35;
    let x = read();
    { let read = base; return add(x, read(6)); }
}" == some 42
#guard result "import std.lang.di;
  fn inc = x: i32 -> i32 { add(x, 1) }
  inject!(val,i32);
  fn read = () -> i32 { val }
  fn apply = read: (i32 -> i32) -> i32 { read(val) }
  fn main = () -> i32 { let val = 41; apply(inc) }" == some 42
#guard result "import std.lang.di;
  inject!(k,i32);
  fn addk = n: i32 -> i32 { add(n, k) }
  fn main = () -> i32 { let k = 1; addk(addk(40)) }" == some 42

private def chained := "import std.lang.di;
inject!(x,i32);
inject!(y,i32);
fn both = () -> i32 { add(x, y) }
fn main = () -> i32 {
    let x = 35;
    let y = 7;
    both()
}"
#guard result chained == some 42
#guard (checkSource chained (limits := {expansions := 1})).toOption.isNone

private def contract := "import std.lang.di;
import std.lang.contract;
inject!(z,i32);
pub fn plus = x: i32 -> i32 requires!(x > 0) { add(z, x) }
fn main = () -> i32 {
    let z = 35;
    plus(0)
}"
#guard rejects contract "LIR"
#guard result (contract.replace "plus(0)" "plus(7)") == some 42

-- 独立于 DI 的声明变换。保留 struct、函数头和参数，替换选中的函数体。
private def rewrite := "import std.lang.reflect;
  fn answer = source: Decls -> Decls {
    let out = quote {};
    for d in declarations_of(source) {
      match d {
        Function(f) => {
          let head = f.head;
          let params = f.params;
          let result = f.result;
          let body = f.body;
          if name_is(f.name, quote { get }) { body = quote { { 42 } }; }
          out = quote { #out #head #params -> #result #body };
        }
        Other(raw) => { out = quote { #out #raw }; }
      }
    }
    out
  }
  answer!();
  struct Box { value: i32 }
  fn get = x: Box -> i32 { x.value }
  fn main = () -> i32 { let b = Box(1); get(b) }"
#guard result rewrite == some 42
#guard rejects (rewrite.replace "{ 42 }" "{ true }") "TYPE"
#guard rejects (rewrite.replace "let out = quote {};" "let bad = Decls(0); let out = quote {};") "REFLECT"
#guard rejects (rewrite.replace "let out = quote {};"
  "let view = declarations_of(source); let bad = decl_at(view, 3); let out = quote {};") "越界"

end DeclarationTests

namespace BodyViewTests

-- 用视图重新生成直线程序，连续两次展开也不能捕获上一步的局部名。
private def rebuild := "import std.lang.reflect;
fn rebuild = source: Decls -> Decls {
    let out = quote {};
    for d in declarations_of(source) {
        match d {
            Function(f) => {
                let head = f.head;
                let params = f.params;
                for p in parameters_of(f.raw) {
                    if syntax_is(p.ty, quote { i32 }) {} else { return reflect_error(); }
                }
                let code = quote {};
                for s in statements_of(f.body) {
                    for e in expressions_of(s) {
                        let dst = e.target;
                        let op = e.op;
                        let args = e.args;
                        if e.call {
                            code = quote { #code let #dst = #op(#args); };
                        } else {
                            code = quote { #code let #dst = #op; };
                        }
                    }
                    let result = s.result;
                    if s.returns {
                        code = quote { #code return #result; };
                    } else {
                        let x = s.binding;
                        code = quote { #code let #x = #result; };
                    }
                }
                out = quote { #out #head #params -> i32 { #code } };
            }
            Other(_) => { return reflect_error(); }
        }
    }
    out
}
rebuild!();
fn calc = x: i32 -> i32 { let y = add(x, -1); add(add(y, 2), 1) }
fn start = () -> i32 { 40 }
fn main = () -> i32 { calc(start()) }"
#guard result rebuild == some 42
#guard result (rebuild.replace "rebuild!();" "rebuild!(); rebuild!();") == some 42
#guard rejects (rebuild.replace "x: i32" "x: mut i32") "按值形参"
#guard rejects (rebuild.replace "x: i32" "(x: i32)") "未分组"
#guard rejects (rebuild.replace "let y =" "if true { return 0; } let y =") "语句视图"
#guard rejects (rebuild.replace "let y =" "let y: i32 =") "语句视图"
#guard rejects (rebuild.replace "add(x, -1)" "x - 1") "表达式视图"
#guard rejects (rebuild.replace "let code =" "let bad = parameter_at(parameters_of(f.raw), 1); let code =") "越界"
#guard rejects (rebuild.replace "let code =" "let bad = statement_at(statements_of(f.body), 2); let code =") "越界"
#guard rejects (rebuild.replace "let dst =" "let bad = expression_at(s.steps, 9); let dst =") "越界"
#guard rejects (rebuild.replace "let code =" "let bad = Statements(0, 0); let code =") "REFLECT"

end BodyViewTests

namespace RuntimeTests

-- 仅引入正式 Release 契约。其余声明从库源码复原，保留对错误实现的对照。
private def standalone (src : String) : String :=
  (((src.replace "import std.runtime.identity;" "").replace "import std.core.option;" "").replace "import std.core.release;" "").replace "pub fn " "fn "

private def runtime :=
  "import std.core.release;\n" ++
  (include_str "../stdlib/core/option.ac") ++ "\n" ++
  standalone (include_str "../stdlib/runtime/identity.ac") ++ "\n" ++
  standalone (include_str "../stdlib/runtime/tracing.ac") ++ "\n" ++
  -- 复原的源码不处在标准库命名空间，限定入口在这里也要换成普通标识符。
  standalone ((include_str "../stdlib/runtime/rc.ac").replace "pub fn rc." "pub fn api_rc_")
private def counted := include_str "../examples/runtimes/rc.ac"
private def traced := include_str "../examples/runtimes/gc.ac"

#guard result (runtime ++ counted) == some 42
#guard result (runtime ++ traced) == some 42
#guard result (runtime ++ (include_str "../examples/runtimes/mixed.ac")) == some 42

-- 错误实现仍可通过资源检查。样例必须能观察到错池、漏增持和漏掉一条出边。
#guard result ((runtime.replace "serial = serial + 1;" "serial = 1;") ++ counted) == some (-1)
#guard result ((runtime.replace "RcQuery(key.id, 1, false, 0, 0)" "RcQuery(key.id, 0, false, 0, 0)") ++ counted) == some (-16)
#guard result ((runtime.replace "q.right = right;" "q.right = 0;") ++ traced) == some (-9)

private def several := (include_str "../examples/multi-root.ac").replace "import std.runtime.tracing;" ""
private def weak := (include_str "../examples/counted-weak.ac").replace "import std.runtime.rc;" ""
#guard result (runtime ++ several) == some 42
#guard result (runtime ++ weak) == some 42
-- 验证根链时如果提前标记，即使拒绝了错池根，下一次清空也会遗留对象。
#guard result ((runtime.replace "let valid = gc_read(pool, h);"
  "if pool.tag == h.tag { gc_mark(pool, h.id); } let valid = gc_read(pool, h);") ++ several) == some (-13)
-- 删掉自动减持，弱读取的值仍然正确，但临时份额会留在池里。
#guard result ((runtime.replace "rc_decrement(pool, h.tag, h.id);" "") ++ weak) == some (-4)
#guard rejects (runtime ++ "fn main = () -> i32 {
   let serial = 0;
   let p = rc_runtime(serial);
   let h = rc_new(p, 42);
   let back = rc_return(p, h);
   rc_count(p, h)
}") "MOVED"

private def automatic :=
  (include_str "../examples/counted-scope.ac").replace "import std.runtime.rc;" ""
#guard result (runtime ++ automatic) == some 42
-- 移除自动归还的计数更新，左池保留额外份额。即使最终整池清理也无法冒充成功。
#guard result ((runtime.replace "rc_decrement(pool, h.tag, h.id);" "") ++ automatic) == some (-3)

-- 忽略整个 Option 时只归还活动的 Some 载荷。
#guard result (runtime ++ "fn main = () -> i32 {
    let serial = 0;
    let pool = rc_runtime(serial);
    let first = rc_new(pool, 42);
    { let copy = rc_share(pool, first); }
    rc_count(pool, first)
}") == some 1

end RuntimeTests

namespace C11Tests

-- 默认构建只检查生成与拒绝。实际编译运行见 Tests/Checks/CheckC11.lean 和 Tests/Checks/CheckHost.lean。
private def emit (source : String) := (checkSource source).bind (fun ps => C11.emit ps)

private def hosted (source : String) (grants := ["IO","Audio","Thread"]) : Check String := do
  let (m,ps) ← checkModule source (grants := grants)
  C11.emit ps (some m) m.libraries

private def tasks (source : String) : Check String := do
  let (m,ps) ← checkModule source (grants := ["Thread"])
  C11.emit ps (libraries := m.libraries)

#guard (emit (include_str "../examples/move.ac")).toOption.any fun c =>
  c.contains "int main(void)" && c.contains " = ac_new(" && c.contains "ac_free(r" &&
  c.contains "ac_check(" && !c.contains "ac_div("
#guard (emit (include_str "../examples/control-flow.ac")).toOption.any fun c =>
  c.contains "for (;;)" && c.contains "continue;" && c.contains "break;"
#guard (emit (include_str "../examples/capture.ac")).toOption.any fun c =>
  c.contains "int64_t **out" && c.contains "*out1 = r1;"
#guard (emit (include_str "../examples/invalid/moved.ac")).toOption.isNone
#guard (emit (include_str "../examples/invalid/clamp.ac")).toOption.isNone
#guard (emit (include_str "../examples/ffi-generated.ac")).toOption.isNone
#guard (hosted (include_str "../examples/ffi-generated.ac") []).toOption.isNone
#guard (hosted (include_str "../examples/ffi-generated.ac")).toOption.any fun c =>
  c.contains "accord_host_read_input(void);" && c.contains "result = accord_host_read_input();"
#guard (hosted (include_str "../examples/ffi-device.ac")).toOption.any fun c =>
  c.contains "accord_host_close_device(r" && c.contains "FFI_NULL"
#guard (hosted (include_str "../examples/ffi-layout.ac")).toOption.any fun c =>
  c.contains "sizeof(accord_record_Frame) == 5" && c.contains "offsetof(accord_record_Frame, value) == 1"
#guard (hosted (include_str "../examples/ffi-serial.ac")).toOption.any fun c =>
  c.contains "accord_host_twice(ac_step" && c.contains "void *opaque"
#guard (hosted (include_str "../examples/tasks.ac")).toOption.isNone
#guard (tasks (include_str "../examples/tasks.ac")).toOption.any fun c =>
  c.contains "ac_task_start(v1, r2, NULL)" && c.contains "ac_drop(ac_task_wait(r" &&
  c.contains "ac_value answer = ac_task_wait(r1)" && !c.contains "ac_apply("
#guard (tasks (include_str "../examples/task-owned.ac")).toOption.any fun c =>
  c.contains "ac_task_start(v1, r2, r2)"
#guard (tasks "import std.concurrency.task; fn main = () -> i32 { 42 }").toOption.any fun c =>
  !c.contains "ac_thread_start("
#guard (tasks (include_str "../examples/task-failure.ac")).toOption.isNone
#guard (hosted (include_str "../examples/task-failure.ac")).toOption.any fun c =>
  c.contains "ac_thread_start(" && c.contains "accord_host_can_start(void);"
#guard (tasks (include_str "../examples/invalid/task-busy.ac")).toOption.isNone
#guard (hosted "extern \"C\" fn ac_task_start: () -> i32 mock const 42;
   fn main = () -> i32 { ac_task_start() }").toOption.any fun c =>
  c.contains "accord_host_ac_task_start(" && !c.contains "AC_WITH_TASKS 1"
#guard (hosted (include_str "../examples/invalid/ffi-moved.ac")).toOption.isNone
#guard (emit (include_str "../examples/curry.ac")).toOption.any fun c =>
  c.contains "ac_apply(" && c.contains "ac_adapter"
#guard (emit (include_str "../examples/owned-list.ac")).toOption.any fun c =>
  c.contains "ac_open(r" && c.contains "ac_seal(r" && c.contains "ac_free(r"
#guard (emit (include_str "../examples/mut-swap.ac")).toOption.any fun c =>
  c.contains "ac_slot *result" && c.contains "*out1 = r1;"

end C11Tests

namespace ParenthesizedCalls

-- 只改调用边界。分组参数不能通过多次调用补齐。
private def pairFn := "fn pair = (x: i32, y: i32) -> i32 { x + y } "
#guard result (addFn ++ mainFn "add(1)(41)") == some 42
#guard result (pairFn ++ mainFn "pair(1, 41)") == some 42
#guard rejects (pairFn ++ mainFn "pair(1)(41)") "ARITY"
#guard rejects (addFn ++ mainFn "add 1 41") "读到 '1'"

private def point := "struct Point { x: i32, y: i32 } " ++
  mainFn "let p = Point(40, 2); let Point(x, y) = p; x + y"
private def option := "import std.core.option; " ++ mainFn
  "let v: Option(i32) = Some(42); match v { Some(x) => {return x;} None => {return 0;} }"

#guard result point == some 42
#guard rejects (point.replace "Point(x, y)" "Point x y") "读到 'x'"
#guard result option == some 42
#guard rejects (option.replace "Option(i32)" "Option i32") "读到 'i32'"
#guard rejects (option.replace "Some(x)" "Some x") "需要 '=>'"

-- 捕获的是定义处的名字。形参和内层 let 的遮蔽不能扩大到块外。
#guard result ("fn apply = (f: (i32 -> i32), y: i32) -> i32 { f(y) } " ++
  mainFn "let n = 2; apply(fn x: i32 -> i32 { x + n }, 40)") == some 42
#guard result (mainFn "let n = 2; let f = fn x: i32 -> i32 { x + n };
  { let n = 100; return f(40); }") == some 42

private def shadow (body : String) :=
  "fn test = n: ref i32 -> i32 { let f = fn " ++ body ++ "; f(40) } " ++ mainFn "test(0)"
#guard result (shadow "n: i32 -> i32 { n + 2 }") == some 42
#guard result (shadow "x: i32 -> i32 { let n = x + 2; n }") == some 42
#guard rejects (shadow "x: i32 -> i32 { { let n = x + 2; } n }") "CAPTURE_REF"

-- 仅出现在赋值左侧的捕获也需要独占，闭包退出时归还原绑定。
private def writeBack := mainFn "let n = 0; {
  let put = fn x: i32 -> () { n = x; () }; put(42);
} n"
#guard result writeBack == some 42
#guard rejects (writeBack.replace "put(42);" "put(42); return n;") "CAPTURE_BUSY"

-- 只给普通函数调用注入参数。不能把同名点调用改写成 use(dep, x)。
private def injected := "import std.lang.di; inject!(dep, i32); fn use = n: i32 -> i32 { dep * 10 + n } " ++
  mainFn "let x = 2; let dep = 4; use(x)"
#guard result injected == some 42
#guard rejects (injected.replace "use(x)" "x.use()") "METHOD"
#guard rejects (injected.replace "use(x)" "(x).use()") "METHOD"
#guard result ("import std.lang.di;
  struct Value { n: i32 }
  impl Value { fn use = v: ref Value -> i32 { v.n } }
  inject!(dep, i32);
  fn use = x: i32 -> i32 { dep * 10 + x } " ++
  mainFn "let dep = 4; let v = Value(2); use((v).use())") == some 42
-- 匿名函数提升也不能让一项 Decl 变成多项。
#guard result "fn provide = () -> Decl {
  quote { fn main = () -> i32 { let double = fn x: i32 -> i32 { x * 2 }; double(21) } }
} provide!();" == some 42

-- 独立传播只允许丢弃 Unit。两条出口都要清理提前取得的资源。
private def tryStmt := "import std.core.result;
fn check = fail: Bool -> Result((), i32) { if fail { return Err(7); } Ok(()) }
fn run = fail: Bool -> Result(i32, i32) {
  let n = heap.new(42);
  check(fail).try!();
  Ok(n.read())
} " ++ mainFn "let r = run(false); match r { Ok(n) => { return n; } Err(e) => { return e; } }"
#guard Aggregates.runs tryStmt 1 42 1
#guard Aggregates.runs (tryStmt.replace "run(false)" "run(true)") 1 7 1
#guard rejects ((tryStmt.replace "Result((), i32)" "Result(i32, i32)").replace
  "Ok(())" "Ok(1)") "需要 ()，实际为 i32"
#guard rejects (tryStmt.replace "check(fail).try!();" "let u = check(fail) |?;") "无法识别字符 ?"

private def update := include_str "../examples/update.ac"
#guard Aggregates.runs update 2 9 2
-- Err 只决定控制流，mut 对字段的修改不会回滚。
#guard Aggregates.runs (update.replace "return Err(9);" "x.write(41); return Err(9);") 2 (-2) 2
#guard Aggregates.runs (update.replace "normalize_left(q, true)" "normalize_left(q, false)") 2 42 2

-- 创建零参闭包不能运行函数体。提前求值会在 wrap(0) 遇到除零。
#guard result "fn wrap= n: i32 -> (() -> i32) { fn () -> i32 { 42/n } } fn main= () -> i32 { let f=wrap(0); let g=wrap(1); g() }" == some 42
#guard result "fn main= () -> i32 { let a=0; { let f=fn () -> () { a=42; () }; f(); } a }" == some 42
#guard result "fn offset = a: i32 -> (i32 -> i32) { fn x: i32 -> i32 { x+a } } fn main = () -> i32 { offset(1)(41) }" == some 42
#guard result "fn main = () -> i32 { let a=1; let f=fn x:i32 -> (i32 -> i32) { fn y:i32 -> i32 { a+x+y } }; f(1)(40) }" == some 42
#guard result "struct P { x:i32 } impl Copy for P {} fn make= () -> P { P(42) } fn main= () -> i32 { make().x }" == some 42

private def adjust := "fn adjust = x: mut i32 -> y: i32 -> () { x = x + y; () } " ++
  mainFn "let n = 40; { let bump = fn x: i32 -> () { adjust(n, x); () }; bump(2); } n"
#guard result adjust == some 42
#guard rejects (adjust.replace "adjust(n, x)" "n.adjust(x)") "METHOD"
private def adjustable := "interface Adjust { fn adjust: mut Self -> i32 -> (); }
  impl Adjust for i32 { fn adjust = x: mut i32 -> y: i32 -> () { x = x + y; () } } "
#guard result (adjustable ++
  mainFn "let n = 40; { let bump = fn x: i32 -> () { n.adjust(x); () }; bump(2); } n") == some 42
-- 特化才确定最内层的写回。外层若先读旧签名，n 将保留 40。
#guard result (adjustable ++ mainFn "let n = 40; {
  let outer = fn x: i32 -> () {
    let bump = fn y: i32 -> () { n.adjust(y); () };
    bump(x); ()
  };
  outer(2);
} n") == some 42
-- 方法名与外层 ref 形参同名时，括号不应导致额外捕获。
private def masked := "interface Scale { fn twice: Self -> Self; }
  impl Scale for i32 { fn twice = n: i32 -> i32 { n * 2 } }
  fn calculate = twice: ref i32 -> i32 { let f = fn x: i32 -> i32 { (x).twice() }; f(21) } " ++
  mainFn "let n = 0; calculate(n)"
#guard result masked == some 42
#guard result (masked.replace "(x).twice()" "x.twice()") == some 42
#guard result (mainFn "let n = 40; let f = fn x: mut i32 -> () { x = x + 2; () }; f(n); n") == some 42
#guard Aggregates.runs (mainFn "let n = heap.new(42); let f = fn x: ref Owned(i32) -> i32 { x.read() }; f(n)") 1 42 1
#guard Aggregates.runs (mainFn "let n = heap.new(0); { let f = fn x: i32 -> () { n.write(x); () }; f(42); } n.read()") 1 42 1

-- 复合接收者沿用普通 let 的检查。外层方法接手同一份值。
#guard result ("import std.core.result;
  fn make = () -> Result(i32, i32) { Ok(41) }
  interface Increment { fn plus: Self -> Self; }
  impl Increment for Result(i32, i32) {
    fn plus = v: Result(i32, i32) -> Result(i32, i32) {
      match v { Ok(n) => { return Ok(n+1); } Err(e) => { return Err(e); } }
    }
  }
  fn f = () -> Result(i32, i32) { let x = make().plus().try!(); Ok(x) } " ++
  mainFn "let r = f(); match r { Ok(n) => { return n; } Err(e) => { return e; } }") == some 42
#guard result (include_str "../examples/calls.ac") == some 42

end ParenthesizedCalls

namespace UnitReturns

private def empty := "let f = fn x: i32 -> y: i32 -> () {}; "
#guard result (mainFn (empty ++ "f(40, 2); let g = f(40); g(2); f(40)(2); 42")) == some 42
#guard rejects (mainFn (empty ++ "f(40); 42")) "ARITY:"
#guard rejects (mainFn "let f = fn (x: i32, y: i32) -> () {}; f(40)(2); 42") "ARITY:"
#guard result ("fn invoke = op: (i32 -> (i32 -> ())) -> () { op(40)(2); } " ++
  mainFn "invoke(fn x: i32 -> y: i32 -> () {}); 42") == some 42

-- 具名函数和闭包都在函数体末尾归还。内层块、循环和提前返回各自保留原来的出口。
#guard result ("fn bump = (n: mut i32, k: i32) -> () {
    let i = 0;
    while i < k { n = n + 1; i = i + 1; }
  } " ++ mainFn "let n = 40; bump(n, 0); bump(n, 2); n") == some 42
#guard Aggregates.runs (include_str "../examples/lambda.ac") 2 42 3
#guard Aggregates.runs (mainFn
  "let f = fn x: mut Owned(i32) -> () {}; let a = heap.new(42); f(a); a.read()") 1 42 1
#guard rejects (mainFn
  "let f = fn x: mut Owned(i32) -> () { let b = x; }; let a = heap.new(42); f(a); 42") "BALANCE:"
#guard rejects (mainFn
  "let f = fn x: Owned(i32) -> () {}; let a = heap.new(42); f(a); a.read()") "MOVED:"
#guard rejects (mainFn "let f = fn x: i32 -> () { x }; f(42); 42") "需要 ()，实际为 i32"
#guard rejects (mainFn "let f = fn x: i32 -> i32 {}; f(42)") "RETURN:"
#guard rejects ("import std.core.result; fn run = () -> Result((), i32) {} " ++ mainFn "42") "RETURN:"

-- 没有值捕获的匿名函数也能引用外层类型。没有来源时，错误指向形参。
#guard result ("fn demo = x: T -> T { let f = fn a: T -> b: T -> () {}; f(x, x); x } " ++
  mainFn "demo(42)") == some 42
#guard rejects (mainFn "let f = fn x: T -> () {}; 42") "无法确定匿名函数的类型参数 T"

-- 写回捕获的回调只独占到本次调用结束。其余参数仍从左到右求值。
private def inlineCall := "fn tick = n: mut i32 -> i32 { n = n + 1; n }
  fn apply = (f: (i32 -> (i32 -> ())), x: i32, y: i32) -> () { f(x, y); } " ++
  mainFn "let i = 0; let n = 0;
    apply(fn x: i32 -> y: i32 -> () { n = x*40+y; }, tick(i), tick(i)); n"
#guard result inlineCall == some 42
#guard rejects (inlineCall.replace "tick(i), tick(i)" "n, 2") "CAPTURE_BUSY:"
#guard result (mainFn "let n = 42; { let f = fn () -> () { n = 0; }; } n") == some 42
#guard rejects (mainFn "let n = 42; (fn () -> () { n = 0; }); n") "ARITY:"
#guard result (mainFn "let n = 0; (fn () -> () { n = 42; })(); n") == some 42

end UnitReturns

namespace MethodCalls

private def counter := include_str "../examples/methods.ac"
private def alternate := counter.replace "fn main" "interface Alternate { fn measure: ref Self -> i32; }
  impl Alternate for Counter { fn measure = c: ref Counter -> i32 { c.value } }
  fn main"
#guard result counter == some 42
#guard rejects (counter.replace "fn Counter.new" "fn counter.new") "请使用 Counter"
#guard rejects (counter.replace "Counter.new(20)" "counter.new(20)") "请使用 Counter.new"
#guard rejects (counter.replace "Counter.new(20)" "Counter.New(20)") "请使用 Counter.new"
#guard result "struct Box { n:i32 }
  fn Box.try_new = n:i32 -> Box { Box(n) }
  impl Box { fn try_new = b:ref Box -> i32 { b.n } }
  fn main = () -> i32 { let b = Box.try_new(42); b.try_new() }" == some 42
#guard result "struct box { n:i32 }
  fn box.new = n:i32 -> box { box(n) }
  fn main = () -> i32 { let x = box.new(42); x.n }" == some 42
#guard rejects alternate "AMBIGUOUS:"
#guard result (alternate.replace "c.measure()" "Measure.measure(c)") == some 42
#guard result (alternate.replace "c.measure()" "Alternate.measure(c)") == some 21
#guard rejects (counter.replace "c.measure()" "c.new(1)") "METHOD:"
#guard rejects "fn twice = x:i32 -> i32 { x*2 } fn main = () -> i32 { let x = 21; x.twice() }" "METHOD:"
#guard rejects "fn twice = x:i32 -> i32 { x*2 } fn main = () -> i32 { (21).twice() }" "METHOD:"
#guard rejects "import std.collections.vec; impl Vec(T) { fn test = v:ref Vec(T) -> i32 { 0 } } fn main = () -> i32 { 42 }" "METHOD:"
#guard rejects "struct Box { x:i32 } impl Box { fn get = a:i32 -> i32 { 42 } } fn main = () -> i32 { 42 }" "METHOD:"
#guard rejects "import std.collections.vec; fn bad = v: ref Vec(i32) -> () { v.set(0, 1); } fn main = () -> i32 { 42 }" "ACCESS:"
#guard rejects "struct P { n:i32 } interface MyCopy {} impl MyCopy for P {} fn main = () -> i32 { let a = P(42); let b = a; a.n }" "MOVED:"
#guard result "struct Box { x:i32 }
  fn Box.new = n:i32 -> Box { Box(n) }
  impl Box { fn new = b:ref Box -> i32 { b.x } }
  fn main = () -> i32 { let b = Box.new(42); b.new() }" == some 42
#guard result "struct Box(T) { x:T }
  fn Box.wrap = x:T -> Box(T) { Box(x) }
  impl Box(T) { fn get = b: Box(T) -> T { let Box(x) = b; x } }
  fn main = () -> i32 { Box.wrap(42).get() }" == some 42
#guard result "enum Reply { Err, Val(i32) }
  fn Reply.good = n:i32 -> Reply { Val(n) }
  impl Reply { fn take = r: Reply -> i32 { match r { Val(v) => {return v;} Err => {return -1;} } } }
  fn main = () -> i32 { Reply.good(42).take() }" == some 42

-- 替换 Self 之后两个参数碰巧同型，也只有第一个运行期参数是 Self 才能用点调用。
private def lateSelf := "interface P { fn join: i32 -> Self -> i32; }
  impl P for i32 { fn join = (a:i32,b:i32) -> i32 { a+b } }
  fn main = () -> i32 { let n = 30; n.join(12) }"
#guard rejects lateSelf "METHOD:"
#guard rejects ("import std.numeric.math; " ++ mainFn "let x = 0.0; let y = x.sin(); 42") "METHOD:"
#guard result (lateSelf.replace "n.join(12)" "P.join(n,12)") == some 42

private def mixed := include_str "../examples/collection-methods.ac"
#guard Aggregates.runs mixed 5 42 5
#guard rejects (mixed.replace "Vec.try_new" "vec.try_new") "请使用 Vec.try_new"
#guard rejects (mixed.replace "HashMap.try_new" "Hashmap.try_new") "请使用 HashMap.try_new"
#guard (List.range 5).all fun n => Aggregates.runs mixed n (-1) n
#guard rejects (mixed.replace "std.collections.iter" "std.collections.vec") "METHOD:"
#guard result (mixed.replace "ys.fold(0," "Foldable.fold(ys, 0,") == some 42
#guard result (mixed.replace "xs.try_map(i32," "iter.try_map(i32, xs,") == some 42
#guard result (mixed.replace "fn run" "fn equal = b:i32 -> i32 {0} fn hash = n:i32 -> i32 {n} fn run") == some 42
#guard result (mixed.replace "import std.collections.iter;\nimport std.collections.hashmap;"
  "import std.collections.hashmap;\nimport std.collections.iter;") == some 42
#guard result "import std.runtime.rc;
fn main = () -> i32 {
    let serial = 0;
    let rc = rc.runtime(serial);
    let h = rc.new(42);
    let read = 2;
    let got = rc.read(h);
    if rc.count(rc, h) != 1 { return -2; }
    match got { Some(x) => { return x; } None => { return -1; } }
}" == some 42
#guard result "import std.runtime.rc;
import std.runtime.gc;

fn main = () -> i32 {
    let serial = 0;
    let counts = rc.runtime(serial);
    let tracer = gc.runtime(serial);
    let h = counts.new(35);
    let node = tracer.new(7);
    let left = counts.read(h);
    let right = tracer.read(node);
    let empty: Option(Gc) = None;
    let result = tracer.collect(empty);
    match result { Some(n) => { if n != 1 { return -2; } } None => { return -3; } }
    match left {
        Some(a) => { match right { Some(b) => { return add(a, b); } None => { return -4; } } }
        None => { return -5; }
    }
}" == some 42
#guard result "import std.collections.iter;
  fn run = () -> Result(i32, AllocError) {
    let v = Vec.try_new(i32, 1).try!();
    let n = v.try_push(0).try!();
    { let update = fn x: i32 -> () { v.set(0, x); }; update(42); }
    Ok(v.fold(0, fn (a: i32, x: i32) -> i32 { a + x }))
  } fn main = () -> i32 { let r = run(); match r { Ok(n) => { return n; } Err(_) => { return -1; } } }" == some 42

end MethodCalls

end Accord.Tests
