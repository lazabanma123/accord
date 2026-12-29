import SHITalgebra.Derived.Models

namespace SHITalgebra.RevocationTests

-- 9、10 直接或间接绑定同一槽，11 绑定另一槽。经 10 释放 34。
def seed : List Op := [.create 34 7, .use (.slot 34) (.bind 9), .use (.ref 9) (.bind 10),
  .create 45 99, .use (.slot 45) (.bind 11), .use (.ref 10) .free]

def recycle (n : Nat) : List Op :=
  seed ++ (List.replicate n [Op.create 34 7, .use (.slot 34) .free]).flatten ++ [.create 34 7]

def probe (n : Nat) := do
  let h ← run (recycle n)
  return (h.epoch 34,h.refs 9,h.lookup (.ref 9),h.lookup (.ref 10),h.lookup (.ref 11))

example : probe 0 = some (1,some (34,0),none,none,some 45) := by rfl
example : probe 5 = some (6,some (34,0),none,none,some 45) := by rfl

def stale (action : Action) := check (recycle 3 ++ [.use (.ref 9) action])
example : stale .read = false := by rfl
example : stale (.write 2) = false := by rfl
example : stale .free = false := by rfl
example : stale (.bind 9) = false := by rfl
example : stale (.bind 12) = false := by rfl

def observe (src : Place) := do
  let code : List Op := recycle 3 ++ [Op.use src (.bind 9),Op.use (.ref 9) .read]
  let h ← run code
  return (check code,h.acc,h.refs 9,h.lookup (.ref 10))
example : observe (.slot 34) = some (true,7,some (34,4),none) := by rfl
example : observe (.ref 11) = some (true,99,some (45,0),none) := by rfl
example : observe (.ref 10) = none := by rfl

-- 人为构造指向未来的记录，违反 NoFuture。两个入口投影相同，执行结果分叉。
def plain : Heap := {data := fun _ => some 7}
def futureRef : Heap := {plain with refs := fun _ => some (34,1)}
def later : List Op := [.use (.slot 34) .free,.create 34 7,.use (.ref 9) .read]
example : project plain = project futureRef := by rfl
example : ¬ NoFuture futureRef := fun h => Nat.not_succ_le_zero 0 (h 9 34 1 rfl)
example : (execute Heap.step plain later).isSome = false := by rfl
example : (execute Heap.step futureRef later).isSome = true := by rfl

end SHITalgebra.RevocationTests

-- 对照空槽上的 C;F 与活槽上的 F;C。两条路径都恢复原有名字与值。
namespace SHITalgebra.Owner.SlotCycleTests

private def observe (pair : List Instr) := do
  let (e, h) ← run [.create 1 9 7]
  let start ← h.step (.use (.slot 9) (.bind 3))
  let (out, last) ← evalWith Heap.step e start pair
  return (out 1, out 2, last.data 9, last.data 8, last.epoch 9, last.epoch 8,
    (last.step (.use (.ref 3) .read)).isSome)

example : observe [.create 2 8 7, .free 2] =
    some (some 9, none, some 7, none, 0, 1, true) := by rfl
example : observe [.free 1, .create 1 9 7] =
    some (some 9, none, some 7, none, 1, 0, false) := by rfl

-- 只假设 NoFuture 还不够。手造一个指向空槽当前世代的别名，无法从空堆到达。
private def dangling : Heap := {refs := put (fun _ => none) 3 (some (8, 0))}
example : NoFuture dangling := by
  intro a r g hit
  simp only [dangling, put] at hit
  split at hit <;> cases hit
  exact Nat.le_refl _
example : project (SlotCycle.next dangling 8) ≠ project dangling := by
  intro eq
  have bad := congrArg (fun t : Table => t.refs 3) eq
  cases bad

end SHITalgebra.Owner.SlotCycleTests

-- 两个从空堆可达的入口只有世代不同。旧别名只在第一次创建后可用。
namespace SHITalgebra.Owner.HistoryTests

private def fresh : Heap :=
  {data := put (fun _ => none) 9 (some 7), refs := put (fun _ => none) 3 (some (9,0))}
private def reused : Heap := {fresh with epoch := put fresh.epoch 9 1}

example : SHITalgebra.run [.create 9 7,.use (.slot 9) (.bind 3)] = some fresh := rfl
example : SHITalgebra.run [.create 9 7,.use (.slot 9) (.bind 3),
    .use (.slot 9) .free,.create 9 7] = some reused := by
  change some {reused with data := put (put fresh.data 9 none) 9 (some 7)} = some reused
  have eq : put (put fresh.data 9 none) 9 (some 7) = fresh.data := by
    funext s
    by_cases h : s = 9 <;> simp [fresh,put,h]
  rw [eq]
  rfl

example (code : List Instr) :
    (evalWith Heap.step (put empty 1 (some 9)) fresh code).map observeSlots =
    (evalWith Heap.step (put empty 1 (some 9)) reused code).map observeSlots :=
  observe_eval _ fresh reused rfl rfl code

example : (fresh.step (.use (.ref 3) .read)).isSome = true := rfl
example : (reused.step (.use (.ref 3) .read)).isSome = false := rfl
example : ((project reused).step (.use (.ref 3) .read)).isSome = false := rfl

end SHITalgebra.Owner.HistoryTests

namespace SHITalgebra.Owner.ObservationTests

-- 槽 8、9 都活着。只改别名 3 的目标，任一单步的接受结果都相同。
private def pair (s : Slot) : Table :=
  { live := fun r => r == 8 || r == 9
    refs := put (fun _ => none) 3 (some s) }

example (s : Slot) (hs : s = 8 ∨ s = 9) : Retry.LiveRefs (pair s) := by
  intro a r hit
  by_cases eq : a = 3 <;> simp [pair, put, eq] at hit
  subst r
  rcases hs with rfl | rfl <;> rfl

example (op : Op) :
    ((pair 8).step op).isSome = ((pair 9).step op).isSome := by
  cases op with
  | create s n => simp [Table.step, pair]; split <;> rfl
  | use p act =>
    cases p with
    | slot r => simp [Table.step, Table.lookup, pair]; split <;> rfl
    | ref a =>
      by_cases hit : a = 3 <;> simp [Table.step, Table.lookup, pair, put, hit]

private def reuse : List Op := [.use (.ref 3) .free, .create 8 0]

example : (execute Table.step (pair 8) reuse).isSome = true := by rfl
example : (execute Table.step (pair 9) reuse).isSome = false := by rfl

-- 只交换两个名字，底层表完全不变。仍能通过释放后重建区分两个所有者表。
private def env (s r : Slot) : Env := put (put empty 1 (some s)) 2 (some r)
private def rebuild : List Instr := [.free 1, .create 1 8 0]

example : (evalWith Table.step (env 8 9) (pair 8) rebuild).isSome = true := by rfl
example : (evalWith Table.step (env 9 8) (pair 8) rebuild).isSome = false := by rfl

-- 单条所有者指令只能分辨占用，不能分辨这两个名字各自持有哪一个活槽。
example (i : Instr) :
    (evalWith Table.step (env 8 9) (pair 8) [i]).isSome =
    (evalWith Table.step (env 9 8) (pair 8) [i]).isSome := by
  cases i with
  | move x y =>
    by_cases a : x = 1 <;> by_cases b : x = 2 <;>
      by_cases c : y = 1 <;> by_cases d : y = 2 <;>
      simp [evalWith, lower, resolve, env, put, empty, a, b, c, d, execute]
  | create x _ _ | free x | read x | write x _ =>
    by_cases a : x = 1 <;> by_cases b : x = 2 <;>
      simp [evalWith, lower, resolve, env, put, empty, pair, a, b, execute, Table.step, Table.lookup] <;>
      split <;> rfl

-- 只改变别名表不影响所有者后缀，却能改变裸别名指令的成败。
private theorem ownsPair (s : Slot) : OwnOK (env 8 9) (pair s) where
  cover r := by
    simp only [pair, env, put, empty, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨x, h⟩
      grind
  unique := by
    intro x y r hx hy
    simp only [env, put, empty] at hx hy
    grind

example (code : List Instr) :
    (evalWith Table.step (env 8 9) (pair 8) code).isSome =
    (evalWith Table.step (env 8 9) (pair 9) code).isSome :=
  (Observation.env_iff (ownsPair 8) (ownsPair 9)).mp rfl code

end SHITalgebra.Owner.ObservationTests

namespace SHITalgebra.ScalarTests
open SHITalgebra.Scalar

-- 槽 34 先保存 12，复制之后改成 22。计算结果 34 与槽号相等。
def copies : List Cmd :=
  [.create 34 (.lit 12), .create 2 (.copy 34), .write 34 (.lit 22),
   .create 3 (.add 2 34), .free 34, .free 2, .read 3, .free 3]

def edge (n : Fin limit) : List Cmd :=
  [.create 1 (.lit 4294967295), .create 2 (.lit n), .write 1 (.add 1 2),
   .read 1, .free 2, .free 1]

def result (code : List Cmd) :=
  (Scalar.compile {} code).map fun f => observe Values.acc (f {})

example : result copies = some (.ok 34) := by rfl
example : (copies.filter keep).length = 5 := by rfl
example : result (edge 0) = some (.ok 4294967295) := by rfl
example : result (edge 1) = some (.error .overflow) := by rfl
example : observe Heap.acc (source (edge 1) {}) = .error .overflow := by rfl

-- 即便结果从未读取，擦除释放也不能跳过此前的加法。
def unused : List Cmd :=
  [.create 1 (.lit 4294967295),.create 2 (.lit 1),.create 3 (.add 1 2),
   .free 3,.free 2,.free 1]
example : result unused = some (.error .overflow) := by rfl

def freed : List Cmd := [.create 1 (.lit 42),.free 1]
def stale : List Cmd := freed ++ [.read 1]
example : result stale = none := by rfl
example : observe Heap.acc (source stale {}) = .error .invalid := by rfl
example : observe Values.acc (erase stale {}) = .ok 42 := by rfl
example : result (freed ++ [.create 1 (.lit 7),.read 1,.free 1]) = some (.ok 7) := by rfl
example : result (freed ++ [.create 1 (.copy 1)]) = none := by rfl
example : result [.create 1 (.lit 2),.create 1 (.lit 3)] = none := by rfl
example : result [.create 1 (.lit 34),.read 34] = none := by rfl
example : result [.write 1 (.lit 12)] = none := by rfl
example : result [.create 1 (.lit 7),.write 1 (.add 1 1),.read 1] = some (.ok 14) := by rfl

-- 在已持有槽 1 的块内借出它。读取右值、修改、释放均不能进入本次简化。
def loan (m : Owner.Borrow.Mode) := do
  let l ← Owner.Borrow.enter {} (put Owner.empty 1 (some 1)) m 1 9
  let t ← Scalar.check {} {} [.create 1 (.lit 12)]
  let can := fun i => (checkStep l t i).isSome
  return (can (.create 2 (.copy 1)),can (.write 1 (.lit 0)),can (.free 1),
    can (.create 9 (.lit 7)),can (.create 2 (.lit 7)))

example : loan .shared = some (false,false,false,false,true) := by rfl
example : loan .excl = some (false,false,false,false,true) := by rfl

end SHITalgebra.ScalarTests

namespace SHITalgebra.LocalLoanTests
open SHITalgebra.LocalLoan Scalar

def start : Block := .plain [.create 1 (.lit 34), .create 2 (.lit 1)]
def addOne : Block := .plain [.write 1 (.add 1 2)]
def finish : Block := .plain [.read 1,.free 2,.free 1]
def set42 : Block := .loan .excl 1 9 [(9,.set 42)]
def look : Block := .loan .shared 1 9 [(9,.read)]
def twice : Block := .loan .excl 1 9 [(9,.double)]
def demo := [start,set42,addOne,finish]
def repeatLoan := [start,set42,addOne,twice,look]
def result (bs : List Block) :=
  (LocalLoan.compile bs).map fun f => observe Values.acc (f {})
def reference (bs : List Block) :=
  (prepare {} bs).map fun p => observe Heap.acc (source p.1 {})

example : result demo = some (.ok 43) := by rfl
example : reference demo = result demo := by rfl
example : result repeatLoan = some (.ok 86) := by rfl
example : reference repeatLoan = result repeatLoan := by rfl
example : result [start,look] = some (.ok 34) := by rfl
example : result [start,set42,.plain [.read 2]] = some (.ok 1) := by rfl
example : result [start,.loan .excl 1 9 [(9,.read),(9,.set 42)]] = some (.ok 34) := by rfl
example : result [start,.loan .excl 1 9 [(9,.set 42),(9,.read)]] = some (.ok 42) := by rfl

-- 借用结束就失去路径 9。重用名字需要新的合法来源。
def stale := [start,set42,.plain [.read 9]]
def fresh := [start,set42,.loan .shared 2 9 [(9,.read)]]
example : result stale = none := by rfl
example : result [start,set42,.plain [.write 9 (.lit 0)]] = none := by rfl
example : result [start,set42,.loan .shared 9 8 [(8,.read)]] = none := by rfl
example : result fresh = some (.ok 1) := by rfl
example : result [start,.loan .shared 1 9 [(9,.set 42)]] = none := by rfl
example : result [start,.loan .shared 1 9 [(9,.double)]] = none := by rfl
example : result [start,.loan .excl 1 9 [(1,.read)]] = none := by rfl
example : result [start,.loan .excl 1 9 [(2,.read)]] = none := by rfl
example : result [start,.loan .excl 1 2 []] = none := by rfl
example : result [start,.plain [.free 1],look] = none := by rfl

-- 故意跳过准入检查。执行器只有临时单元，无法自行拒绝非法的共享写入。
def illegal := [start,.loan .shared 1 9 [(9,.set 42)],finish]
example : result illegal = none := by rfl
example : observe Values.acc (LocalLoan.run illegal {}) = .ok 42 := by rfl

def overflow := [start,.loan .excl 1 9 [(9,.set 2147483648),(9,.double)],set42,finish]
example : result overflow = some (.error .overflow) := by rfl
example : reference overflow = result overflow := by rfl
example : result [start,.loan .excl 1 9 [(9,.set 2147483647)],twice,finish] =
    some (.ok 4294967294) := by rfl

end SHITalgebra.LocalLoanTests

namespace SHITalgebra.MixedLoanTests
open SHITalgebra.LocalLoan Scalar LocalLoanTests

def inputs : Block := .plain [.create 1 (.lit 34),.create 2 (.lit 8),.create 3 (.lit 5)]
def plus (b : Slot) : Block := .loan .excl 1 9 [(9,.addFrom b)]
def mixed := [inputs,plus 2,finish]
def many := [inputs,.loan .excl 1 9 [(9,.set 10),(9,.addFrom 2),(9,.addFrom 3),
    (9,.addFrom 2),(9,.read)]]

example : result mixed = some (.ok 42) := by rfl
example : result many = some (.ok 31) := by rfl
example : reference many = result many := by rfl
example : result (many ++ [.plain [.read 2]]) = some (.ok 8) := by rfl
example : result (many ++ [.plain [.read 3]]) = some (.ok 5) := by rfl
example : result [inputs,plus 2,.plain [.write 2 (.lit 4)],plus 2,finish] =
    some (.ok 46) := by rfl
example : result [inputs,.plain [.write 2 (.copy 1)],plus 2,finish] = some (.ok 68) := by rfl

-- 先写后加，确保旧的外层值 34 和单元中的当前值 42 能区分。
def wrong := [inputs,.loan .excl 1 9 [(9,.set 42),(9,.addFrom 1)],finish]
def current := [inputs,.loan .excl 1 9 [(9,.set 42),(9,.double)],finish]
example : result wrong = none := by rfl
example : observe Values.acc (LocalLoan.run wrong {}) = .ok 76 := by rfl
example : result current = some (.ok 84) := by rfl
example : reference current = result current := by rfl
example : result [inputs,plus 9] = none := by rfl
example : result [inputs,.plain [.free 2],plus 2] = none := by rfl
example : result [inputs,plus 4] = none := by rfl
example : result [inputs,.loan .shared 1 9 [(9,.addFrom 2)]] = none := by rfl
example : result [inputs,.loan .excl 1 9 [(2,.addFrom 3)]] = none := by rfl

def boundary (n : Fin limit) :=
  [inputs,.loan .excl 1 9 [(9,.set n),(9,.addFrom 2)],finish]
example : result (boundary 4294967287) = some (.ok 4294967295) := by rfl
example : result (boundary 4294967288) = some (.error .overflow) := by rfl
example : reference (boundary 4294967288) = result (boundary 4294967288) := by rfl

end SHITalgebra.MixedLoanTests

namespace SHITalgebra.NamedLoanTests
open Owner.Borrow Scalar LocalLoan NamedLoan

-- 名字 10 持有槽 2，名字 2 持有槽 1。借用名 1 也恰好是活槽号。
def env : Owner.Env := put (put Owner.empty 10 (some 2)) 2 (some 1)
def values : Values := ⟨put (put (fun _ => 0) 2 34) 1 8,0⟩
def heap : Heap := {data := put (put (fun _ => none) 2 (some 34)) 1 (some 8)}
def table := project heap

example : Owner.OwnOK env table := by
  constructor
  · intro s
    simp [table,project,heap,env,put,Owner.empty]
    by_cases one : s = 1
    · subst s; simp
    by_cases two : s = 2
    · subst s; simp; exact ⟨10,by decide⟩
    · simp [one,two]
      grind
  · intro x y s hx hy
    simp [env,put,Owner.empty] at hx hy
    grind

def result (p : Option (Slot × Resolved)) : Option (Except Fault Nat) :=
  p.map fun (s,ops) => observe Values.acc (withCell values s (ops.map (route s)))

def direct (p : Option (Slot × Resolved)) : Option (Except Fault Nat) :=
  p.map fun (s,ops) => observe Heap.acc (source (ops.map (NamedLoan.reference s)) heap)

def add (z : Owner.Name) : Body := [.set 42,.add z,.read]
def test (z : Owner.Name) := bindBlock {} env table 10 1 (add z)
example : test 1 = some (2,[.set 42,.add 2,.read]) := by rfl
example : test 2 = some (2,[.set 42,.add 1,.read]) := by rfl
example : result (test 1) = some (.ok 84) := by rfl
example : result (test 2) = some (.ok 50) := by rfl
example : direct (test 1) = result (test 1) := by rfl
example : direct (test 2) = result (test 2) := by rfl
example : test 10 = none := by rfl
example : test 99 = none := by rfl
example : bindBlock {} env table 10 2 [] = none := by rfl
example : bindBlock {} env {} 10 1 [] = none := by rfl
example : bindBlock {} env {live := (· == 2)} 10 1 (add 2) = none := by rfl

-- 外层 10 独占借给 7，再转借给 1。另一个槽同时共享给 9。
def outer : Option Loans := do
  let l ← enter {} env .shared 2 9
  enter l env .excl 10 7
def nested (z : Owner.Name) := outer.bind fun l => bindBlock l env table 7 1 (add z)
example : nested 7 = none := by rfl
example : nested 10 = none := by rfl
example : result (nested 1) = some (.ok 84) := by rfl
example : result (nested 9) = some (.ok 50) := by rfl
example : nested 9 = nested 2 := by rfl
example : direct (nested 9) = result (nested 9) := by rfl
example : (outer.bind fun l => bindBlock l env table 7 9 []) = none := by rfl
example : (outer.bind fun l => bindBlock l env table 9 1 []) = none := by rfl
example : (outer.bind fun l => lookup l env table 7) = some 2 := by rfl
example : (outer.bind fun l => lookup l env table 1) = none := by rfl

-- 移动后旧名无效，即使它恰好也是一个活槽号。外层独占时只允许持有者读。
def moved (z : Owner.Name) := bindBlock {} (Owner.transfer env 2 6) table 10 1 (add z)
example : moved 2 = none := by rfl
example : moved 6 = test 2 := by rfl
def locked (z : Owner.Name) :=
  (enter {} env .excl 2 9).bind fun l => bindBlock l env table 10 1 (add z)
example : locked 2 = none := by rfl
example : locked 9 = test 2 := by rfl

def mixed := bindBlock {} env table 10 1 [.add 2,.add 1,.add 2,.read]
example : result mixed = some (.ok 92) := by rfl
example : direct mixed = result mixed := by rfl
def overflow := bindBlock {} env table 10 1 [.set 2147483648,.add 1,.set 0,.read]
example : result overflow = some (.error .overflow) := by rfl
example : direct overflow = result overflow := by rfl

end SHITalgebra.NamedLoanTests

namespace SHITalgebra.TargetTests
open Owner Owner.Target

-- 函数局部 a=1，本轮 b=2，臂内临时名 3，结果名 9。
def sample : Program where
  init := [.create 1 1 7]
  test := [.read 1]
  before := [.create 2 2 42]
  arms b := ⟨[.create 3 3 11],if b then .caller 2 else .stop⟩
  after := [.write 1 99,.read 1,.create 4 2 88]
  result := 4
  ret := 9

def accepted (p : Program) := (Target.check Frame.start p).isSome

-- 观察最后读数、结果、函数局部槽、本轮槽和分支临时槽的世代。
def outcome (p : Program) (cs : List Bool) := do
  let _ ← Target.check Frame.start p
  let code ← path Frame.start p cs
  let (e,h) ← Owner.run code
  let s ← e p.ret
  let n ← h.data s
  return (h.acc,n,h.epoch 1,h.epoch 2,h.epoch 3)

example : accepted sample = true := by rfl
example : outcome sample [] = some (99,88,1,0,0) := by rfl
example : outcome sample [false] = some (99,88,1,1,1) := by rfl
example : outcome sample [true] = some (7,42,1,0,1) := by rfl
example : outcome sample [true,false] = outcome sample [true] := by rfl
example : outcome sample [false,true] = outcome sample [false] := by rfl
example : path Frame.start sample [true] = some
    [.create 1 1 7,.read 1,.create 2 2 42,.create 3 3 11,.move 2 9,.free 3,.free 1] := by rfl
example : path Frame.start sample [false] = some
    [.create 1 1 7,.read 1,.create 2 2 42,.create 3 3 11,.free 3,.free 2,
     .write 1 99,.read 1,.create 4 2 88,.move 4 9,.free 1] := by rfl

def caller (xs : List Instr) :=
  ((Target.check Frame.start sample).bind fun out => out.advance xs).isSome
example : caller [.read 9,.free 9] = true := by rfl
example : caller [.read 2] = false := by rfl
example : caller [.read 1] = false := by rfl
example : caller [.free 9,.free 9] = false := by rfl

def repeated : Program := {sample with
  arms := fun b => if b then (sample.arms true) else ⟨[.write 1 21],.again⟩}
example : outcome repeated [false,false,true] = some (21,42,1,2,1) := by rfl
example : outcome repeated [false,false] = some (99,88,1,2,0) := by rfl
def inside : Program := {sample with arms := fun b =>
  if b then ⟨[.move 2 5],.caller 5⟩ else sample.arms false}
example : outcome inside [true] = some (7,42,1,0,0) := by rfl

-- 即使函数后段根本不用 1，break 仍须与条件为假的路径对齐。
def lost : Program := {sample with
  after := [.create 4 2 88]
  arms := fun b => if b then sample.arms true else ⟨[.move 1 6],.stop⟩}
def stopOnly := do
  let h ← Frame.start.advance lost.entry
  let stop ← edge lost h.env false
  Owner.run (lost.entry ++ stop)
example : (stopOnly.map fun (e,h) => (e 1,h.epoch 1)) = some (none,1) := by rfl
example : ((path Frame.start lost [false]).bind Owner.run).isSome = false := by rfl
example : accepted lost = false := by rfl
example : accepted {sample with arms := fun _ => ⟨[.move 2 5],.caller 2⟩} = false := by rfl
example : accepted {sample with ret := 1} = false := by rfl
example : accepted {sample with ret := 3} = false := by rfl
example : accepted {sample with after := [.read 2,.create 4 2 88]} = false := by rfl
-- 单条路径都能运行，但调用者结果槽一个是 2、另一个是 5，当前严格契约不接纳。
def different : Program := {sample with after := [.create 4 5 88]}
example : ((path Frame.start different [true]).bind Owner.run).isSome = true := by rfl
example : ((path Frame.start different []).bind Owner.run).isSome = true := by rfl
example : accepted different = false := by rfl

end SHITalgebra.TargetTests

namespace SHITalgebra.Owner.LoopEraseTests
open LoopErase
open TargetTests (sample repeated lost different)

private def outcome (p : Target.Program) (cs : List Bool) := do
  let t ← build p
  let h ← t.run cs
  let n ← h.data t.result
  return (h.acc, n, h.epoch 1, h.epoch 2, h.epoch 3)

-- 条件为假直接进后段。break 清理本轮再走后段，return 保留本轮的结果，跳过后段。
example : outcome sample [] = some (99, 88, 1, 0, 0) := by rfl
example : outcome sample [false, true] = some (99, 88, 1, 1, 1) := by rfl
example : outcome sample [true, false] = some (7, 42, 1, 0, 1) := by rfl

-- 两次回跳调用同一条臂。每次都先清理槽 2 再执行条件读，原有的槽 1 保留写入。
private def loopPlan := (build repeated).get (by rfl)
example : loopPlan.no.ops =
    [.create 2 42, .use (.slot 1) (.write 21), .use (.slot 2) .free,
      .use (.slot 1) .read] := by rfl
example : loopPlan.no.dest = .again := by rfl
example : loopPlan.yes.dest = .caller := by rfl
example : loopPlan.trace [false, false, true] =
    loopPlan.entry ++ loopPlan.no.ops ++ loopPlan.no.ops ++ loopPlan.yes.ops := by rfl
example : outcome repeated [false, false, true] = some (21, 42, 1, 2, 1) := by rfl
example : outcome repeated [false, false] = some (99, 88, 1, 2, 0) := by rfl

-- 两臂都能回跳，不同的写入不会破坏资源不变量。
private def alternating : Target.Program := {sample with
  arms := fun b => ⟨[.write 1 (if b then 30 else 40)], .again⟩}
example : outcome alternating [true, false, true] = some (99, 88, 1, 3, 0) := by rfl
example : ((build alternating).get (by rfl)).steps [true, false] =
    [.create 2 42, .use (.slot 1) (.write 30), .use (.slot 2) .free, .use (.slot 1) .read,
     .create 2 42, .use (.slot 1) (.write 40), .use (.slot 2) .free, .use (.slot 1) .read,
     .use (.slot 1) (.write 99), .use (.slot 1) .read, .create 2 88, .use (.slot 1) .free] := by rfl

-- 无论会不会走到，都拒绝丢失外层所有者或返回槽冲突的臂。
private def missing : Target.Program := {sample with
  test := [], arms := fun b => if b then sample.arms true else ⟨[.move 1 6], .again⟩}
example : build missing = none := by rfl
example : build lost = none := by rfl
example : build different = none := by rfl

end SHITalgebra.Owner.LoopEraseTests

namespace SHITalgebra.NestedTests
open Owner Owner.Nested

def give : Tree := .leaf ⟨[.create 4 4 44,.read 4],.caller 4⟩
def stop : Tree := .leaf ⟨[.create 5 5 55,.write 2 56],.stop⟩
def resume : Tree := .leaf ⟨[.read 2],.stop⟩
def inner (left right rest : Tree) : Tree :=
  .loop [.create 3 3 13] [.read 3] (fun b => if b then left else right) rest

def program (tree : Tree) : Program where
  init := [.create 1 1 7]
  test := [.read 1]
  before := [.create 2 2 42]
  arms b := if b then tree else .leaf ⟨[],.again⟩
  after := [.create 6 4 88]
  result := 6
  ret := 9

def sample := program (inner give stop resume)
def once (b : Bool) : Schedule := .round b [] .done
def enter (child : Schedule) : Schedule := .round true [child] .done
def accepted (p : Program) := (Nested.check Frame.start p).isSome
def path (p : Program) (s : Schedule) :=
  (Nested.check Frame.start p).map fun (_,plan) => (Nested.run plan [s]).code
def observe (p : Program) (s : Schedule) := do
  let code ← path p s
  let (e,h) ← Owner.run code
  let slot ← e p.ret
  let value ← h.data slot
  return (h.acc,value,[1,2,3,4,5].map h.epoch)

-- 两层。内层退出只释放 5，更新过的 2 仍可读。返回 4 时跳过两个后段。
example : accepted sample = true := by rfl
example : observe sample .done = some (7,88,[1,0,0,0,0]) := by rfl
example : observe sample (enter .done) = some (42,88,[1,1,1,0,0]) := by rfl
example : observe sample (enter (once false)) = some (56,88,[1,1,1,0,1]) := by rfl
example : observe sample (enter (once true)) = some (44,44,[1,1,1,0,0]) := by rfl
example : path sample (enter (once false)) = some
    [.create 1 1 7,.read 1,.create 2 2 42,.create 3 3 13,.read 3,
     .create 5 5 55,.write 2 56,.free 5,.read 2,.free 3,.free 2,
     .create 6 4 88,.move 6 9,.free 1] := by rfl
example : path sample (enter (once true)) = some
    [.create 1 1 7,.read 1,.create 2 2 42,.create 3 3 13,.read 3,
     .create 4 4 44,.read 4,.move 4 9,.free 3,.free 2,.free 1] := by rfl
example : path sample (.round true [.round true [] (once false)] (once false)) =
    path sample (enter (once true)) := by rfl
example : path sample (once true) = path sample (enter .done) := by rfl

-- 内层重复两轮，再跳出并触发外层回边。下一轮直接从内层返回。
def again : Tree := .leaf ⟨[.create 5 5 55,.write 3 23],.again⟩
def cycle : Schedule := .round false [] (.round false [] .done)
def repeated := program (inner give again (.leaf ⟨[.read 3],.again⟩))
example : observe repeated (.round true [cycle] (enter (once true))) =
    some (44,44,[1,2,2,0,2]) := by rfl
example : observe (program (inner give again (.leaf ⟨[],.stop⟩))) (enter cycle) =
    some (23,88,[1,1,1,0,2]) := by rfl

-- 三层与同层串行。最内层 break 只回到直接父层。
def deep := program (inner
  (.loop [.create 8 8 18] [.read 8] (fun b => if b then give else stop)
    (.leaf ⟨[.write 2 64,.read 8],.stop⟩)) stop resume)
example : observe deep (enter (enter (once false))) = some (64,88,[1,1,1,0,1]) := by rfl
example : observe deep (enter (enter (once true))) = some (44,44,[1,1,1,0,0]) := by rfl
example : ((path deep (enter (enter (once true)))).bind Owner.run).map
    (fun (_,h) => (h.data 8,h.epoch 8)) = some (none,1) := by rfl
def siblings := program (inner give stop
  (.loop [] [.read 2] (fun b => if b then give else stop) resume))
example : observe siblings (.round true [once false,once false] .done) =
    some (56,88,[1,1,1,0,2]) := by rfl
example : observe siblings (.round true [once false,once true] .done) =
    some (44,44,[1,1,1,0,1]) := by rfl
example : observe siblings (.round true [once true,once false] .done) =
    some (44,44,[1,1,1,0,0]) := by rfl

-- 返回父层后不能读取子层临时名，内层也不能擅自把父层责任带走。
example : accepted (program (inner give stop (.leaf ⟨[.read 5],.stop⟩))) = false := by rfl
example : accepted (program (inner give (.leaf ⟨[.move 2 7],.stop⟩) resume)) = false := by rfl
example : accepted (program (inner give (.leaf ⟨[.move 2 7],.again⟩) resume)) = false := by rfl
example : accepted (program (inner (.leaf ⟨[],.caller 3⟩) stop resume)) = false := by rfl
example : accepted (program (inner (.leaf ⟨[],.caller 4⟩) stop resume)) = false := by rfl
example : accepted {sample with ret := 2} = false := by rfl
example : accepted {sample with after := [.read 3,.create 6 4 88]} = false := by rfl
example : accepted {sample with before := [.read 8]} = false := by rfl
example : ((Nested.check Frame.start deep).bind fun (k,_) =>
    k.advance [.read 9,.free 9]).isSome = true := by rfl
example : ((Nested.check Frame.start deep).bind fun (k,_) =>
    k.advance [.read 4]).isSome = false := by rfl

def cleanupResult (choices : Schedule) := do
  let code ← path deep choices
  let (_,h) ← Owner.run (code ++ [Instr.read 9,Instr.free 9])
  return (h.acc,h.data 4,h.epoch 4)
example : cleanupResult (enter (enter (once true))) = some (44,none,1) := by rfl
example : cleanupResult (enter (enter (once false))) = some (88,none,1) := by rfl
example : ((Nested.check Frame.start deep).bind fun (k,_) =>
    k.advance [.free 9,.free 9]).isSome = false := by rfl

end SHITalgebra.NestedTests

namespace SHITalgebra.NestedEraseTests
open Owner NestedTests
open Owner.Nested (Schedule)

def observeSlots (p : Nested.Program) (s : Schedule) := do
  let t ← NestedErase.build p
  let (h, dest) ← NestedErase.exec t.body [s] {}
  let value ← h.data t.result
  return (dest, t.result, h.acc, value, [1,2,3,4,5,8].map h.epoch)

-- 同一三层计划。最内层跳出时父层写 64 并读取 8，直接交接时不走两个后段。
example : observeSlots deep (enter (enter (once false))) =
    some (.caller,4,64,88,[1,1,1,0,1,1]) := by rfl
example : observeSlots deep (enter (enter (once true))) =
    some (.caller,4,44,44,[1,1,1,0,0,1]) := by rfl
example : observeSlots repeated (.round true [cycle] (enter (once true))) =
    some (.caller,4,44,44,[1,2,2,0,2,0]) := by rfl
example : observeSlots siblings (.round true [once false,once true] .done) =
    some (.caller,4,44,44,[1,1,1,0,1,0]) := by rfl
example : observeSlots siblings (.round true [once true,once false] .done) =
    some (.caller,4,44,44,[1,1,1,0,0,0]) := by rfl
example : observeSlots sample .done =
    some (.caller,4,7,88,[1,0,0,0,0,0]) := by rfl

-- 即使该臂未被选中，读已清理的子层名、带走父层所有权也在生成前拒绝。
example : NestedErase.build (program (inner give stop (.leaf ⟨[.read 5],.stop⟩))) = none := by rfl
example : NestedErase.build (program (inner give (.leaf ⟨[.move 2 7],.again⟩) resume)) = none := by rfl

end SHITalgebra.NestedEraseTests
