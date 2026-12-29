import Tests.Storage

namespace SHITalgebra.Storage.ImpactTests
open Protection (Code)
open ProtectionTests (pairWithRefs release third drain)
open Impact (analyze allows)

-- 重建的是存储槽。这里给出新块的初值，未假设分配器自动复制载荷。
-- 别名 8 在入口指向槽 2。槽 1 占 [8,13)，槽 2 占 [16,20)。
def rebuild (base : Nat) (a : Arena.State) : Code :=
  .seq (release a (.ref 8)) (.act ⟨.create 2 77 ⟨base,4,0⟩,a.store.memory⟩)

def report (make : Arena.State → Code) := do
  let (a,_) ← pairWithRefs
  let (out,lost) ← analyze a.store (make a)
  return (lost,(out.block 2).base,out.table.lookup (.ref 8),
    [[1],[2],[1,2],[1,1],[3]].map (allows a.store lost))

example : report third =
    some ([],16,some 2,[true,true,true,true,false]) := by rfl
example : report (rebuild 20) =
    some ([2],20,none,[true,false,false,true,false]) := by rfl
example : report (rebuild 16) =
    some ([2],16,none,[true,false,false,true,false]) := by rfl
example : report (fun a => .scope 1 (rebuild 20 a)) = report (rebuild 20) := by rfl
example : report (fun a => .scope 2 (rebuild 20 a)) = none := by rfl
example : report (fun a => .seq (.scope 2 .skip) (rebuild 20 a)) =
    report (rebuild 20) := by rfl
example : report (fun a => .seq (rebuild 20 a) (release a (.ref 8))) = none := by rfl
example : report (rebuild 12) = none := by rfl
example : report (rebuild 21) = none := by rfl
example : report (fun a => .act ⟨.internal,revoke a.store.memory ⟨12,1,0⟩⟩) =
    none := by rfl
example : report (fun a => .seq (third a) (.scope 3 (release a (.slot 3)))) =
    none := by rfl
example : report drain =
    some ([2,1],16,none,[false,false,false,false,false]) := by rfl

-- 所有槽从空堆重新执行。原址重建后读旧别名仍然失败。
example : ProtectionTests.observe (rebuild 16) =
    some ([2,1],some 1,none,none) := by rfl

end SHITalgebra.Storage.ImpactTests

namespace SHITalgebra.Storage.AlternativesTests
open Protection (Code)
open ProtectionTests (pairWithRefs release third)
open ImpactTests (rebuild)
open Alternatives (accept collect capacityPlans)

-- 两条计划都为槽 3 申请四格。第一条直接用尾部，第二条先更换槽 2 的存储。
-- remaining 是选择策略的输入，不从这份固定布局推导。
def relocate (a : Arena.State) : Code :=
  .seq (rebuild 20 a) (.act ⟨.create 3 33 ⟨16,4,0⟩,a.store.memory⟩)

def report (make : Arena.State → List Code) := do
  let (a,_) ← pairWithRefs
  let plans := make a
  let lost ← collect a.store plans
  return (lost, [[],[1],[2],[1,2],[1,1],[3]].map (accept a.store plans))

def room (lower : Nat) := report fun a => capacityPlans lower 4 (third a) (relocate a)

example : room 3 = some ([2],[true,true,false,false,true,false]) := by rfl
example : room 4 = some ([],[true,true,true,true,true,false]) := by rfl
example : room 5 = room 4 := by rfl
example : room 0 = room 3 := by rfl
example : report (fun a => [relocate a,third a]) = room 3 := by rfl
example : report (fun a => [third a,relocate a,release a (.slot 1)]) =
    some ([2,1],[true,false,false,false,false,false]) := by rfl
example : report (fun a => [relocate a,relocate a]) =
    some ([2,2],[true,true,false,false,true,false]) := by rfl
example : report (fun _ => []) = some ([],[false,false,false,false,false,false]) := by rfl
example : report (fun a => [third a,rebuild 12 a]) = none := by rfl
example : report (fun a => [rebuild 12 a,third a]) = none := by rfl
example : report (fun a => [third a,.scope 2 (relocate a)]) = none := by rfl

def chosen (remaining : Nat) (active : List Slot) := do
  let (a,_) ← pairWithRefs
  let plan := Alternatives.select remaining 4 (third a) (relocate a)
  let out ← Protection.check active a.store plan
  return ((out.block 2).base,(out.block 3).base,out.table.lookup (.ref 8))

-- 若误把下界 3 当成 4，检查会允许保护槽 2，运行时却可以选中冲突分支。
example : chosen 3 [2] = none := by rfl
example : chosen 4 [2] = some (16,20,some 2) := by rfl
example : chosen 3 [1] = some (20,16,none) := by rfl
example : chosen 4 [1] = some (16,20,some 2) := by rfl

end SHITalgebra.Storage.AlternativesTests

namespace SHITalgebra.Storage.ReadJoinTests
open Protection (Code)
open ProtectionTests (pairWithRefs third release)
open AlternativesTests (relocate)
open ReadJoin (Source limit allows ownerLimit)

def current : Source := ⟨.slot 2,2⟩
def old : Source := ⟨.ref 8,2⟩
def branches (a : Arena.State) := [third a,relocate a]
def bound (src : Source) (make : Arena.State → List Code) (active : List Slot := []) := do
  let (a,_) ← pairWithRefs
  limit a.store active src (make a)

example : bound current branches = some 4 := by rfl
example : bound old branches = none := by rfl
example : bound old (fun a => [third a]) = some 4 := by rfl
example : bound old (fun a => [third a,ImpactTests.rebuild 16 a]) = none := by rfl
example : bound ⟨.ref 7,1⟩ branches = some 5 := by rfl
example : bound ⟨.ref 7,2⟩ branches = none := by rfl
example : bound current branches [1] = some 4 := by rfl
example : bound current branches [2] = none := by rfl
example : bound current (fun _ => []) = none := by rfl
example : bound current (fun a => [third a,release a (.ref 8)]) = none := by rfl
example : bound current (fun a => [third a,ImpactTests.rebuild 12 a]) = none := by rfl

def shorter (a : Arena.State) : Code :=
  .seq (release a (.ref 8)) (.act ⟨.create 2 44 ⟨20,2,0⟩,a.store.memory⟩)
def mixed := bound current (fun a => [third a,shorter a,relocate a])
example : mixed = some 2 := by rfl
example : bound current (fun a => [shorter a,third a]) = mixed := by rfl
example : allows mixed 1 = true := by rfl
example : allows mixed 2 = false := by rfl

-- 同一个名字指向不同槽时，底层槽都还活着也不能凭槽号绕过公共名字表。
def named (right : Slot) := do
  let (a,_) ← pairWithRefs
  let names := Owner.SharedScope.meet [(42,2)] [(42,right)]
  ownerLimit a.store [] names 42 (branches a)
example : named 2 = some 4 := by rfl
example : named 3 = none := by rfl

-- 在参考堆执行同一条整槽读，另外观察选中布局中偏移 i 的地址和存储世代。
def observe (src : Source) (remaining i : Nat) := do
  let (a,initial) ← pairWithRefs
  let stay := third a
  let move := relocate a
  let plans := Alternatives.capacityPlans 3 4 stay move
  guard (allows (limit a.store [] src plans) i)
  let path := Protection.erase (Alternatives.select remaining 4 stay move)
  let u ← Storage.run a.store path
  let h ← SHITalgebra.run (Storage.erase (initial ++ path) ++ [Op.use src.place .read])
  let addr := ReadJoin.address u src.slot i
  return (addr,u.memory addr,h.acc,h.epoch src.slot,h.lookup (.ref 8))

example : observe current 4 0 = some (16,some 0,22,0,some 2) := by rfl
example : observe current 3 0 = some (20,some 0,77,1,none) := by rfl
example : observe current 3 3 = some (23,some 0,77,1,none) := by rfl
example : observe current 4 4 = none := by rfl
example : observe old 4 0 = none := by rfl
example : observe old 3 0 = none := by rfl

end SHITalgebra.Storage.ReadJoinTests

namespace SHITalgebra.Storage.WriteJoinTests
open Protection (Code)
open ProtectionTests (pairWithRefs third)
open AlternativesTests (relocate)
open WriteJoin (Context allow)

-- 名字 42 是 B 的所有者，43 只在分支内借用 B，44 是外层借用名。
def env : Owner.Env := put Owner.empty 42 (some 2)
def localRead : Owner.Borrow.Code := .borrow .shared 42 43 (.atom (.read 43))
def after (loans : Owner.Borrow.Loans) (x : Owner.Name) :=
  (Owner.Borrow.compile loans env (.seq localRead (.atom (.write x 99)))).map Prod.snd

example : after {} 42 = some [.read 42,.write 42 99] := by rfl
example : after {} 43 = none := by rfl
example : (Owner.Borrow.compile {} env
    (.borrow .shared 42 43 (.atom (.write 42 99)))).isNone = true := by rfl
example : (Owner.Borrow.compile {} env
    (.borrow .shared 42 44 (.seq localRead (.atom (.write 42 99))))).isNone = true := by rfl

def outer (active : List Slot) : Context := ⟨{},active,[(42,2)]⟩
def stay (a : Arena.State) : Code := .scope 2 (third a)
def safe (a : Arena.State) := [stay a,relocate a]
def both (a : Arena.State) := [stay a,third a]
def checkWrite (ctx : Context) (plans : Arena.State → List Code) (i : Nat := 0) := do
  let (a,_) ← pairWithRefs
  return allow a.store ctx 42 2 i (plans a)

example : checkWrite (outer []) safe = some true := by rfl
example : checkWrite (outer [1]) safe 3 = some true := by rfl
example : checkWrite (outer []) safe 4 = some false := by rfl
example : checkWrite (outer []) (fun a => [third a,.scope 2 (relocate a)]) =
    some false := by rfl
example : checkWrite (outer []) (fun a => [third a,.seq (relocate a) (.scope 2 .skip)]) =
    some true := by rfl
example : checkWrite {(outer []) with names := [(42,1)]} safe = some false := by rfl

-- 两条路径均未释放 B，均能通过读取检查。阻止写入的只有外层借用。
example : ReadJoinTests.bound ReadJoinTests.current both [2] = some 4 := by rfl
example : checkWrite (outer []) both = some true := by rfl
example : checkWrite (outer [2]) both = some false := by rfl
example : checkWrite (outer [2,2]) both = some false := by rfl
def nested := do
  let l ← Owner.Borrow.enter {} env .shared 42 44
  let allowed ← checkWrite {(outer []) with loans := l} both
  return ((after l 42).isSome,allowed)
example : nested = some (false,false) := by rfl

-- 写入以所选路径的实际出口为准。记录地址、A 和 B 的值、B 的世代及旧别名。
def observe (remaining : Nat) := do
  let (a,initial) ← pairWithRefs
  guard (allow a.store (outer [1]) 42 2 0 (safe a))
  let path := Protection.erase (Alternatives.select remaining 4 (stay a) (relocate a))
  let u ← Storage.run a.store path
  let h ← SHITalgebra.run (Storage.erase (initial ++ path) ++ [Op.use (.slot 2) (.write 99)])
  return (ReadJoin.address u 2 0,h.data 1,h.data 2,h.epoch 2,h.lookup (.ref 8))

example : observe 4 = some (16,some 11,some 99,0,some 2) := by rfl
example : observe 3 = some (20,some 11,some 99,1,none) := by rfl

end SHITalgebra.Storage.WriteJoinTests

namespace SHITalgebra.Storage.LoanJoinTests
open Owner hiding check run
open ProtectionTests (pairWithRefs third)
open WriteJoinTests (env outer both safe)
open LoanJoin (prepare nest)

-- B = 42，x = 43，y = 44。分别试验三处写入，避免一处拒绝遮住后面的结果。
def readY : Borrow.Code := .borrow .shared 43 44 (.atom (.read 44))
def write (x n : Name) := Borrow.Code.atom (.write x n)
def withB (code : Borrow.Code) := Borrow.Code.seq (.atom (.create 42 2 22)) code
def inside (x : Name) := withB (.borrow .excl 42 43 (.seq readY (write x 66)))
def outside (x : Name) := withB (.seq (.borrow .excl 42 43 readY) (write x 99))
def verdict := [Borrow.check (inside 43),Borrow.check (inside 42),Borrow.check (outside 42)]

example : verdict = [true,false,true] := by rfl
example : Borrow.check (inside 44) = false := by rfl
example : Borrow.check (outside 43) = false := by rfl
example : Borrow.check (outside 44) = false := by rfl
example : Borrow.check (withB (.borrow .excl 42 43
    (.borrow .shared 43 44 (write 43 1)))) = false := by rfl
example : Borrow.check (withB (.borrow .excl 42 43
    (.borrow .shared 43 44 (.atom (.read 42))))) = false := by rfl

-- 内层写回后，B 读到 66。再由 B 写入 99，整个过程没有重建槽。
def complete := withB (.seq
  (.borrow .excl 42 43 (.seq (nest 43 (.atom (.read 46)) [44,45,46]) (write 43 66)))
  (.seq (.atom (.read 42)) (write 42 99)))
def result := (Borrow.run complete).map fun (_,h) => (h.acc,h.data 2,h.epoch 2)
example : result = some (66,some 99,0) := by rfl
example : Borrow.emit complete = some [.create 42 2 22,.read 42,.write 42 66,
    .read 42,.write 42 99] := by rfl

-- 退出最内层仍有共享层，不能写 x。独占转借退出后只恢复直接出借者。
def pending := withB (.borrow .excl 42 43 (.borrow .shared 43 44
    (.seq (nest 44 (.atom (.read 46)) [45,46]) (write 43 11))))
example : Borrow.check pending = false := by rfl
def relend (x : Name) := withB (.borrow .excl 42 43 (.borrow .excl 43 44
    (.seq (nest 44 (.atom (.read 46)) [45,46]) (write x 11))))
example : Borrow.check (relend 44) = true := by rfl
example : Borrow.check (relend 43) = false := by rfl
example : Borrow.check (relend 42) = false := by rfl

-- B 从独占借出之时就固定存储，允许申请兄弟块，拒绝途中释放再重建。
def allowed (ctx : WriteJoin.Context) (plans : Arena.State → List Protection.Code)
    (i : Nat := 0) := do
  let (a,_) ← pairWithRefs
  return (prepare a.store ctx env 42 43 2 i (plans a)).isSome

example : allowed (outer [1]) both 3 = some true := by rfl
example : allowed (outer []) both 4 = some false := by rfl
example : allowed (outer [2]) both = some false := by rfl
example : allowed (outer []) safe = some false := by rfl
example : allowed (outer []) (fun a => [third a,ImpactTests.rebuild 16 a]) =
    some false := by rfl
example : allowed (outer []) (fun _ => []) = some false := by rfl

def combined := do
  let (a,initial) ← pairWithRefs
  let loan ← prepare a.store (outer [1]) env 42 43 2 0 (both a)
  let (_,ops) ← Borrow.compile loan env (.seq readY (write 43 66))
  let (_,raw) ← Owner.lower env ops
  let path := Protection.erase (third a)
  let u ← Storage.run a.store path
  let h ← SHITalgebra.run (Storage.erase (initial ++ path) ++ raw)
  return ((u.block 2).base,h.acc,h.data 1,h.data 2,h.data 3,h.epoch 2,h.lookup (.ref 8))
example : combined = some (16,22,some 11,some 66,some 33,0,some 2) := by rfl

end SHITalgebra.Storage.LoanJoinTests

namespace SHITalgebra.Storage.LoanPinsTests
open LoanPins
open ProtectionTests (pairWithRefs release third)

-- A = 41，B = 42，槽号故意与名字不同。独占 B，转借两次仍只保护槽 2。
def env := put WriteJoinTests.env 41 (some 1)
def base := start env
def outer := enter base .excl 42 43
def nested := do
  let x ← outer
  let y ← enter x .shared 43 44
  let z ← enter y .shared 44 45
  return (x.pins,y.pins,z.pins)

example : nested = some ([2],[2,2],[2,2,2]) := by rfl
example : (enter base .shared 43 44).isNone = true := by rfl
example : (enter base .shared 42 41).isNone = true := by rfl
example : (outer.bind fun x => enter x .shared 42 44).isNone = true := by rfl
example : (outer.bind fun x => enter x .shared 43 44 >>= fun y =>
    enter y .excl 44 45).isNone = true := by rfl

-- 实际退出内层时，B 的保护不能因转借结束而消失。用别名 8 尝试释放。
def verdict := do
  let (a,_) ← pairWithRefs
  let x ← outer
  let y ← enter x .shared 43 44
  let canFree := fun f views => (LoanPins.check (env := env) f views a.store
    (release a (.ref 8))).isSome
  return [canFree y [],canFree x [],canFree base [],canFree base [2]]

example : verdict = some [false,false,true,false] := by rfl

def trial (make : Arena.State → Protection.Code) (views : List Slot := []) := do
  let (a,_) ← pairWithRefs
  let x ← outer
  return (LoanPins.check x views a.store (make a)).isSome
example : trial (fun a => release a (.slot 2)) = some false := by rfl
example : trial (ImpactTests.rebuild 16) = some false := by rfl
example : trial (fun a => release a (.ref 7)) = some true := by rfl
example : trial (fun a => release a (.ref 7)) [1] = some false := by rfl
example : trial third [1] = some true := by rfl

-- 内层共享 B 的同时把 A 移给 47，退出后用实际名字表借出 A。
def moved (name : Owner.Name) := do
  let x := outer.get (by rfl)
  let code := Owner.Borrow.Code.borrow .shared 43 44 (.atom (.move 41 47))
  let next := Owner.transfer env 41 47
  let table : Table := {live := fun s => s == 1 || s == 2}
  let after := resume (body := code) (next := next) (ops := [.move 41 47])
    (t := table) (u := table) x (by rfl) (by rfl)
  let both ← enter after .shared name 45
  return both.pins
example : moved 47 = some [1,2] := by rfl
example : moved 41 = none := by rfl
example : moved 44 = none := by rfl

-- 从 A 的借用自动得到保护，借出 B 时仍要保留 A。独立视图也能阻止独占。
def plan (make : Arena.State → Protection.Code) (views : List Slot := []) := do
  let (a,_) ← pairWithRefs
  let f ← enter base .shared 41 45
  let g ← prepare a.store f views [(42,2)] 42 43 2 0 [third a,make a]
  return g.pins
example : plan (fun _ => .skip) = some [2,1] := by rfl
example : plan (fun a => release a (.ref 7)) = none := by rfl
example : plan (fun a => release a (.ref 8)) = none := by rfl
example : plan third [2] = none := by rfl

end SHITalgebra.Storage.LoanPinsTests

namespace SHITalgebra.Storage.ViewPinsTests
open ProtectionTests (pairWithRefs release third)
open ViewPins (slice read)

-- A = 41，B = 42。B 的原块为 [16,20)，父切片为 [17,19)，子切片为 [18,19)。
def base := ViewPins.start LoanPinsTests.base
def parent (st : State) := slice base st 42 43 1 3
def nested := do
  let (a,_) ← pairWithRefs
  let p ← parent a.store
  let q ← slice p a.store 43 44 1 2
  let r ← slice q a.store 44 45 0 1
  return (r.owner.loans.root 45,r.owner.pins,read r 43 0,read r 44 0,read r 45 0,
    read r 45 1,read r 43 2)
example : nested = some (42,[2,2,2],some 17,some 18,some 18,none,none) := by rfl

def attempt (x y lo hi : Nat) := do
  let (a,_) ← pairWithRefs
  let p ← parent a.store
  return (slice p a.store x y lo hi).isSome
example : attempt 43 44 0 2 = some true := by rfl
-- 相对根有空间，直接父切片不够长。
example : attempt 43 44 1 3 = some false := by rfl
example : attempt 43 44 2 1 = some false := by rfl
example : attempt 43 41 0 1 = some false := by rfl
example : attempt 43 43 0 1 = some false := by rfl
example : attempt 44 45 0 1 = some false := by rfl

-- 空切片仍保留根。通过旧别名释放、同址重建和整槽写均被拒绝。
def trial (lo hi : Nat) := do
  let (a,_) ← pairWithRefs
  let p ← parent a.store
  let q ← slice p a.store 43 44 lo hi
  let canFree := fun f => (ViewPins.check f a.store (release a (.ref 8))).isSome
  return (read q 44 0,canFree q,canFree p,canFree base,
    (ViewPins.check q a.store (ImpactTests.rebuild 16 a)).isSome,
    [42,43,44].map fun x => (Owner.Borrow.authorize q.owner.loans (.write x 1)).isSome)
example : trial 1 2 = some (some 18,false,false,true,false,[false,false,false]) := by rfl
example : trial 2 2 = some (none,false,false,true,false,[false,false,false]) := by rfl

-- 子块的分配留在实际出口。父名字可读，已退出的子名字不可读、不可继续转借。
def exitPath := do
  let (a,_) ← pairWithRefs
  let p ← parent a.store
  let q ← slice p a.store 43 44 1 2
  let u ← ViewPins.check q a.store (third a)
  let releaseB := Protection.Code.act ⟨.use (.ref 8) .free,u.memory⟩
  let v ← ViewPins.check base u releaseB
  return (read p 43 1,read p 44 0,(slice p u 44 45 0 1).isSome,
    (ViewPins.check p u releaseB).isSome,v.table.live 2,v.table.live 3)
example : exitPath = some (some 18,none,false,false,false,true) := by rfl

-- 两个独立数组的视图和整槽借用都走同一份保护列表。
def together := do
  let (a,_) ← pairWithRefs
  let p ← parent a.store
  let q ← slice p a.store 41 44 0 3
  let r ← slice q a.store 43 45 0 1
  let canFree := fun f n => (ViewPins.check f a.store (release a (.slot n))).isSome
  return (r.owner.pins,read r 44 2,read r 45 0,canFree r 1,canFree r 2,canFree p 1)
example : together = some ([2,1,2],some 10,some 17,false,false,true) := by rfl

def withLoan := do
  let (a,_) ← pairWithRefs
  let x ← LoanPinsTests.outer
  let p ← slice (ViewPins.start x) a.store 43 44 1 3
  let q ← slice p a.store 44 45 1 2
  return (q.owner.pins,read q 45 0,(slice q a.store 42 46 0 1).isSome,
    (Owner.Borrow.authorize q.owner.loans (.write 43 0)).isSome,
    (Owner.Borrow.authorize x.loans (.write 43 0)).isSome,
    (LoanPins.check x [] a.store (release a (.ref 8))).isSome)
example : withLoan = some ([2,2,2],some 18,false,false,true,false) := by rfl

end SHITalgebra.Storage.ViewPinsTests

namespace SHITalgebra.Storage.SplitPinsTests
open Owner
open ProtectionTests (pairWithRefs release third)
open ViewPinsTests (base)

-- B 的四个字节位于 [16,20)。以两个相对下标分别写入分界线两侧。
def halves : Split.Pieces := [(some 51,2),(some 52,2)]
def write (x i v : Nat) := SharedView.Code.access x i (.write v)
def both := SharedView.Code.seq (write 51 1 11) (write 52 0 22)
def attempt (body : SharedView.Code) (parts : Split.Pieces := halves) := do
  let (a,_) ← pairWithRefs
  return (SplitPins.check base a.store 42 parts body .skip).isSome

def boundary := do
  let (a,_) ← pairWithRefs
  let (trace,u) ← SplitPins.check base a.store 42 halves both (third a)
  let data := trace.foldl Split.apply {}
  let v ← ViewPins.check base u (.act ⟨.use (.ref 8) .free,u.memory⟩)
  return (trace.map Split.Event.addr,[16,17,18,19].map data.data,u.table.live 2,
    v.table.live 2,v.table.live 3)
example : boundary = some ([17,18],[0,11,22,0],true,false,true) := by rfl
example : attempt (write 51 2 11) = some false := by rfl
example : attempt (write 52 2 22) = some false := by rfl
example : attempt (write 42 0 33) = some false := by rfl
example : attempt (.access 42 0 .read) = some false := by rfl
example : attempt .skip [(some 51,3),(some 52,2)] = some false := by rfl
example : attempt .skip [(some 51,2),(some 51,2)] = some false := by rfl
example : attempt .skip [(some 41,4)] = some false := by rfl
example : attempt (.share 51 41 0 1 .skip) = some false := by rfl
example : attempt (write 51 0 11) [(some 51,0),(some 52,4)] = some false := by rfl

-- 左段共享，右段仍能再拆分并写入。退出共享后左段可写。
def mixed := SharedView.Code.share 51 53 0 1
    (.seq (.split 52 [(none,1),(some 54,1)] (write 54 0 99)) (.access 53 0 .read))
def observe := do
  let (a,_) ← pairWithRefs
  let (trace,_) ← SplitPins.check base a.store 42 halves (.seq mixed (write 51 0 88)) .skip
  let data := trace.foldl Split.apply {data := fun _ => 7}
  return (trace.map Split.Event.addr,data.acc,data.data 16,data.data 19)
example : observe = some ([19,16,16],7,88,99) := by rfl
example : attempt (.share 51 53 0 1 (write 51 1 88)) = some false := by rfl
example : attempt (.seq mixed (.access 53 0 .read)) = some false := by rfl

def storage (make : Arena.State → Protection.Code) (body : SharedView.Code := .skip) := do
  let (a,_) ← pairWithRefs
  return (SplitPins.check base a.store 42 halves body (make a)).isSome
example : storage (fun a => release a (.ref 8)) = some false := by rfl
example : storage (ImpactTests.rebuild 16) = some false := by rfl
example : storage AlternativesTests.relocate = some false := by rfl
example : storage (fun a => release a (.ref 7)) = some true := by rfl

-- 即便借出空段且不产生访问事件，也不能提前释放底层块。无关块仍可释放。
example : storage (fun a => release a (.ref 8)) (.share 51 53 0 0 .skip) = some false := by rfl
example : storage (fun a => release a (.ref 7)) (.share 51 53 0 0 .skip) = some true := by rfl

-- 独占借给 43 后只有它可以拆分。转借为共享后连 43 也须等待。
def permissions := do
  let (a,_) ← pairWithRefs
  let x ← LoanPinsTests.outer
  let p := ViewPins.start x
  let q ← ViewPins.slice p a.store 43 44 0 4
  let can := fun frame name =>
    (SplitPins.check (env := LoanPinsTests.env) frame a.store name halves both .skip).isSome
  return [can p 42,can p 43,can q 42,can q 43,can q 44,can p 43]
example : permissions = some [false,true,false,false,false,true] := by rfl

def sibling := do
  let (a,_) ← pairWithRefs
  let f ← ViewPins.slice base a.store 41 43 0 2
  let can := fun code => (SplitPins.check f a.store 42 halves both code).isSome
  return [can (third a),can (release a (.ref 7)),can (release a (.ref 8)),
    (SplitPins.check f a.store 42 [(some 43,4)] .skip .skip).isSome]
example : sibling = some [true,false,false,false] := by rfl

end SHITalgebra.Storage.SplitPinsTests
