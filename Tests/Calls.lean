import SHITalgebra.Derived.Models

namespace SHITalgebra.CallTests
open Owner Owner.Nested Owner.Call

def setup : List Instr :=
  [.create 10 1 17,.create 11 2 18,.create 20 3 23,.create 30 4 40,.create 31 5 50]

-- a 的两个字段和 b 各占一槽，共用分配器 30。30 自身依赖 31。
def d : Boundary :=
  { keep := .pair (.owned 10) (.variant 0 (.owned 11)), arg := .owned 20,
    links := [(1,4),(2,4),(3,4),(4,5)] }

def sample : Program where
  init := []
  test := [.read 20]
  before := [.create 6 6 60]
  arms b := if b then .leaf ⟨[.write 20 42],.caller 20⟩ else .leaf ⟨[.write 20 45],.stop⟩
  after := [.write 20 99]
  result := 20
  ret := 9

def accept (b : Boundary) (p : Program) :=
  ((Frame.start.advance setup).bind fun f => Call.check f b p).isSome

def base (p : Program) :=
  ((Frame.start.advance setup).bind fun f => Nested.check f p).isSome

def observe (cs : Schedule) := do
  let f ← Frame.start.advance setup
  let (_,pl) ← Call.check f d sample
  let (e,h) ← Owner.run (setup ++ (Nested.run pl [cs]).code)
  return (e 10,e 11,e 20,e 9,h.data 1,h.data 2,h.epoch 1,h.data 3,h.data 4,h.data 5,h.data 6)

example : accept d sample = true := by rfl
example : observe .done =
    some (some 1,some 2,none,some 3,some 17,some 18,0,some 99,some 40,some 50,none) := by rfl
example : observe (.round true [] .done) =
    some (some 1,some 2,none,some 3,some 17,some 18,0,some 42,some 40,some 50,none) := by rfl
example : observe (.round false [] .done) = observe .done := by rfl

def restore : Program := { sample with init := [.write 10 999,.write 10 17] }
example : base restore = true := by rfl
example : accept d restore = false := by rfl
example : accept d { sample with test := [.read 11] } = false := by rfl
example : accept d { sample with after := [.write 30 0] } = false := by rfl
example : accept d { sample with init := [.move 10 12] } = false := by rfl
example : accept d { sample with init := [.free 10,.create 10 1 17] } = false := by rfl
example : accept d { sample with before := [.create 6 1 60] } = false := by rfl
example : accept d { sample with ret := 10 } = false := by rfl

def inner (x : Name) : Program :=
  { sample with
    arms := fun _ =>
      .loop [] [.read 20] (fun c => if c then .leaf ⟨[.read x],.again⟩ else .leaf ⟨[],.stop⟩)
        (.leaf ⟨[],.stop⟩) }
example : accept d (inner 20) = true := by rfl
example : base (inner 10) = true := by rfl
example : accept d (inner 10) = false := by rfl

def extra (z : Name) : Boundary := { d with arg := .pair d.arg (.owned z) }
example : accept (extra 11) sample = false := by rfl
example : accept (extra 20) sample = false := by rfl
example : accept (extra 99) sample = false := by rfl
example : accept (extra 30) sample = false := by rfl
example : accept (extra 31) sample = false := by rfl
example : accept { d with links := [(1,77)] } sample = false := by rfl
example : accept { d with arg := .plain } sample = false := by rfl
example : accept { d with keep := .plain } restore = false := by rfl

def resume (cs : Schedule) := do
  let f ← Frame.start.advance setup
  let (_,pl) ← Call.check f d sample
  let tail : List Instr := [.read 10,.free 9,.free 11,.free 10,.free 30,.free 31]
  let (_,h) ← Owner.run (setup ++ (Nested.run pl [cs]).code ++ tail)
  return (h.acc,h.data 1,h.data 3,h.epoch 1)
example : resume .done = some (17,none,none,1) := by rfl
example : resume (.round true [] .done) = some (17,none,none,1) := by rfl

end SHITalgebra.CallTests

namespace SHITalgebra.CallEraseTests
open Owner CallTests

def observeSlots (s : Nested.Schedule) := do
  let f ← Frame.start.advance setup
  let plan ← CallErase.build f d sample
  let (_, h) ← Owner.run setup
  let (last, dest) ← NestedErase.exec plan [s] h
  return (dest, [1,2,3,4,5,6].map last.data)

example : observeSlots (.round true [] .done) =
    some (.caller,[some 17,some 18,some 42,some 40,some 50,none]) := by rfl
example : observeSlots .done =
    some (.caller,[some 17,some 18,some 99,some 40,some 50,none]) := by rfl
-- 偷取调用者的槽后再改回原值，普通路径能通过，调用边界仍拒绝。
example : base restore = true := by rfl
example : ((Frame.start.advance setup).bind fun f => CallErase.build f d restore) = none := by rfl

end SHITalgebra.CallEraseTests

namespace SHITalgebra.SummaryTests
open Owner Owner.Nested

def layout : Summary.Layout := ⟨[20,6,9],[3,6]⟩
def arg : Aggregate.Value := .owned 20
def verify (w : Summary.Layout) (p : Program) := do
  let input ← Frame.start.advance [.create 20 3 0]
  Summary.verify w arg input p

def verified := verify layout CallTests.sample

def first := CallTests.setup
def second : List Instr := [.create 10 8 81,.create 20 3 123,.create 77 7 71]
def keep : Aggregate.Value := .owned 10

def atSite (setup : List Instr) (deps : Bundle.Links := []) := do
  let v ← verified
  let c ← Frame.start.advance setup
  v.apply c keep deps

def observe (setup : List Instr) (deps : Bundle.Links := []) := do
  let k ← atSite setup deps
  return (k.env 10,k.env 20,k.env 9,k.env 77,k.table.live 6)

example : verified.isSome = true := by rfl
example : observe first CallTests.d.links = some (some 1,none,some 3,none,false) := by rfl
example : observe second = some (some 8,none,some 3,some 7,false) := by rfl
example : ((atSite second).bind fun k =>
    k.advance [.read 10,.read 9,.free 9,.free 10,.free 77]).isSome = true := by rfl
example : ((atSite second).bind fun k => k.advance [.read 20]).isSome = false := by rfl
example : ((atSite second).bind fun k => k.advance [.free 9,.free 9]).isSome = false := by rfl
example : ((atSite second).bind fun k => k.advance [.read 6]).isSome = false := by rfl

-- 入口形参不在、位置不同、临时名或返回名被占、匿名槽已占、保留树依赖参数。
example : (atSite [.create 10 8 1]).isSome = false := by rfl
example : (atSite [.create 10 8 1,.create 20 4 2]).isSome = false := by rfl
example : (atSite (.create 6 2 1 :: second)).isSome = false := by rfl
example : (atSite (.create 9 2 1 :: second)).isSome = false := by rfl
example : (atSite (.create 88 6 1 :: second)).isSome = false := by rfl
example : (atSite second [(8,3)]).isSome = false := by rfl
example : (atSite second [(8,7),(7,3)]).isSome = false := by rfl
example : (atSite second [(8,7),(3,7)]).isSome = true := by rfl

-- 函数体检查不能遗漏临时名、返回名、输入槽或临时槽。
example : (verify ⟨[20,9],[3,6]⟩ CallTests.sample).isSome = false := by rfl
example : (verify ⟨[20,6],[3,6]⟩ CallTests.sample).isSome = false := by rfl
example : (verify ⟨layout.names,[6]⟩ CallTests.sample).isSome = false := by rfl
example : (verify ⟨layout.names,[3]⟩ CallTests.sample).isSome = false := by rfl
example : (verify layout (CallTests.inner 20)).isSome = true := by rfl
example : (verify layout (CallTests.inner 10)).isSome = false := by rfl

-- 在同一个调用者中依次使用同一契约。第二次调用前须交回 b。
def twice (handoff : List Instr) := do
  let v ← verified
  let c ← Frame.start.advance second
  let mid ← v.apply c keep []
  let ready ← mid.advance handoff
  let last ← v.apply ready keep []
  return (last.env 10,last.env 9,last.env 20)
example : twice [.move 9 20] = some (some 8,some 3,none) := by rfl
example : twice [] = none := by rfl

def executeAt (setup : List Instr) (cs : Schedule) := do
  let input ← Frame.start.advance [.create 20 3 0]
  let (q,pl) ← Summary.compile layout arg input CallTests.sample
  let c ← Frame.start.advance setup
  let (exitEnv,_) ← Summary.link q c keep []
  let (actual,h) ← Owner.run (setup ++ (Nested.run pl [cs]).code ++ [Instr.read 10])
  return (exitEnv 9,actual 9,h.data 3,h.acc)
example : executeAt first .done = some (some 3,some 3,some 99,17) := by rfl
example : executeAt second (.round true [] .done) = some (some 3,some 3,some 42,81) := by rfl

end SHITalgebra.SummaryTests

namespace SHITalgebra.RenameTests
open Owner Owner.Nested Owner.Rename

def images (pairs : Numbering.Pairs) := do
  let p ← Numbering.solve pairs
  return [1,2,3,4].map p.toActual

example : images [] = some [1,2,3,4] := by rfl
example : images [(1,2),(2,3),(3,1)] = some [2,3,1,4] := by rfl
example : images [(1,2),(1,2)] = some [2,1,3,4] := by rfl
example : images [(1,2),(1,3)] = none := by rfl
example : images [(1,3),(2,3)] = none := by rfl

-- 样板形参 20 占槽 3，结果名 9，临时名 6 占槽 6。
-- 调用者恰有同号的其他资源。这些资源仍应保持原值。
def setup : List Instr :=
  [.create 10 8 100,.create 11 12 200,.create 20 3 300,.create 6 6 600,.create 9 9 900]
def a : Site := ⟨[10],[(9,40),(6,60)],[(6,16)]⟩
def b : Site := ⟨[11],[(9,41),(6,60)],[(6,16)]⟩
def siteOK (site : Site) (links : Bundle.Links := []) : Bool :=
  (do
    let v ← SummaryTests.verified
    let f ← Frame.start.advance setup
    Rename.link v f site (.owned 11) links).isSome

example : siteOK a = true := by rfl
example : siteOK { a with args := [] } = false := by rfl
example : siteOK { a with args := [10,11] } = false := by rfl
example : siteOK { a with args := [77] } = false := by rfl
example : siteOK b = false := by rfl
example : siteOK { a with names := [(9,10),(6,60)] } = false := by rfl
example : siteOK { a with names := [(9,40)] } = false := by rfl
example : siteOK { a with names := [(6,60)] } = false := by rfl
example : siteOK { a with slots := [] } = false := by rfl
example : siteOK { a with slots := [(6,8)] } = false := by rfl
example : siteOK { a with slots := [(6,12)] } = false := by rfl
example : siteOK { a with slots := [(3,12),(6,16)] } = false := by rfl
example : siteOK a [(12,8)] = false := by rfl
example : siteOK a [(12,3),(3,8)] = false := by rfl
example : siteOK a [(12,3),(8,3)] = true := by rfl

-- 两个独立形参不能合并成同一个实参。第二个参数虽只读，也必须有独立所有权。
def twoArgs (args : List Name) := (do
  let input ← Frame.start.advance [.create 20 3 0,.create 21 4 1]
  let p := { CallTests.sample with test := [Instr.read 20,Instr.read 21] }
  let v ← Summary.verify ⟨[20,21,6,9],[3,4,6]⟩ (.pair (.owned 20) (.owned 21)) input p
  let start ← Frame.start.advance setup
  Rename.link v start { a with args } .plain []).isSome
example : twoArgs [10,11] = true := by rfl
example : twoArgs [11,10] = true := by rfl
example : twoArgs [10,10] = false := by rfl

-- 载荷 3 和 20 与形参槽号和名字相同，仍应保留原值。
def payload := do
  let c ← Frame.start.advance setup
  let v ← SummaryTests.verified
  let (r,_) ← Rename.link v c a .plain []
  match r.instr (.create 6 6 3), r.instr (.write 20 20) with
  | .create x s n, .write y m => return (x,s,n,y,m)
  | _, _ => none
example : payload = some (60,16,3,10,20) := by rfl

-- 两次使用同一个已验证摘要。再执行实际指令，与静态出口对照。
def twice (first second : Schedule) := do
  let input ← Frame.start.advance [.create 20 3 0]
  let (v,plan) ← (match ok : Summary.compile SummaryTests.layout SummaryTests.arg input CallTests.sample with
    | none => none
    | some (q,pl) => some ((⟨q,⟨_,_,_,_,_,ok⟩⟩ : Summary.Verified),pl))
  let start ← Frame.start.advance setup
  let (ra,mid) ← Rename.link v start a (.owned 11) [(8,3),(12,3)]
  let (rb,last) ← Rename.link v mid b (.owned 40) [(8,3),(12,3)]
  let tail : List Instr := [.read 40,.read 41,.read 20,.read 6,.read 9]
  let _ ← last.advance tail
  let (env,h) ← Owner.run (setup ++ Rename.code ra plan first ++ Rename.code rb plan second ++ tail)
  return (last.env 40,last.env 41,env 40,env 41,h.data 8,h.data 12,
    h.data 3,h.data 6,h.data 9,h.data 16,h.epoch 16)

def early : Schedule := .round true [] .done
example : twice early .done =
    some (some 8,some 12,some 8,some 12,some 42,some 99,some 300,some 600,some 900,none,1) := by rfl
example : twice (.round false [] .done) early =
    some (some 8,some 12,some 8,some 12,some 99,some 42,some 300,some 600,some 900,none,2) := by rfl

end SHITalgebra.RenameTests

namespace SHITalgebra.SharedCallTests
open Owner Owner.Borrow Owner.SharedCall Owner.Nested

def sumBody : Body := { result := .add 1 2 }
def sumFn := verify [1,2] sumBody
def setup (n : Nat) : List Instr := [.create 10 8 n,.create 11 9 5]

-- 在同一个控制流计划的内层臂里藏一条指令。定义处须检查未选的臂。
def nested (i : Instr) : Body :=
  { sumBody with
    prelude := .loop [.read 1] (fun b =>
      if b then .loop [] (fun _ => .leaf ⟨[i],.stop⟩) (.leaf ⟨[],.stop⟩)
      else .leaf ⟨[.read 2],.again⟩) (.leaf ⟨[.read 1],.stop⟩) }

def permits (i : Instr) := (verify [1,2] (nested i)).isSome
example : permits (.read 1) = true := by rfl
example : permits (.read 10) = false := by rfl
example : permits (.write 1 3) = false := by rfl
example : permits (.move 1 7) = false := by rfl
example : permits (.free 2) = false := by rfl
example : permits (.create 7 8 9) = false := by rfl
example : (verify [1,2] { sumBody with prelude := .leaf ⟨[],.caller 1⟩ }).isSome = false := by rfl
example : (verify [1,1] { result := .add 1 1 }).isSome = false := by rfl
example : (verify [1,2] { result := .copy 10 }).isSome = false := by rfl
example : (verify [1,2] { result := .add 1 10 }).isSome = false := by rfl

def observe (args : List Name) (n : Nat := 21) (fn : Option Verified := sumFn)
    (ss : List Schedule := []) := do
  let v ← fn
  let f ← Frame.start.advance (setup n)
  let (_,h) ← Owner.run (setup n)
  let view ← SharedCall.link v {} f args
  let (mid,result) ← invoke v view h ss
  let (e,last) ← evalWith Heap.step f.env mid [.free 10]
  return (result,mid.data 8,mid.epoch 8,e 10,last.data 8,last.epoch 8,last.data 9)

example : observe [10,10] = some (.ok 42,some 21,0,none,none,1,some 5) := by rfl
example : observe [10,11] = some (.ok 26,some 21,0,none,none,1,some 5) := by rfl
example : observe [11,10] = observe [10,11] := by rfl
example : observe [10,10] 2147483647 = some (.ok 4294967294,some 2147483647,0,none,none,1,some 5) := by rfl
example : observe [10,10] 2147483648 =
    some (.error .overflow,some 2147483648,0,none,none,1,some 5) := by rfl
example : observe [10,10] 21 (verify [1,2] (nested (.read 2)))
    [.round false [] (.round true [.round true [] .done] .done)] = observe [10,10] := by rfl
example : (observe [10]).isSome = false := by rfl
example : (observe [10,11,10]).isSome = false := by rfl
example : (observe [10,99]).isSome = false := by rfl

def allowedAt (mode : Mode) (args : List Name) (tail : Borrow.Code) := (do
  let v ← sumFn
  let f ← Frame.start.advance (setup 21)
  let l ← enter {} f.env mode 10 12
  let view ← SharedCall.link v l f args
  let (_,h) ← Owner.run (setup 21)
  let (mid,_) ← invoke v view h []
  let (_,ops) ← Borrow.compile l f.env tail
  evalWith Heap.step f.env mid ops).isSome

example : allowedAt .shared [10,12] (.atom (.read 12)) = true := by rfl
example : allowedAt .shared [12,12] (.atom (.free 10)) = false := by rfl
example : allowedAt .shared [12,12] (.atom (.write 10 1)) = false := by rfl
example : allowedAt .shared [12,12] (.atom (.move 10 7)) = false := by rfl
example : allowedAt .excl [10,10] (.atom (.read 12)) = false := by rfl
example : allowedAt .excl [12,12] (.atom (.write 12 7)) = true := by rfl
example : allowedAt .excl [12,12] (.atom (.read 10)) = false := by rfl
example : allowedAt .shared [12,12] (.atom (.read 1)) = false := by rfl

def after (before tail : List Instr) := (do
  let v ← sumFn
  let f ← Frame.start.advance (setup 21 ++ before)
  let (_,h) ← Owner.run (setup 21 ++ before)
  let view ← SharedCall.link v {} f [10,10]
  let (mid,_) ← invoke v view h []
  evalWith Heap.step f.env mid tail).isSome
example : after [] [.free 10] = true := by rfl
example : after [] [.free 10,.free 10] = false := by rfl
example : after [.move 10 15] [] = false := by rfl
example : after [.free 10,.create 15 8 30] [] = false := by rfl
example : after [] [.write 10 4,.read 10] = true := by rfl

end SHITalgebra.SharedCallTests

namespace SHITalgebra.MixedCallTests
open Owner Owner.Borrow Owner.MixedCall

-- a、b、c 各持有槽 8、9、10。替换 a 时用临时名 30、31 和新槽 12。
def setup (n : Nat) : List Instr := SharedCallTests.setup n ++ [Instr.create 13 10 77]
def site : MixedCall.Site := ⟨⟨10,30,31⟩,12,[]⟩

def allowed (t : MixedCall.Target) (args : List Name) := (do
  let v ← SharedCallTests.sumFn
  let f ← Frame.start.advance (setup 21)
  MixedCall.prepare t v {} f args).isSome

example : allowed (.into 13) [10,11] = true := by rfl
example : allowed (.into 13) [10,10] = true := by rfl
example : allowed (.into 10) [10,11] = false := by rfl
example : allowed (.into 10) [11,10] = false := by rfl
example : allowed (.into 10) [10,10] = false := by rfl
example : allowed (.into 77) [10,11] = false := by rfl
example : allowed (.into 13) [10,77] = false := by rfl
example : allowed (.assign site) [10,11] = true := by rfl
example : allowed (.assign site) [10,10] = true := by rfl
example : allowed (.assign {site with fresh := 8}) [10,11] = false := by rfl
example : allowed (.assign {site with fresh := 9}) [10,11] = false := by rfl
example : allowed (.assign {site with names := ⟨10,30,30⟩}) [10,11] = false := by rfl
example : allowed (.assign {site with names := ⟨10,11,31⟩}) [10,11] = false := by rfl
example : allowed (.assign {site with names := ⟨10,30,13⟩}) [10,11] = false := by rfl
example : allowed (.assign {site with active := [8]}) [10,11] = false := by rfl
example : allowed (.assign {site with active := [12]}) [10,11] = false := by rfl

def observe (t : MixedCall.Target) (args : List Name) (n : Nat := 21) := do
  let v ← SharedCallTests.sumFn
  let f ← Frame.start.advance (setup n)
  let (_,h) ← Owner.run (setup n)
  let (e,k,result) ← invokeAt t v {} f args h []
  return (result,e 10,k.data 8,k.epoch 8,k.data 9,k.data 10,k.data 12,e 30,e 31)

example : observe (.into 13) [10,10] =
    some (.ok 42,some 8,some 21,0,some 5,some 42,none,none,none) := by rfl
example : (observe (.into 10) [10,11]).isSome = false := by rfl
example : observe (.assign site) [10,11] =
    some (.ok 26,some 12,none,1,some 5,some 77,some 26,none,none) := by rfl
example : observe (.assign site) [10,10] =
    some (.ok 42,some 12,none,1,some 5,some 77,some 42,none,none) := by rfl
example : observe (.assign site) [10,10] 2147483648 =
    some (.error .overflow,some 8,some 2147483648,0,some 5,some 77,none,none,none) := by rfl
example : observe (.into 13) [10,10] 2147483648 =
    observe (.assign site) [10,10] 2147483648 := by rfl

def loan (m : Mode) (t : MixedCall.Target) (args : List Name) := (do
  let v ← SharedCallTests.sumFn
  let f ← Frame.start.advance (setup 21)
  let l ← enter {} f.env m 10 14
  MixedCall.prepare t v l f args).isSome
example : loan .shared (.into 13) [10,14] = true := by rfl
example : loan .shared (.into 10) [11,11] = false := by rfl
example : loan .shared (.assign site) [10,14] = false := by rfl
example : loan .excl (.into 14) [11,11] = true := by rfl
example : loan .excl (.into 14) [14,11] = false := by rfl
example : loan .excl (.into 10) [11,11] = false := by rfl
example : loan .excl (.assign site) [14,11] = false := by rfl

-- 直接 Move tmp a 不能覆盖仍有责任的目标。交接完成后只有新 a 可以再释放。
example : (Frame.start.advance [Instr.create 10 8 21,.create 30 12 26,.move 30 10]).isSome =
    false := by rfl
def cleanupAfter (tail : List Instr) := (do
  let v ← SharedCallTests.sumFn
  let f ← Frame.start.advance (setup 21)
  let (_,h) ← Owner.run (setup 21)
  let (e,k,_) ← invokeAt (.assign site) v {} f [10,11] h []
  evalWith Heap.step e k tail).isSome
example : cleanupAfter [.read 10,.free 10] = true := by rfl
example : cleanupAfter [.free 31] = false := by rfl
example : cleanupAfter [.free 30] = false := by rfl
example : cleanupAfter [.free 10,.free 10] = false := by rfl

end SHITalgebra.MixedCallTests
