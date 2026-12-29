import Tests.Calls
import Tests.Observation

namespace SHITalgebra.Owner.RecursionTests

open Recursion

-- 两个函数都用名字 4、槽 7。分支可直接读回，也可等另一层返回再读。
def body (value : Nat) (other : Fin 2) : Code 2 :=
  let after := Code.op (.read 4) .ret
  .op (.create 4 7 value) (.branch (.call other after) after)

def pair : Group 2 := fun j => if j = 0 then body 84 1 else body 42 0
def forever : Group 2 := fun j =>
  .op (.create 4 7 j.val) (.call (if j = 0 then 1 else 0) (.op (.read 4) .ret))

example : checkGroup pair = true := by rfl
example : checkGroup forever = true := by rfl
example : checkGroup (fun _ : Fin 1 => .call 0 .ret) = true := by rfl

-- 不能把调用者的名字当作自己的。检查组时也不能遗漏被调用者。
def illegal : Group 2 := fun j =>
  if j = 0 then body 84 1 else .op (.read 4) .ret
example : checkGroup illegal = false := by rfl
example : runSteps illegal [{code := illegal 0}] [true,true,true,true] = none := by rfl

-- 即使没有显式基例，仍检查可能恢复的后续代码和所有分支。
example : checkGroup (fun _ : Fin 1 =>
    .op (.create 4 7 84) (.op (.move 4 5) (.call 0 (.op (.read 4) .ret)))) = false := by rfl
example : checkGroup (fun _ : Fin 1 =>
    .branch (.call 0 .ret) (.op (.free 4) .ret)) = false := by rfl

def trace (g : Group 2) (bits : List Bool) := do
  let stack ← runSteps g [{code := g 0}] bits
  return stack.map fun (a : Activation 2) => (a.heap.data 7,a.heap.acc)

def descend := List.replicate 7 true
def unwind := List.replicate 7 false
def readBack := trace pair (descend ++ unwind.take 4)

#guard trace pair descend == some [(some 84,0),(some 42,0),(some 84,0)]
#guard readBack == some [(some 42,42),(some 84,0)]
#guard trace pair (descend ++ unwind.take 6) == some [(some 84,84)]
#guard trace pair (descend ++ unwind) == some []
#guard (trace forever (List.replicate 200 true)).map List.length == some 101

end SHITalgebra.Owner.RecursionTests

namespace SHITalgebra.Owner.RecursiveArgTests
open Recursion (Code Group)
open RecursiveArg (Arg Held checkGroup exec)

def input : Arg :=
  ⟨put empty 0 (some 7),{data := put (fun _ => none) 7 (some 11),epoch := fun _ => 9}⟩

theorem initial : Held input 0 7 9 := by
  refine ⟨⟨?_,?_⟩,?_,rfl,?_,rfl⟩
  · intro s
    by_cases eq : s = 7 <;> simp [input,project,put,empty,eq,Ne.symm]
  · intro x y s a b
    simp [input,put,empty] at a b
    exact a.1.trans b.1.symm
  · intro x s k impossible
    cases impossible
  · intro x neq
    simp [input,put,empty,neq]

-- 参数与帧内局部槽恰好都用槽号 7。形参在调用后必须读回内层最后的写入。
def body (value : Nat) (other : Fin 2) : Code 2 :=
  let after := Code.op (.read 0) (.op (.read 4) .ret)
  .op (.create 4 7 99) (.op (.write 0 value) (.branch (.call other after) (.op (.read 4) .ret)))

def pair : Group 2 := fun i => if i = 0 then body 84 1 else body 42 0
def repeatCall : Group 1 := fun _ => .call 0 .ret
def replace : Group 1 := fun _ => .op (.free 0) (.op (.create 0 7 11) .ret)

example : checkGroup pair = true := by rfl
example : checkGroup repeatCall = true := by rfl
example : checkGroup replace = false := by rfl
example : checkGroup (fun _ : Fin 1 => .op (.create 0 7 3) .ret) = false := by rfl
example : checkGroup (fun _ : Fin 1 => .op (.move 0 4) .ret) = false := by rfl
example : checkGroup (fun _ : Fin 1 => .op (.create 4 7 10) (.op (.move 4 0) .ret)) = false := by rfl
example : checkGroup (fun _ : Fin 1 => .branch .ret (.op (.read 2) .ret)) = false := by rfl
example : RecursiveArg.run replace 0 input [true,true] = none := by rfl

def observe (n : Nat) := do
  let st ← RecursiveArg.run pair 0 input (List.replicate 4 true ++ List.replicate n false)
  let a := st.arg
  return (st.stack.length,a.env 0,a.env 1,a.env 2,a.heap.data 7,a.heap.epoch 7,
    a.heap.acc,st.stack.map (fun (f : Recursion.Activation 2) => f.heap.acc))

def suspendedNames := do
  let st ← RecursiveArg.run pair 0 input (List.replicate 4 true)
  let a := st.arg
  return ((exec a (.read 0)).isNone,(exec a (.write 1 12)).isNone,(exec a (.free 1)).isNone,
    (exec a (.move 1 3)).isNone,(exec a (.read 2)).isSome)

def deep := do
  let st ← RecursiveArg.run repeatCall 0 input (List.replicate 100 true)
  return (st.stack.length,st.arg.env 0,st.arg.env 100,st.arg.env 101,st.arg.heap.epoch 7)

#guard observe 0 == some (2,none,none,some 7,some 84,9,0,[0,0])
#guard observe 5 == some (1,none,some 7,none,some 42,9,0,[0])
#guard observe 6 == some (1,none,some 7,none,some 42,9,42,[0])
#guard observe 7 == some (1,none,some 7,none,some 42,9,42,[99])
#guard observe 8 == some (0,some 7,none,none,some 42,9,42,[])
#guard suspendedNames == some (true,true,true,true,true)
#guard deep == some (101,none,none,some 7,9)

end SHITalgebra.Owner.RecursiveArgTests

namespace SHITalgebra.Owner.RecursiveEraseTests
open RecursiveArgTests (pair input repeatCall replace)

def observe (n : Nat) := do
  let p ← RecursiveErase.build 7 pair
  let st ← RecursiveErase.run p 0 input.heap (List.replicate 4 true ++ List.replicate n false)
  return (st.arg.data 7, st.arg.epoch 7, st.arg.acc, st.stack.map fun (f : RecursiveErase.Active 2) => (f.heap.data 7, f.heap.acc))

-- 两帧都持有局部槽 7。内层返回后，读取参数得到 42，读取外层局部得到 99。
#guard observe 2 == some (some 42,9,0,[(some 99,0),(some 99,0)])
#guard observe 5 == some (some 42,9,0,[(some 99,0)])
#guard observe 7 == some (some 42,9,42,[(some 99,99)])
#guard observe 8 == some (some 42,9,42,[])
#guard ((RecursiveErase.build 7 repeatCall).bind fun p =>
  (RecursiveErase.run p 0 input.heap (List.replicate 100 true)).map fun st =>
    (p.size, st.stack.length, st.arg.data 7)) == some (1,101,some 11)

-- 同一帧中重复创建活槽非法。也不允许销毁并重建参数，哪怕槽号和值不变。
def collision : Recursion.Group 1 := fun _ =>
  .op (.create 4 7 99) (.op (.create 5 7 99) .ret)
example : RecursiveErase.build 7 collision = none := by rfl
example : RecursiveErase.build 7 replace = none := by rfl

end SHITalgebra.Owner.RecursiveEraseTests

namespace SHITalgebra.Owner.FrameLifeTests
open RecursiveArgTests (input pair)

-- 兄弟调用复用深度 1，父帧一直存在。两次进入同一入口使用同一份代码。
def siblings : Recursion.Group 2 := fun j =>
  if j = 0 then .call 1 (.call 1 .ret) else .ret

def events {n : Nat} (g : Recursion.Group n) (j : Fin n) (bits : List Bool) := do
  let p ← RecursiveErase.build 7 g
  let (_, ops) ← FrameLife.audit p j input.heap bits
  return ops

example : events siblings 0 [] = some [.create 0 0] := by rfl
example : events siblings 0 [true] = some [.create 0 0,.create 1 1] := by rfl
example : events siblings 0 (List.replicate 5 false) =
    some [.create 0 0,.create 1 1,.use (.slot 1) .free,
          .create 1 1,.use (.slot 1) .free,.use (.slot 0) .free] := by rfl
example : ((events siblings 0 (List.replicate 8 true)).bind SHITalgebra.run).map
    (fun h => (h.data 0,h.data 1,h.epoch 0,h.epoch 1)) = some (none,none,1,2) := by rfl

-- 参数读写和各帧局部操作不改变帧的存活区间。
example : events pair 0 (List.replicate 4 true ++ List.replicate 8 false) =
    some [.create 0 0,.create 1 1,.use (.slot 1) .free,.use (.slot 0) .free] := by rfl

-- 裸槽位允许先释放父槽，却无法保持深度 1 应有的活槽区间。
example : SHITalgebra.check [.create 0 0,.create 1 1,.use (.slot 0) .free,
    .use (.slot 1) .free] = true := by rfl
example : ¬ Fragment (FrameLife.live 2) [.use (.slot 0) .free] (FrameLife.live 1) := by
  intro eq
  have same := congrArg (fun t : Option Table => t.map fun u => u.live 0) eq
  contradiction
example : SHITalgebra.check [.create 0 0,.use (.slot 0) .free,.use (.slot 0) .free] = false := by rfl

end SHITalgebra.Owner.FrameLifeTests

namespace SHITalgebra.Owner.RecursiveCallTests

open RecursiveCall
open RecursiveArgTests (pair)

-- 沿用普通调用的两个保留字段和两层分配依赖。先复用槽 3，让世代非零。
def setup : List Instr := [.create 20 3 99,.free 20] ++ CallTests.setup
def site : Site := ⟨20,CallTests.d.keep,CallTests.d.links⟩
def frame := Frame.start.advance setup
def slot (p : Site) := frame.bind fun f => prepare f {} p

example : slot site = some 3 := by rfl
example : slot {site with name := 77} = none := by rfl
example : slot {site with name := 10} = none := by rfl
example : slot {site with name := 30} = none := by rfl
example : slot {site with name := 31} = none := by rfl
example : slot {site with links := [(3,88)]} = none := by rfl

def loan (mode : Borrow.Mode) (x : Name) := do
  let f ← frame
  let l ← Borrow.enter {} f.env mode x 88
  return (prepare f l site,prepare f l {site with name := 88})

def observe (bits : List Bool) := do
  let f ← frame
  let (_,h) ← Owner.run setup
  invoke pair 0 f h {} site bits

def pending := do
  let .paused a st ← observe (List.replicate 6 true) | none
  return (a.env 20,a.heap.data 3,a.heap.data 1,a.heap.data 2,
    st.arg.heap.data 1,st.arg.heap.data 2,st.arg.heap.data 3,st.arg.heap.epoch 3)

def finished := do
  let .returned a ← observe (List.replicate 4 true ++ List.replicate 8 false) | none
  let (_,first) ← evalWith Heap.step a.env a.heap [.read 10]
  let (_,second) ← evalWith Heap.step a.env first [.read 20]
  let (_,third) ← evalWith Heap.step a.env second [.read 11]
  return (first.acc,second.acc,third.acc,a.env 20,a.heap.epoch 3,a.heap.data 4,a.heap.data 5)

#guard loan .shared 20 == some (none,none)
#guard loan .excl 20 == some (none,none)
#guard loan .shared 10 == some (some 3,none)
#guard pending == some (none,none,some 17,some 18,none,none,some 42,1)
#guard finished == some (17,42,18,some 3,1,some 40,some 50)

end SHITalgebra.Owner.RecursiveCallTests

namespace SHITalgebra.Owner.StructuredTests
open Structured

def init : List Instr := [.create 1 7 42]
def give : List Instr := [.move 1 9]
def after : List Instr := [.read 1,.move 1 9]
def change : List Instr := [.write 1 84]
def choose := early give change after

-- 只有继续执行的臂仍有名字 1。返回时两臂都把槽 7 交给名字 9。
def compare := do
  let f ← Frame.start.advance init
  let r ← checkEarly f give change after
  let (_,a) ← Owner.run (init ++ give)
  let (_,b) ← Owner.run (init ++ change ++ after)
  return (r.env 1,r.env 9,a.data 7,b.data 7,
    (Owner.run (init ++ give ++ after)).isNone,(checkEarly f change give after).isNone)

#guard compare == some (none,some 7,some 42,some 84,true,true)

example : Observe choose give (some .caller) := .leave (.yes .done)
example : Observe choose (change ++ [.read 1]) none :=
  .pass (.no .done) (.cut ⟨give,rfl⟩)
example : Observe choose (change ++ after) (some .caller) := .pass (.no .done) .done

-- 两臂各自完成局部清理。把早退臂也接到后段会读到已释放的槽。
def cleaned : List Instr := init ++ [.free 1]
def tail : List Instr := [.read 1,.free 1]
example : E Frame.start (early cleaned init tail) Frame.start Frame.start :=
  closed_iff.mp (by rfl)
example : ¬ E Frame.start (early cleaned cleaned tail) Frame.start Frame.start := by
  rw [← closed_iff]
  decide

-- 两臂可以同时遗漏清理。汇合成功，空出口契约拒绝。
#guard (checkEarly Frame.start init init []).isSome
#guard !closedEarly init init []
example : ¬ E Frame.start (early init init []) Frame.start Frame.start := by
  rw [← closed_iff]
  decide

-- 一臂进入嵌套循环直接返回，另一臂经后段交出同样的资源表。
example {r : Frame []} {plan : Nested.Plan} {rest : List Instr}
    (h : Nested.check Frame.start NestedTests.sample = some (r,plan))
    (other : Frame.start.advance rest = some r) :
    E Frame.start (.seq (.branch (.nested plan) (.block [] .next)) (.block rest .caller))
      Frame.start r :=
  .seq (.branch (.nested h) (.next (Frame.advance_iff.mpr rfl))) (.caller other)

end SHITalgebra.Owner.StructuredTests

namespace SHITalgebra.Owner.ScopedTests
open Scoped

def temp : List Instr := [.create 2 8 42]
def parent : List Instr := [.create 1 7 17]

-- 同一临时名只在选中的分支里创建和释放。后段不能再使用它。
example : fall empty temp = some [.create 2 8 42,.free 2] := by rfl
example : fall empty (temp ++ [.move 2 3]) =
    some [.create 2 8 42,.move 2 3,.free 3] := by rfl
example : fall empty (temp ++ [.free 2]) = none := by rfl
example : give empty temp [9] 2 9 = none := by rfl
example : ∃ x y, fall empty temp = some x ∧ fall empty parent = some y ∧
    Structured.E Frame.start (.branch (.block x .next) (.block y .next)) Frame.start Frame.start :=
  local_if (by rfl) (by rfl) (by rfl) (by rfl)

def same := do
  let code ← fall empty temp
  let (_,h) ← Owner.run code
  let out ← Frame.start.join? (fun _ => fall empty temp)
  return (out.env 2,h.data 8,h.epoch 8,(out.advance [.read 2]).isNone)

-- 早退交出 8，清理外层的 7。另一臂先清理 8，后段读 7，再用槽 8 创建结果。
def mixed := do
  let f ← Frame.start.advance parent
  let yes ← give f.env temp (bindings parent) 2 9
  let no ← fall f.env temp
  let mid ← f.advance no
  let tail ← give mid.env [.read 1,.create 3 8 84] (bindings parent) 3 9
  let r ← Structured.checkEarly f yes no tail
  let (_,a) ← Owner.run (parent ++ yes)
  let (_,b) ← Owner.run (parent ++ no ++ tail)
  return (mid.env 1,mid.env 2,r.env 1,r.env 9,
    a.data 8,a.epoch 8,a.epoch 7,b.acc,b.data 8,b.epoch 8,b.epoch 7)

-- 外层值已经移给分支局部名，分支退出后不能靠旧名字取回。
def moved := do
  let f ← Frame.start.advance parent
  let code ← fall f.env [.move 1 2]
  let (_,h) ← Owner.run (parent ++ code)
  return (h.epoch 7,(f.advance (code ++ [Instr.read 1])).isNone,
    (f.advance (code ++ [Instr.read 2])).isNone)

#guard same == some (none,none,1,true)
#guard mixed == some (some 7,none,none,some 8,some 42,0,1,17,some 84,1,1)
#guard moved == some (1,true,true)

end SHITalgebra.Owner.ScopedTests

namespace SHITalgebra.Owner.LexicalTests
open Lexical (Levels compile)

def three : Levels := [[.create 1 1 10],[.create 2 2 20],[.create 3 3 30]]

-- 先移动返回值，再从内到外释放。空层不增加清理指令。
example : compile Frame.start .plain three 3 9 =
    some [.create 1 1 10,.create 2 2 20,.create 3 3 30,.move 3 9,.free 2,.free 1] := by rfl
example : compile Frame.start .plain [[],[.create 1 1 10],[],[.move 1 2],[]] 2 9 =
    some [.create 1 1 10,.move 1 2,.move 2 9] := by rfl
example : compile Frame.start .plain three 3 1 = none := by rfl
example : compile Frame.start .plain [[.create 1 1 10],[.move 1 2]] 1 9 = none := by rfl
example : compile Frame.start .plain [[.create 1 1 10,.free 1],[.create 3 3 30]] 3 9 =
    none := by rfl

def initial : List Instr := [.create 4 4 40,.create 5 5 50]
def depths : Levels := [[.create 1 1 10],[.move 4 2],[],[.create 3 3 30,.write 2 42]]

-- 4 传入，5 由调用者保留。分别返回移入的参数和最内层新建的资源。
def observe (src : Name) := do
  let f ← Frame.start.advance initial
  let code ← compile f (.owned 4) depths src 9
  let (e,h) ← Owner.run (initial ++ code)
  return ([1,2,3,4,5,9].map e,[1,3,4,5].map h.data,[1,3,4,5].map h.epoch)

def denied := do
  let f ← Frame.start.advance initial
  let rejects := fun (body : List Instr) (src ret : Name) =>
    (compile f (.owned 4) [body] src ret).isNone
  return (rejects [.read 5] 4 9,rejects [.write 5 0] 4 9,rejects [.move 5 6] 6 9,
    rejects [] 5 9,rejects [] 4 5,rejects [.create 3 5 30] 3 9,
    (compile f (.pair (.owned 4) (.owned 4)) [] 4 9).isNone,
    (compile f (.owned 4) [] 4 9).isSome)

#guard observe 2 == some ([none,none,none,none,some 5,some 4],[none,none,some 42,some 50],[1,1,0,0])
#guard observe 3 == some ([none,none,none,none,some 5,some 3],[none,some 30,none,some 50],[1,0,1,0])
#guard denied == some (true,true,true,true,true,true,true,true)

end SHITalgebra.Owner.LexicalTests

namespace SHITalgebra.Owner.ScopeStackTests
open ScopeStack (Path compile)

def a : List Instr := [.create 1 1 10]
def b : List Instr := [.create 2 2 20,.write 1 17]
def c : List Instr := [.create 3 2 30,.read 1]
def reuse : Path := .leave (.enter c (.give 3))
def both : Path := .enter a (.enter b (.branch (.give 2) reuse))

-- 仅执行此生成器产生的代码形状。seq 的首段是直线块，只有正常出口能接后段。
def select (choice : Bool) : Structured.Code → Option (List Instr)
  | .block xs .caller => some xs
  | .branch left right => if choice then select choice left else select choice right
  | .seq (.block xs .next) rest => (select choice rest).map (xs ++ ·)
  | _ => none

def trace (choice : Bool) := do
  let (_,code) ← compile 9 Frame.start [] both
  select choice code

def sample := ((compile 9 Frame.start [] both).get (by rfl)).2

example : Structured.Observe sample (a ++ (b ++ [.move 2 9,.free 1])) (some .caller) :=
  .pass .done (.pass .done (.yes .done))
example : Structured.Observe sample (a ++ (b ++ ([.free 2] ++ (c ++ [.move 3 9,.free 1]))))
    (some .caller) := .pass .done (.pass .done (.no (.pass .done (.pass .done .done))))

example : trace true = some [.create 1 1 10,.create 2 2 20,.write 1 17,.move 2 9,.free 1] := by rfl
example : trace false = some [.create 1 1 10,.create 2 2 20,.write 1 17,.free 2,
    .create 3 2 30,.read 1,.move 3 9,.free 1] := by rfl

def observe (choice : Bool) := do
  let xs ← trace choice
  let (e,h) ← Owner.run xs
  return ([1,2,3,9].map e,h.acc,h.data 1,h.data 2,h.epoch 1,h.epoch 2)

#guard observe true == some ([none,none,none,some 2],0,none,some 20,1,0)
#guard observe false == some ([none,none,none,some 2],17,none,some 30,1,1)

def rejected (p : Path) := (compile 9 Frame.start [] p).isNone

-- 未出 B 就复用槽、出 B 后读旧名、空栈弹出、把外层值移入内层后企图恢复。
example : rejected (.enter a (.enter b (.enter c (.give 3)))) = true := by rfl
example : rejected (.enter a (.enter b (.leave (.enter [.read 2] (.give 1))))) = true := by rfl
example : rejected (.leave (.enter a (.give 1))) = true := by rfl
example : rejected (.enter a (.enter [.move 1 2] (.leave (.give 1)))) = true := by rfl
example : rejected (.enter a (.enter [.free 1] (.give 1))) = true := by rfl

-- 相同的返回名，结果槽不同时仍按严格汇合拒绝。空层可以正常退出。
#guard rejected (.enter a (.enter b (.branch (.give 2) (.leave (.give 1)))))
#guard !rejected (.enter a (.enter [] (.leave (.give 1))))

end SHITalgebra.Owner.ScopeStackTests

namespace SHITalgebra.Owner.ScopeEraseTests
open ScopeErase
open ScopeStack (Path)

private def code (p : Path) (ds : List Bool) := do
  let (s, t) ← build 9 p
  let ops ← t.trace ds
  return (s, ops)

-- 空层和只做名字交接的层都没有对应的槽位指令。
private def flat : Path := .enter [.create 1 1 10] (.give 1)
private def extra : Path := .enter [.create 1 1 10]
  (.enter [] (.leave (.enter [.move 1 3] (.give 3))))
example : code extra [] = code flat [] := by rfl
example : code flat [] = some (1, [.create 1 10]) := by rfl

-- 一个分支直接交接 2，另一个先退出内层，释放槽 2，再复用它。
example : code ScopeStackTests.both [true] = some (2,
    [.create 1 10, .create 2 20, .use (.slot 1) (.write 17), .use (.slot 1) .free]) := by rfl
example : code ScopeStackTests.both [false] = some (2,
    [.create 1 10, .create 2 20, .use (.slot 1) (.write 17), .use (.slot 2) .free,
      .create 2 30, .use (.slot 1) .read, .use (.slot 1) .free]) := by rfl

-- 分支方向必须逐次保留。缺少选择或给出多余选择均不能算完整返回。
private def nested : Path := .branch ScopeStackTests.both (.enter [.create 7 2 77] (.give 7))
example : code nested [true, false] = code ScopeStackTests.both [false] := by rfl
example : code nested [false] = some (2, [.create 2 77]) := by rfl
example : code nested [true] = none := by rfl
example : code nested [false, true] = none := by rfl

-- 两条路径只有正常退出的位置不同。若先抹掉边界，就无法分辨哪一次复用合法。
private def reuse (exitFirst : Bool) : Path :=
  let next := Path.enter ScopeStackTests.c (.give 3)
  .enter ScopeStackTests.a (.enter ScopeStackTests.b (if exitFirst then .leave next else next))

example : code (reuse true) [] = code ScopeStackTests.both [false] := by rfl
example : build 9 (reuse false) = none := by rfl
example : build 9 (.branch flat (reuse false)) = none := by rfl
example : build 9 (.leave flat) = none := by rfl
example : build 9 (.enter [.create 1 1 10, .free 1] (.give 1)) = none := by rfl

end SHITalgebra.Owner.ScopeEraseTests
