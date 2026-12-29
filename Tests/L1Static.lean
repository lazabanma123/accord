import Tests.L1Parallel

namespace SHITalgebra.L1MetadataTests
open Owner L1.Unified
open L1UnifiedViewsTests (setup layout done useWindow)
open ViewsTests (first second)
open L1.Metadata (Decl)
open E.Dep.Flow.Views (Layout)

def replay (host : List Nat) (frag : L1.Unified.Fragment) (bits : List Bool := []) := do
  let out ← Program.lower host [] discard (.part frag)
  let q := out.piece
  let plan ← E.Capability.check (L1.Spawn.grants host []) q.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk q.code plan bits | none
  let frees := ops.filterMap fun | Instr.free x => some x | _ => none
  return (keys,frees)

def d (x s k : Nat) : Decl := ⟨x,s,{release := some k}⟩
def defs : List Decl :=
  [⟨2,20,⟨some ⟨100,4,8⟩,some 9⟩⟩,⟨3,30,⟨some ⟨104,4,8⟩,none⟩⟩]
def windows (l : Layout) := useWindow first (.view ⟨l,second⟩ done)
def swapped : Layout :=
  ⟨fun z => if z = 20 then ⟨104,4,8⟩ else ⟨100,4,8⟩,ViewsTests.memory⟩
def neighbor : Layout :=
  ⟨fun z => if z = 20 then ⟨100,4,8⟩ else ⟨200,1,9⟩,ViewsTests.extra⟩
def moved := replay [9] (.managed defs (windows layout))

-- 两次局部检查分别合法。拼在一起时，换根、换相邻块均不合法。
#guard (replay [] (.body (windows layout))).isSome
#guard (replay [] (.body (windows swapped))).isNone
#guard (replay [] (.body (windows neighbor))).isNone
#guard (replay [9] (.managed defs (useWindow first done swapped))).isNone
#guard (replay [] (.managed defs (windows layout))).isNone
#guard (replay [9] (.managed defs.tail (windows layout))).isNone
#guard (replay [9] (.managed (defs ++ defs) (windows layout))).isNone

def overlap : List Decl :=
  [⟨2,20,⟨some ⟨100,4,8⟩,some 9⟩⟩,⟨3,30,⟨some ⟨103,4,8⟩,none⟩⟩]
#guard (replay [9] (.managed overlap (.step setup done))).isNone
#guard (replay [9] (.managed defs (.step setup done))).isSome

def arm (x : Name) := Body.step [.root x 20 1 .value,.move x 7] done
def branch : L1.Unified.Fragment := .managed [⟨1,10,{}⟩,d 2 20 9,d 3 20 8]
  (.step [.root 1 10 1 .value] (.branch 1 (arm 2) (arm 3)))
def reuse : L1.Unified.Fragment := .managed [d 2 20 9,d 3 20 8]
  (.lexical (.scope 2 20 1 none .skip) (arm 3))
def repeated : L1.Unified.Fragment := .managed defs
  (.step setup (.loop 7 (.view ⟨layout,first⟩ (.leave (.jump .continueLoop))) done))

def env : Name → Option Nat := put (put (fun _ => none) 10 (some 0)) 11 (some 1)
def headOf (x : Name) : ReturnView.Body := .shared ⟨x,.num 0,.num 1⟩
def choose : ReturnView.Body := .branch (headOf 10) (headOf 11)
def call : L1.Forms.ViewCall :=
  { layout,roots := [(7,4),(3,4)],scratch := 51,outputs := [52],
    use := .access 52 0 .read,test := fun _ => 7 }
def borrow (c : L1.Forms.ViewCall) (b : ReturnView.Body := choose)
    (after : Body := .step [.write 7 33] done) := do
  let (_,q) ← L1.Forms.expand c after env [] b
  Program.lower [9] [] discard (.part (.managed defs (.step setup q)))

def pair : ReturnView.Body :=
  .exclusivePair ⟨10,.num 0,.cut 0⟩ ⟨10,.cut 0,.endPos⟩
def split (cut : Nat) :=
  borrow {call with args := [cut], outputs := [52,53], use := .seq (.access 52 0 (.write 1)) (.access 53 0 .read)} pair

def old : Aggregate.Value := .pair (.owned 2) (.owned 3)
def build : ReplaceTree.Plan :=
  ⟨[⟨4,40,42,.allocator,none⟩,⟨5,50,10,.value,some 4⟩],.pair (.owned 4) (.owned 5)⟩
def replaceKeys := [d 2 20 2,d 3 30 3,d 4 40 4,d 5 50 5]
def replaceRun (rhs : ReplaceTree.Plan) (keys := [2,3,4,5]) := do
  let tail ← L1.Forms.replace old rhs old (.step [.read 3] done)
  replay keys (.managed replaceKeys (.step [.root 2 20 1 .allocator,.alloc 3 30 2 .value 2] tail))

#guard moved == some ([18],[3,7])
#guard replay [8,9] branch [true] == some ([18],[7,1])
#guard replay [8,9] branch [false] == some ([16],[7,1])
#guard (replay [9] branch [true]).isNone
#guard replay [8,9] reuse == some ([18,16],[2,7])
#guard replay [9] repeated [false] == moved
#guard replay [9] repeated [true,true,false] == moved
#guard (replay [9] (.managed defs (windows neighbor))).isNone
#guard (replay [] (.body (useWindow first done neighbor))).isSome
#guard (replay [] (.body (useWindow first done swapped))).isSome
def drift := Body.step setup (.loop 7 (.view ⟨layout,first⟩ (.leave (.jump .continueLoop)))
  (.view ⟨swapped,second⟩ done))
#guard (replay [] (.body drift)).isNone

-- 只有一条分支缺少根，也要拒绝。临时名字不能旁路返回视图。
#guard (borrow call).isSome
#guard (borrow {call with roots := [(7,4),(9,4)]}).isNone
#guard (borrow {call with roots := [(7,4),(3,3)]}).isNone
#guard (borrow {call with use := .access 52 1 .read}).isNone
#guard (borrow {call with use := .access 51 2 .read}).isNone
#guard (borrow {call with use := .access 52 0 (.write 1)}).isNone
#guard (borrow call (.localBuffer 10 (headOf 10))).isNone
#guard (borrow call choose (.step [.read 52] done)).isNone
#guard (split 2).isSome
#guard (split 5).isNone

-- 旧子、旧父、新子、新父。名字复用，契约不同。
#guard replaceRun build == some ([6,4,10,8],[3,2,3,2])
#guard (replaceRun build [2,4,5]).isNone
#guard (replaceRun build [2,3,4]).isNone
#guard (replaceRun {build with value := .pair (.owned 4) (.owned 4)}).isNone
#guard (replaceRun {build with build := [⟨4,40,42,.allocator,none⟩,⟨5,50,10,.value,some 2⟩]}).isNone

-- 在同一清理位置不能任选授权，也不能把两个不同候选的区间拼在一起。
open L1.Metadata (across step observe)
def row (x s base k : Nat) : L1.Metadata.Row :=
  ⟨x,s,⟨some ⟨base,4,8⟩,some k⟩,some ⟨base,4,8⟩⟩
def worlds := [[row 7 20 100 9,row 3 30 104 8],[row 7 20 104 8,row 3 30 100 9]]
#guard (across worlds fun w => step .infer w (.free 7)).isNone
#guard (across worlds fun w => step .infer w (.move 7 5)).isSome
#guard (across worlds fun w => do
  let v ← observe w 20 ⟨100,4,8⟩ [(20,⟨100,4,8⟩),(30,⟨104,4,8⟩)]
  return (v,none)).isNone

end SHITalgebra.L1MetadataTests

namespace SHITalgebra.L1ContractTests
open Owner L1.Unified
open L1UnifiedProgramTests (fragments pending pipe)
open L1MetadataTests (replay d)

def defs := [d 1 10 1,d 2 20 2,d 3 30 3,d 4 40 4,d 5 50 5,d 5 51 6,d 6 60 7,d 9 90 9]
def parent := [1,2,3,4,5,6,7,9]
def allPieces := fragments.map fun u =>
  (Program.lower parent [] discard (.part (.annotated defs u))).isSome
def accepted : L1.Unified.Fragment :=
  .pipeline (pipe 2) L1ParPipelineTests.config L1ParPipelineTests.overlap
def refused : L1.Unified.Fragment :=
  .cancel (pipe 0) L1ParPipelineTests.config L1ParCancelTests.first
def run (u : L1.Unified.Fragment) (grants := parent) :=
  replay grants (.annotated defs u)

-- 所有可用调度仍能通过。错误的交错、满队列、伪造的拒发事件不能靠清单洗掉。
#guard allPieces == [true,true,true,true,true,true,true,true,false,false,false]
#guard run accepted == some ([10,14,12,14,8,4,18,6,2],[30,6,30,6,4,2,7,8,1])
#guard run pending == some ([12,10,8,4,18,6,2],[5,20,4,2,7,8,1])
#guard run refused == some ([10,10,8,4,18,6,2],[5,5,4,2,7,8,1])
#guard (run pending [1,2,3,4,5,7,9]).isNone
#guard (run pending [1,2,3,4,6,7,9]).isNone
#guard (run (.annotated defs pending)).isNone
#guard (Program.lower [1,2,3,4,5,7,9] [6] discard (.part (.annotated defs pending))).isNone
#guard (run refused [1,2,3,4,5,9]).isSome
#guard (replay parent (.annotated (defs.filter fun x => x.slot != 51) pending)).isNone
#guard (replay parent (.annotated (defs.filter fun x => x.slot != 51) refused)).isSome

open L1.TaskScope (Script)
open L1UnifiedProgramTests (plain ok err once)
def region (x s base k : Nat) : L1.Metadata.Decl :=
  ⟨x,s,⟨some ⟨base,4,17⟩,some k⟩⟩
def regionDefs (second := 104) := [region 1 10 100 9,region 2 20 second 6,region 3 30 108 7]
def job : L1.TaskScope.Task := ⟨⟨1,10,1,none,.write 1 7,none,.read 1⟩,false⟩
def other : L1.TaskScope.Task := ⟨⟨2,20,2,none,.read 2,some .skip,.read 2⟩,true⟩
def nested : L1.TaskScope.Task :=
  {job with job.work := .scope 3 30 0 none (.read 1), job.afterJoin := some (.read 1)}
def together : Script := .spawn 10 job (.move 10 12 (.spawn 11 other ok err)) err
def separate : Script := .spawn 10 job (.move 10 12 (.join 12 (.spawn 11 other ok err))) err
def launch (ds : List L1.Metadata.Decl) (s : Script) (bits : List Bool)
    (p := [9,6]) (c := [7,9]) := do
  let out ← Program.lower p c discard (.tasksWith ds s plain plain)
  let plan ← E.Capability.check (L1.Spawn.grants p c) out.piece.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk out.piece.code plan bits | none
  let (_,h) ← Owner.run ops
  return (keys,h.epoch 10,h.epoch 20,h.epoch 30)
def regions := regionDefs 104
def collision := regionDefs 103
def outcomes := [launch regions (once job) [true],launch regions (once job) [false],
  launch regions (once nested) [true] [9] [7],launch regions together [true,true],
  launch collision together [true,true], launch collision separate [true,true]]

-- 同一个原始键 9，成功时在子侧发出 19，启动失败在父侧发出 18。
#guard outcomes == [some ([19],1,0,0),some ([18],1,0,0),some ([15,18],1,0,1),
  some ([19,12],1,1,0),none,some ([19,12],1,1,0)]
#guard (launch regions (once job) [false] [9] []).isNone
#guard (launch regions (once job) [true] [] [9]).isNone
#guard (launch regions (once nested) [true] [9,7] []).isNone
#guard (launch regions (once nested) [true] [] [7,9]).isNone
#guard (launch regions (once {job with job.onDrop := some 6}) [true]).isNone
#guard launch regions (once {job with job.onDrop := some 9}) [true] == some ([19],1,0,0)
#guard (launch (regions ++ regions) (once job) [true]).isNone
#guard (launch [region 1 10 100 9] (once nested) [true]).isNone
#guard (launch [region 1 10 100 9,region 3 30 102 7] (once nested) [true]).isNone
#guard (launch collision together [false]).isNone
#guard launch regions together [true,false] == some ([19,12],1,1,0)
#guard launch regions together [false] == some ([18],1,0,0)

def notifyAndClean : Body := .step [.root 1 10 42 .value]
  (.lexical (.invoke 8) (.step [.move 1 2] L1UnifiedViewsTests.done))
#guard replay [9,8] (.managed [d 1 10 9] notifyAndClean) == some ([16,18],[2])

-- 原路径只有一次显式调用，保留移交，在目标程序中再加入清理请求。
theorem covered :
    ∃ out ops keys, Program.lower [9,8] [] discard
      (.part (.managed [d 1 10 9] notifyAndClean)) = some out ∧
      out.Run ops keys ∧ out.Settled [9,8] [] := by
  let out := (Program.lower [9,8] [] discard
    (.part (.managed [d 1 10 9] notifyAndClean))).get (by rfl)
  have built : Program.lower [9,8] [] discard
      (.part (.managed [d 1 10 9] notifyAndClean)) = some out := by rfl
  have route : Route notifyAndClean [.create 1 10 42,.move 1 2] [8] (.ret .ok .plain) :=
    .step (.lexical .invoke (.step .leave))
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := L1.Metadata.managed_route built route .skip
  exact ⟨out,_,_,built,run,(Program.linked built).settled⟩

end SHITalgebra.L1ContractTests

namespace SHITalgebra.L1FamilyTests
open Owner L1.Unified
open L1.Metadata (Family Decl requirements)
open L1UnifiedContainerTests (useBody body)
open L1RecUseTests (hold session reinsert)

def roots : List Decl := [⟨1,10,{}⟩,⟨2,20,{}⟩]
def elem : Family := ⟨2,100,some 11⟩
def caller := L1ResumeTests.caller
def run (host : List Nat) (hs : Dispatch.Cases L1.Unwind.Handler) (b : Body)
    (bits : List Bool := []) (fs := [elem]) (ds := roots) := do
  let out ← Program.lower host [] hs (.part (.dynamic ds fs b))
  let q := out.piece
  let plan ← E.Capability.check (L1.Spawn.grants host []) q.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk q.code plan bits | none
  let (_,h) ← Owner.run ops
  let released := ops.filterMap fun | Instr.free x => some x | _ => none
  return (keys,released,h.acc)

def vec (n : Nat) (use : L1.RecUse.Body := .done) :=
  run [7,11] caller (useBody (List.replicate n 42) use)
def take (input : L1.TakeLast.Input) :=
  run [5,7,9,11] L1TakeLastTests.caller (body input) [input.tag == Dispatch.Tag.ok]
def accepts (n : Nat) (host : List Nat) (fs := [elem]) :=
  (Program.lower host [11] caller (.part (.dynamic roots fs
    (useBody (List.replicate n 42) .done)))).isSome

-- 旧的逐槽模式保留原义。一个声明覆盖不了第二个元素。
def one := roots ++ [L1MetadataTests.d 4 100 11]
#guard (Program.lower [7,11] [] caller (.part (.managed one (useBody [1] .done)))).isSome
#guard (Program.lower [7,11] [] caller (.part (.managed one (useBody [1,2] .done)))).isNone

-- 11 是清理权限，父环境编码为 22。空输入不发请求，但仍须具备权限。
#guard requirements [elem] (useBody [] .done) == some [11]
#guard requirements [elem] (.branch 1 (useBody [] .done) (body .empty)) == some [11]
#guard vec 0 == some ([14],[12,11],0)
#guard vec 1 == some ([22,14],[100,12,11],1)
#guard vec 3 == some ([22,22,22,14],[100,101,102,12,11],3)
#guard (vec 16).map (fun r => r.1) == some (List.replicate 16 22 ++ [14])
#guard !accepts 0 [7]
#guard !accepts 3 [7]
#guard !accepts 0 [7,11] []
#guard !accepts 1 [7,11] [elem,elem]
#guard !accepts 2 [7,11] [⟨3,100,some 11⟩]
#guard !accepts 0 [7,11] [⟨2,101,some 11⟩]
#guard accepts 2 [7] [⟨2,100,none⟩]
#guard (run [7] caller (useBody [] .done) [] [elem] one).isNone

-- 重新入栈只移动。末元的清理发生在调用者请求 7 之后。
#guard vec 3 hold == some ([22,22,22,14],[5,100,101,12,11],2)
#guard vec 3 session == some ([22,22,22,22,14],[5,100,101,102,12,11],3)
#guard vec 3 reinsert == some ([22,22,22,22,14],[6,100,101,102,12,11],3)
#guard take .empty == some ([18],[8,1],0)
#guard take (.last [] 77) == some ([10,14,22],[13,12,11],77)
#guard take (.last [1,2] 77) == some ([22,22,10,14,22],[100,101,13,12,11],77)

-- 相同创建名与槽号也不能把普通 C 当作容器元素。普通声明不覆盖容器契约。
def ordinary : Body := .step [.root 4 100 42 .value] L1UnifiedViewsTests.done
#guard (L1MetadataTests.replay [11] (.dynamic roots [elem] ordinary)).isNone
#guard L1MetadataTests.replay [9] (.dynamic [L1MetadataTests.d 4 100 9] [elem] ordinary) ==
  some ([18],[4])
#guard run [7,11] caller (useBody [1] .done) [] [elem] (roots ++ [L1MetadataTests.d 4 100 9]) ==
  some ([22,14],[100,12,11],1)
#guard (run [7,11] caller (useBody [1] .done) [] [elem] []).isNone

end SHITalgebra.L1FamilyTests

namespace SHITalgebra.L1StaticTests
open L1.Unified
open L1.Metadata.Static (decideProgram accepts exact_result)
open L1FamilyTests (roots caller elem)
open L1UnifiedContainerTests (useBody body)
open L1RecUseTests (badRead reinsert)
open L1UnifiedProgramTests (group)
open L1MetadataTests (windows swapped defs)

def vec (xs : List Nat) (b : L1.RecUse.Body := reinsert) : Program :=
  .part (.dynamic roots [elem] (useBody xs b))
def take (i : L1.TakeLast.Input) : Program := .part (.dynamic roots [elem] (body i))
def combined (xs ys : List Nat) : Program :=
  .seq (vec xs) (.tasks group (vec ys) (vec xs))
def view (l : E.Dep.Flow.Views.Layout) : Program := .part (.dynamic defs [] (windows l))

-- 任意长度的两个输入与任务成功、失败后段。静态判定没有展开 xs、ys。
theorem all_lengths (xs ys : List Nat) :
    ((combined xs ys).lower [7,9,11] [8] caller).isSome = true :=
  (exact_result (src := combined xs ys) (host := [7,9,11]) (child := [8])
    (hs := caller) (v := true) (by rfl)).1

theorem take_all (i : L1.TakeLast.Input) :
    ((take i).lower [5,7,9,11] [] L1TakeLastTests.caller).isSome = true :=
  (exact_result (src := take i) (host := [5,7,9,11]) (child := [])
    (hs := L1TakeLastTests.caller) (v := true) (by rfl)).1

theorem no_grant (xs : List Nat) :
    ((vec xs).lower [7] [11] caller).isSome = false :=
  (exact_result (src := vec xs) (host := [7]) (child := [11])
    (hs := caller) (v := false) (by rfl)).1

#guard decideProgram [7,11] [] caller (vec [] badRead) == some false
#guard decideProgram [7,11] [] caller (vec [1,2,3]) == some true
#guard decideProgram [7,9,11] [] caller (combined [] [1]) == some false
#guard decideProgram [7,9,11] [8] caller (combined [] [1]) == some true
#guard decideProgram [5,7,9,11] [] L1TakeLastTests.caller (take .empty) == some true
#guard decideProgram [5,7,9] [11] L1TakeLastTests.caller (take (.last [1] 2)) == some false

-- 物理窗口保留布局，逐槽声明保留真实长度。
#guard decideProgram [9] [] discard (view L1UnifiedViewsTests.layout) == some true
#guard decideProgram [9] [] discard (view swapped) == some false
#guard accepts [9] [] discard (view L1UnifiedViewsTests.layout)
#guard !accepts [9] [] discard (view swapped)
def fixed (xs : List Nat) : Program := .part (.managed L1FamilyTests.one (useBody xs .done))
#guard accepts [7,11] [] caller (fixed [1])
#guard !accepts [7,11] [] caller (fixed [1,2])

end SHITalgebra.L1StaticTests

namespace SHITalgebra.L1StaticLoopTests
open Owner L1.Unified
open L1.Metadata.Static (decideProgram accepts exact_result)
open L1FamilyTests (roots elem caller)
open L1UnifiedContainerTests (inLoop)
open L1TakeLastTests (sample)
open L1ResumeTests (pair)
open L1MetadataTests (d)

def vec (xs : List Nat) : Program := .part (.dynamic roots [elem] (inLoop xs))
def replay (xs : List Nat) (rounds : Nat) := do
  let out ← (vec xs).lower [7,11] [] caller
  let q := out.piece
  let plan ← E.Capability.check (L1.Spawn.grants [7,11] []) q.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk q.code plan (List.replicate rounds true ++ [false]) | none
  let (_,h) ← Owner.run ops
  return (keys,h.epoch 20,h.epoch 100,h.epoch 102)

def again : Body := .leave (.jump .continueLoop)
def done : Body := .leave (.ret .ok (pair 2))
def loopOf (work : Body) : Program :=
  .part (.dynamic (roots ++ [d 6 60 12]) [elem] (.step sample.setup (.loop 1 work done)))
def check (p : Program) :=
  (decideProgram [7,11,12] [] caller p,accepts [7,11,12] [] caller p)
def session (xs : List Nat) (k : Body) :=
  Body.container sample.layout xs L1RecUseTests.hold (.step [.move 8 2] k)
def localBlock (k : Body) := Body.lexical (.scope 6 60 1 none .skip) k
def nested (xs : List Nat) := loopOf (.loop 2 (session xs again) (localBlock again))
def mixed (xs : List Nat) := loopOf (session xs (localBlock again))

theorem all_inputs (xs : List Nat) : ((vec xs).lower [7,11] [] caller).isSome = true :=
  (exact_result (src := vec xs) (host := [7,11]) (child := []) (hs := caller)
    (v := true) (by rfl)).1

def roundOps (xs : List Nat) :=
  Instr.read 1 :: ((L1.RecUse.events sample.layout xs L1RecUseTests.hold).map
    Creation.Event.instr ++ [.move 8 2])

def traceOps (xs : List Nat) (n : Nat) :=
  sample.setup.map Creation.Event.instr ++ L1UnifiedRouteTests.repeatOps (roundOps xs) n [.read 1]

theorem route (xs : List Nat) (n : Nat) :
    Route (inLoop xs) (traceOps xs n) [] (.ret .ok (pair 2)) := by
  unfold inLoop traceOps
  apply Route.step
  induction n with
  | zero => exact .loopStop .leave
  | succ n ih =>
    exact .loopAgain (flow := .continueLoop) (js := []) (.container (.step .leave)) (by decide) ih

theorem all_rounds (xs : List Nat) (n : Nat) :
    ∃ out ops handoff cleanup keys, (vec xs).lower [7,11] [] caller = some out ∧
      L1.Resume.source ops = traceOps xs n ∧
      out.Run (ops ++ (handoff ++ ([.read 12] ++ cleanup))) keys ∧ out.Settled [7,11] [] := by
  obtain ⟨out,pass⟩ := Option.isSome_iff_exists.mp (all_inputs xs)
  obtain ⟨_,ops,handoff,cleanup,log,_,src,_,run⟩ :=
    L1.Metadata.dynamic_route (body := inLoop xs) (ds := roots) (fs := [elem])
      (parent := [7,11]) (child := []) (hs := caller)
      pass (route xs n) (.seq .invoke .read)
  exact ⟨out,ops,handoff,cleanup,_,pass,src,run,(Program.linked pass).settled⟩

-- 11 必须来自父环境。空容器也不能借用子任务的授权。
theorem no_grant (xs : List Nat) : ((vec xs).lower [7] [11] caller).isSome = false :=
  (exact_result (src := vec xs) (host := [7]) (child := [11]) (hs := caller)
    (v := false) (by rfl)).1

#guard check (vec []) == (some true,true)
#guard check (vec [1,2,3]) == (some true,true)
#guard replay [1,2,3] 0 == some ([14],1,0,0)
#guard replay [1,2,3] 2 == some ([22,22,22,22,22,22,14],1,2,2)
#guard replay [] 3 == some ([14],1,0,0)
#guard check (loopOf (.step [.move 2 8] again)) == (some false,false)
#guard check (loopOf (.step [.read 2,.write 2 43] again)) == (some true,true)
#guard check (loopOf (localBlock again)) == (some true,true)
#guard check (nested [1,2]) == (some true,true)
#guard check (loopOf (.branch 1 (session [1] again) (.leave (.jump .breakLoop)))) == (some true,true)

-- 元素块即使为空也潜在包含 F。其后创建独立局部值仍可通过原判定。
#guard check (mixed []) == (none,true)
#guard check (mixed [1,2]) == (none,true)

-- 同名同槽的 F 再 C 可以换掉清理契约。首轮能走通，下一轮却无法共用清理请求。
open L1.Metadata
def world : World := [⟨1,10,{release := some 11},none⟩]
def recycle := block [.free 1,.create 1 10 0]
#guard (walk (.declared [d 1 10 12]) [world] recycle).isSome
#guard (walk (.declared [d 1 10 12]) [world] (.loop recycle)).isNone
#guard (walk (.declared [d 1 10 11]) [world] (.loop recycle)).isSome
#guard !(Static.profile (.repeatBody (.block [.free 1,.create 1 10 0]))).any Static.Span.valid

end SHITalgebra.L1StaticLoopTests

namespace SHITalgebra.L1StaticJoinTests
open Owner L1.Unified L1.Metadata
open L1StaticLoopTests (loopOf session localBlock again)
open L1FamilyTests (caller)
open L1MetadataTests (d)

def choose (xs : List Nat) := loopOf (.branch 1 (session xs again) (localBlock again))

def replay (xs : List Nat) (bits : List Bool) := do
  let out ← (choose xs).lower [7,11,12] [] caller
  let q := out.piece
  let plan ← E.Capability.check (L1.Spawn.grants [7,11,12] []) q.code
  let (ops,keys,[]) ← L1UnifiedRouteTests.walk q.code plan bits | none
  let (_,h) ← Owner.run ops
  return (keys,h.epoch 20,h.epoch 60,h.epoch 100)

theorem all_inputs (xs : List Nat) :
    ((choose xs).lower [7,11,12] [] caller).isSome = true :=
  (Static.exact_result (src := choose xs) (host := [7,11,12]) (child := []) (hs := caller)
    (v := true) (by rfl)).1

-- 两臂都归还根，后段共用循环条件读取。每轮先选择是否继续，再选择左臂或右臂。
#guard L1StaticLoopTests.check (choose []) == (some true,true)
#guard L1StaticLoopTests.check (choose [1,2,3]) == (some true,true)
#guard replay [1,2] [true,true,true,false,false] == some ([22,22,24,14],1,1,1)
#guard replay [1,2] [true,false,true,true,false] == some ([24,22,22,14],1,1,1)
#guard replay [] [true,true,true,false,false] == some ([24,14],1,1,0)
#guard L1StaticLoopTests.check
  (loopOf (.branch 1 (.branch 1 (session [1] again) (localBlock again)) (session [] again))) ==
  (some true,true)
#guard L1StaticLoopTests.check
  (loopOf (.branch 1 (session [1] again) (.step [.move 2 8] again))) == (some false,false)
#guard L1StaticLoopTests.check
  (loopOf (.branch 1 (session [1] (localBlock again)) again)) == (none,true)
#guard Static.decideProgram [7,12] [11] caller (choose []) == some false
#guard !Static.accepts [7,11] [12] caller (choose [1,2])

-- 汇合处同时出现相同的所有者名和槽号。普通 E 检查通过，公共 F 仍要核对清理键。
def arm (x : Name) := L1.Unwind.Piece.block [.create x 20 1,.move x 7]
def sharedFree := ((arm 2).branch (arm 3)).seq (.block [.free 7])
def freeCheck (k : Nat) :=
  let p := Policy.families [d 2 20 9,d 3 20 k] []
  (Static.eligible [8,9] [d 2 20 9,d 3 20 k] [] sharedFree,
    (E.Capability.check [8,9] sharedFree.code).isSome,(assemble p sharedFree).isSome)

#guard freeCheck 8 == (false,true,false)
#guard freeCheck 9 == (false,true,true)

def writes := loopOf (.lexical (.seq (.branch 1 (.write 2 31) (.write 2 17)) (.read 2)) again)
def withLocal := loopOf (.lexical (.seq (.branch 1 (.scope 6 60 0 none .skip) .skip) (.read 2)) again)
#guard L1StaticLoopTests.check writes == (some true,true)
#guard L1StaticLoopTests.check withLocal == (some true,true)

end SHITalgebra.L1StaticJoinTests

namespace SHITalgebra.L1StaticWindowTests
open L1.Unified L1.Metadata
open L1FamilyTests (elem caller)
open L1TakeLastTests (sample)
open L1UnifiedViewsTests (layout choices)
open L1MetadataTests (defs swapped neighbor)
open ViewsTests (first second)
open E.Dep.Flow.Views (Layout)

-- 这里相邻的分配器在槽 10，复用原来槽 30 的物理块。
def around (l : Layout) : Layout :=
  ⟨fun z => l.block (if z = 10 then 30 else z),l.memory⟩
def ds : List Decl :=
  [⟨1,10,⟨some ⟨104,4,8⟩,none⟩⟩,⟨2,20,⟨some ⟨100,4,8⟩,some 9⟩⟩]

def windows (xs : List Nat) (later : Layout) : Body :=
  .step sample.setup (.view ⟨around layout,{first with root := 2}⟩
    (.container sample.layout xs L1RecUseTests.hold
      (.view ⟨around later,{second with root := 8}⟩
        (.step [.read 8] (.leave (.ret .ok (L1ResumeTests.pair 8)))))))

def program (xs : List Nat) (l : Layout) := Program.part (.dynamic ds [elem] (windows xs l))
def decision (xs : List Nat) (l : Layout) :=
  Static.decideProgram [7,9,11] [] caller (program xs l)
def replay (xs : List Nat) := L1FamilyTests.run [7,9,11] caller (windows xs layout) [] [elem] ds
def fixed (b : Body) := Static.decideProgram [9] [] discard (.part (.dynamic defs [] b))

theorem all_lengths (xs : List Nat) :
    ((program xs layout).lower [7,9,11] [] caller).isSome = true :=
  (Static.exact_result (src := program xs layout) (host := [7,9,11]) (child := [])
    (hs := caller) (v := true) (by rfl)).1

theorem neighbor_moved (xs : List Nat) :
    ((program xs neighbor).lower [7,9,11] [] caller).isSome = false :=
  (Static.exact_result (src := program xs neighbor) (host := [7,9,11]) (child := [])
    (hs := caller) (v := false) (by rfl)).1

#guard decision [] layout == some true
#guard decision [1,2,3] layout == some true
#guard replay [] == some ([14,18],[12,11],0)
#guard replay [1,2,3] == some ([22,22,22,14,18],[5,100,101,12,11],2)

-- 单独的窗口和所有权均可通过，联结之后必须发现被移走的相邻块。
#guard (L1.Unified.lower [7,9,11] caller (windows [1,2] neighbor)).isSome
#guard decision [1,2] neighbor == some false
#guard decision [] swapped == some false
#guard fixed (choices second) == some true
#guard fixed L1UnifiedViewsTests.transfer == some true
#guard fixed L1UnifiedViewsTests.transient == some false
#guard fixed (L1MetadataTests.windows neighbor) == some false
#guard Static.decideProgram [7,9] [11] caller (program [] layout) == some false
#guard !Static.accepts [7,11] [9] caller (program [1] layout)

-- 第一窗口可推断布局，第二窗口仍不能换掉它。
def inferred (l : Layout) := Static.decideProgram [7,11] [] caller
  (.part (.dynamic L1FamilyTests.roots [elem] (windows [1] l)))
#guard inferred layout == some true
#guard inferred neighbor == some false

-- 只有左臂使用窗口与动态容器。两臂都要通过，外层顺序组合保留每段各自的判定。
def nested (l : Layout) := Program.part (.dynamic ds [elem]
  (.step sample.setup (.branch 1
    (.container sample.layout [1] .done
      (.view ⟨around l,{second with root := 8}⟩ (.leave (.ret .ok (L1ResumeTests.pair 8)))))
    (.leave (.ret .ok (L1ResumeTests.pair 2))))))
#guard Static.decideProgram [7,9,11] [] caller (nested layout) == some true
#guard Static.decideProgram [7,9,11] [] caller (nested swapped) == some false
#guard Static.accepts [7,9,11] [] caller (nested layout)
#guard !Static.accepts [7,9,11] [] caller (nested swapped)
#guard Static.decideProgram [7,9,11] [] caller
  (.seq (program [1] layout) (program [] neighbor)) == some false

end SHITalgebra.L1StaticWindowTests

namespace SHITalgebra.L1WindowBranchTests
open L1.Unified L1.Metadata
open L1StaticWindowTests (around ds)
open L1FamilyTests (caller elem roots)
open L1TakeLastTests (sample)
open L1UnifiedViewsTests (layout)
open L1MetadataTests (neighbor swapped)
open E.Dep.Flow.Views (Layout)
open ViewsTests (first second)

def arm (xs : List Nat) (l : Layout) : Body :=
  .container sample.layout xs L1RecUseTests.hold
    (.view ⟨around l,{second with root := 8}⟩
      (.step [.read 8] (.leave (.ret .ok (L1ResumeTests.pair 8)))))

def before (b : Body) : Body :=
  .step sample.setup (.view ⟨around layout,{first with root := 2}⟩ b)

def choices (xs ys : List Nat) (l r : Layout) :=
  before (.branch 1 (arm xs l) (arm ys r))

def program (b : Body) := Program.part (.dynamic ds [elem] b)
def decideBody (b : Body) := Static.decideProgram [7,9,11] [] caller (program b)
def replay (side : Bool) := L1FamilyTests.run [7,9,11] caller
  (choices [1] [1,2,3] layout layout) [side] [elem] ds

theorem all_lengths (xs ys : List Nat) :
    ((program (choices xs ys layout layout)).lower [7,9,11] [] caller).isSome = true :=
  (Static.exact_result (src := program (choices xs ys layout layout)) (host := [7,9,11])
    (child := []) (hs := caller) (v := true) (by rfl)).1

-- 不提供预设布局。两臂必须分别继承分支前第一次窗口观察到的相邻块。
def inferred (xs ys : List Nat) (l r : Layout) :=
  Program.part (.dynamic roots [elem] (choices xs ys l r))

theorem wrong_right (xs ys : List Nat) :
    ((inferred xs ys layout neighbor).lower [7,11] [] caller).isSome = false :=
  (Static.exact_result (src := inferred xs ys layout neighbor) (host := [7,11])
    (child := []) (hs := caller) (v := false) (by rfl)).1

def deep (l : Layout) := before (.branch 1
  (arm [] layout) (.branch 2 (arm [1,2] layout) (arm [3] l)))
def scopedArm (l : Layout) := before (.scope (arm [1] l) (.leave (.ret .ok (L1ResumeTests.pair 2))))

-- 左右臂清理不同数量的元素，外层调用和返回根的清理各执行一次。
#guard replay true == some ([22,14,18],[5,12,11],0)
#guard replay false == some ([22,22,22,14,18],[5,100,101,12,11],2)
#guard decideBody (deep layout) == some true
#guard decideBody (deep neighbor) == some false
#guard decideBody (deep swapped) == some false
#guard Static.decideProgram [7,9] [11] caller (program (deep layout)) == some false

-- 两个窗口单独均通过。无论哪一臂换掉相邻布局，组合检查都应拒绝。
#guard (L1.Unified.lower [7,11] caller (choices [] [1] layout neighbor)).isSome
#guard Static.decideProgram [7,11] [] caller (inferred [] [2] layout layout) == some true
#guard Static.decideProgram [7,11] [] caller (inferred [] [2] neighbor layout) == some false
#guard Static.decideProgram [7,11] [] caller (inferred [] [2] layout neighbor) == some false

-- 显式 scope 内提前返回，未到达的后段不参与当前出口。
#guard decideBody (scopedArm layout) == some true
#guard decideBody (scopedArm neighbor) == some false
#guard Static.accepts [7,9,11] [] caller (program (scopedArm layout))
#guard !Static.accepts [7,9,11] [] caller (program (scopedArm neighbor))

end SHITalgebra.L1WindowBranchTests

namespace SHITalgebra.L1WindowTakeTests
open L1.Unified L1.Metadata
open L1.TakeLast (Input)
open L1TakeLastTests (sample caller)
open L1StaticWindowTests (around ds)
open L1FamilyTests (elem roots)
open L1MetadataTests (neighbor)
open L1UnifiedViewsTests (layout)
open E.Dep.Flow.Views (Layout)
open ViewsTests (second)

-- 成功时旧名 2 接管槽 90，根留在槽 20 并改名为 8。
def withLast (addr : Nat) : Layout :=
  ⟨fun s => if s = 90 then ⟨addr,4,10⟩ else (around layout).block s,
   fun a => if addr ≤ a ∧ a < addr + 4 then some 10 else ViewsTests.memory a⟩

def body (input : Input) (addr := 300) (emptyLayout := layout) :=
  L1WindowBranchTests.before (.takeLast sample.layout 90 input
    (.view ⟨withLast 300,{second with root := 2}⟩
      (.view ⟨withLast addr,{second with root := 8}⟩
        (.leave (.ret .ok (.pair (L1ResumeTests.pair 8) (.owned 2))))))
    (.view ⟨around emptyLayout,{second with root := 8}⟩ (.leave (.ret .err .plain))))

def program (b : Body) := Program.part (.dynamic ds [elem] b)
def check (b : Body) :=
  (Static.decideProgram [7,9,11] [] caller (program b), Static.accepts [7,9,11] [] caller (program b))
def replay (input : Input) :=
  L1FamilyTests.run [7,9,11] caller (body input) [input.tag == .ok] [elem] ds

theorem all_inputs (u : Input) :
    ((program (body u)).lower [7,9,11] [] caller).isSome = true :=
  (Static.exact_result (src := program (body u)) (host := [7,9,11]) (child := [])
    (hs := caller) (v := true) (by rfl)).1

-- 两个窗口独立合法。最后一次只访问根，仍须发现末元换了物理块。
theorem moved_last (u : Input) :
    ((program (body u 400)).lower [7,9,11] [] caller).isSome = false :=
  (Static.exact_result (src := program (body u 400)) (host := [7,9,11]) (child := [])
    (hs := caller) (v := false) (by rfl)).1

-- 去掉预设布局，只凭入口窗口仍能发现空臂移动相邻块。
def inferred (u : Input) (l : Layout) := Program.part (.dynamic roots [elem] (body u 300 l))
theorem moved_empty (u : Input) :
    ((inferred u neighbor).lower [7,9,11] [] caller).isSome = false :=
  (Static.exact_result (src := inferred u neighbor) (host := [7,9,11]) (child := [])
    (hs := caller) (v := false) (by rfl)).1

#guard check (body .empty) == (some true,true)
#guard check (body (.last [1,2] 42)) == (some true,true)
#guard (L1.Unified.lower [7,9,11] caller (body .empty 400)).isSome
#guard check (body .empty 400) == (some false,false)
#guard (L1.Unified.lower [7,9,11] caller (body (.last [] 42) 300 neighbor)).isSome
#guard check (body (.last [] 42) 300 neighbor) == (some false,false)
#guard Static.decideProgram [7,9,11] [] caller (inferred .empty layout) == some true
#guard Static.decideProgram [7,9,11] [] caller (inferred (.last [] 42) neighbor) == some false
#guard Static.decideProgram [7,9] [11] caller (program (body .empty)) == some false

-- 空臂没有占位末元的清理。非空时前缀先清理，末元在调用者读取后、根之前清理。
#guard replay .empty == some ([18,18],[8,1],0)
#guard replay (.last [] 42) == some ([14,22,18],[13,12,11],42)
#guard replay (.last [1,2] 42) == some ([22,22,14,22,18],[100,101,13,12,11],42)

end SHITalgebra.L1WindowTakeTests

namespace SHITalgebra.L1WindowFlowTests
open Owner L1.Unified L1.Metadata
open L1WindowBranchTests (before program)
open L1StaticWindowTests (around ds)
open L1FamilyTests (caller roots elem)
open L1StaticLoopTests (session again done)
open L1MetadataTests (neighbor)
open L1UnifiedViewsTests (layout)
open L1UnifiedParallelTests (rd wr)
open E.Dep.Flow.Views (Layout)
open ViewsTests (second)

def endView (l : Layout) (root := 2) : Body :=
  .view ⟨around l,{second with root}⟩ (.leave (.ret .ok (L1ResumeTests.pair root)))

def localScope (xs : List Nat) (l : Layout) :=
  before (.scope (session xs (.leave (.jump .fallthrough))) (endView l))

def looped (xs : List Nat) (l : Layout) :=
  before (.loop 1 (session xs again) (endView l))

def call (xs : List Nat) (l : Layout) :=
  before (.call {owned := .owned 2,into := ⟨.owned 14,.plain⟩}
    (.container L1TakeLastTests.sample.layout xs L1RecUseTests.hold (.leave (.ret .ok (.owned 8))))
    (endView l 14) (.leave (.ret .err .plain)))

def arms : L1.UnifiedParallel.Arms := ⟨[wr 2 81,rd 2],[rd 1]⟩
def mixed : List Storage.SplitCommute.Tagged := [.inl (wr 2 81),.inr (rd 1),.inl (rd 2)]
def par (l : Layout) :=
  before (.parallel ⟨arms,mixed,by decide⟩ (endView l))

def spec : L1.UnifiedJoin.Spec :=
  ⟨{owned := .owned 2,result := .owned 2,into := .owned 14},{shared := [1]},arms⟩
def returning (l : Layout) :=
  before (.parReturn ⟨spec,mixed,by decide⟩ (endView l 14))

def check (b : Body) :=
  (Static.decideProgram [7,9,11] [] caller (program b),Static.accepts [7,9,11] [] caller (program b))
def replay (b : Body) (bits : List Bool := []) :=
  L1FamilyTests.run [7,9,11] caller b bits [elem] ds
def samples (l : Layout) := [localScope [1,2] l,looped [1,2] l,call [1,2] l,par l,returning l]

-- 不给初始布局。跨过控制流后，仍须遵守首个窗口实际观察到的相邻块。
def inferred (b : Body) := Program.part (.dynamic roots [elem] b)
def observed (b : Body) := Static.decideProgram [7,11] [] caller (inferred b)

def insideWindow (l : Layout) :=
  before (.loop 1 (session [4] (.view ⟨around l,{second with root := 2}⟩ again)) done)

def innerCall (i : L1.TakeLast.Input) :=
  before (.call L1UnifiedContainerTests.sig
    (.takeLast L1TakeLastTests.sample.layout 90 i
      L1UnifiedContainerTests.found L1UnifiedContainerTests.empty)
    L1UnifiedContainerTests.success L1UnifiedContainerTests.empty)

def takeCheck (i : L1.TakeLast.Input) :=
  Static.decideProgram [5,7,9,11] [] L1TakeLastTests.caller (program (innerCall i))

-- 在任意输入下，检查成功的例子和只换掉相邻布局的反例。
theorem boundaries (xs : List Nat) :
    ((inferred (localScope xs layout)).lower [7,11] [] caller).isSome = true ∧
    ((inferred (looped xs layout)).lower [7,11] [] caller).isSome = true ∧
    ((inferred (call xs layout)).lower [7,11] [] caller).isSome = true ∧
    ((inferred (localScope xs neighbor)).lower [7,11] [] caller).isSome = false ∧
    ((inferred (looped xs neighbor)).lower [7,11] [] caller).isSome = false ∧
    ((inferred (call xs neighbor)).lower [7,11] [] caller).isSome = false := by
  have exactBody (b : Body) (v : Bool) (ok : observed b = some v) :=
    (Static.exact_result (src := inferred b) (host := [7,11]) (child := [])
      (hs := caller) (v := v) ok).1
  exact ⟨exactBody _ _ rfl,exactBody _ _ rfl,exactBody _ _ rfl,
    exactBody _ _ rfl,exactBody _ _ rfl,exactBody _ _ rfl⟩

#guard (samples layout).map check == List.replicate 5 (some true,true)
#guard (samples neighbor).map check == List.replicate 5 (some false,false)
#guard (samples neighbor).all fun b => (L1.Unified.lower [7,9,11] caller b).isSome
#guard (samples layout).map observed == List.replicate 5 (some true)
#guard (samples neighbor).map observed == List.replicate 5 (some false)
#guard takeCheck .empty == some true
#guard takeCheck (.last [1,2] 42) == some true

#guard replay (localScope [1,2] layout) == some ([22,22,14,18],[5,100,12,11],1)
#guard replay (call [1,2] layout) == some ([22,22,14,18],[5,100,12,11],1)
#guard replay (looped [1,2] layout) [false] == some ([14,18],[12,11],0)
#guard replay (looped [1,2] layout) [true,true,false] ==
  some ([22,22,22,22,14,18],[5,100,5,100,12,11],1)
#guard replay (par layout) == some ([14,18],[12,11],81)
#guard replay (returning layout) == some ([14,18],[12,11],81)

-- 回边本身打开窗口，完整检查必须能分辨两种布局。
#guard check (insideWindow layout) == (none,true)
#guard check (insideWindow neighbor) == (none,false)

end SHITalgebra.L1WindowFlowTests
