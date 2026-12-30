import Accord.Proof.OriginSound

/-! 对跨帧证明的前提逐个构造可区分样例。手工帧不要求可由源码生成。 -/
namespace Accord.Tests.FrameSound
open Run

-- 2 和 7 是不同名字，但同指槽 3。两次访问之间还隔着普通值、写回、未激活列等。
private def caller : Frame :=
  {exec := ⟨some 0,10,none,none,none⟩
   env := fun x => if x == 0 then some 0 else if x == 2 || x == 7 then some 3
     else if x == 4 then some 4 else if x == 5 then some 5 else none
   heap.data := fun x => if [0,3,4,5].contains x then some 21 else none
   stack := [.scalar 1]
   vars := ({} : Std.HashMap Nat Value).insert 8 (.scalar 9)
   vacant := [6], width := 8}

private def mixed (l r : Passing) :=
  enter caller [(l,2),(.value,0),(.update,8),(.owned,4),(.taken,5),(.owned,6),(r,7)] true

#guard match mixed .shared .shared with
  | .ok (c,b) => c.stack.isEmpty && b.env 1 == some 3 && b.env 7 == some 3 &&
      b.env 4 == some 4 && b.env 5 == some 5 && b.vacant == [6] && b.env 6 == none
  | _ => false

private def alias (l r : Passing) : Bool :=
  match mixed l r with
  | .error e => e.startsWith "ALIAS:"
  | _ => false

#guard [Passing.taken,.owned].all fun m => alias m .shared && alias .shared m && alias m m

-- 相同数据和地址不足以归还共享参数。实际清理又重建的记录必须挡住返回。
private def restoreShared (release : Bool) :=
  let child : Frame := {caller with
    env := fun x => if x == 0 then some 0 else if x == 1 then some 3 else none
    released := if release then ({} : Std.HashSet Nat).insert 3 else {}
    heap.epoch := fun i => if release && i == 3 then 1 else 0
    stack := [],vacant := [],exit := some .returned,result := some (.scalar 0)}
  leave caller child [(.shared,2)] none none none

#guard (restoreShared false).toOption.isSome
#guard match restoreShared true with
  | .error e => e.startsWith "RESOURCE:"
  | _ => false

-- 非对象字段、占位均不占配额。耗尽最后一步后仍须收完工作表。
private def cascade (fuel : Nat) :=
  let tree := #[Stored.owned 7 [.vacant,.owned 8 [],.value (.scalar 0)],.owned 9 []]
  let f : Frame := {caller with
    exec := ⟨some 0,fuel,some #[],none,none⟩
    trees := ({} : Std.HashMap Nat (Array Stored)).insert 3 tree}
  releaseChildren f 2 "xs"

#guard match cascade 3 with
  | .ok f => f.exec.remaining == some 3 && f.exec.fuel == 0 && f.heap.data 3 == some 21 &&
    f.trees.isEmpty && f.exec.events == some #["F xs child depth=2","F xs child depth=1","F xs child depth=1"]
  | _ => false
#guard match cascade 2 with
  | .error e => e.startsWith "LIMIT:"
  | _ => false

private def compacting := "fn spin = (x: mut Owned(i32), a: ref Owned(i32), b: ref Owned(i32)) -> () {
    let i = 0;
    while i < 135 {
        let z = heap.new(a.read() + b.read());
        i = i + 1;
        if i < 135 { continue; }
        x = z;
    }
    ()
}
fn main = () -> i32 {
    let x = heap.new(0);
    let y = heap.new(21);
    spin(x, y, y);
    x.read()
}"
#guard (runSource compacting false 100000 (some 3)).toOption.map (·.value) == some 42
#guard match runSource compacting false 100000 (some 2) with
  | .error e => e.contains "OOM:"
  | _ => false
#guard match runSource compacting false 450 (some 3) with
  | .error e => e.contains "LIMIT:"
  | _ => false

-- E 用不同的提示槽表示同槽共享的两个名字。未激活列也有一项责任。
open NameBalance
private def enterNames : List Op :=
  [0,2,4,5,6,7].map fun i => .port (.create i i 0)

private def suspendName : Op := .port (.free 6)
private def restoreName : Op := .port (.create 6 19 0)

#guard match Projection.Replay.run {} (enterNames.flatMap Op.effects) with
  | some (a,_) =>
    caller.env 2 == caller.env 7 && a.frame.env 2 != a.frame.env 7 &&
    [0,1,2,3,4,5,6,7].all fun i => count caller i == mark a.frame.env i && offset caller {} enterNames i == 0
  | none => false

#guard count caller 6 == 1 && count {caller with vacant := [6,6]} 6 == 2 &&
  count {caller with vacant := [2,6]} 2 == 2
#guard match Acceptance.step #[] 1 caller suspendName,
    Projection.Replay.run {} ((enterNames ++ [suspendName]).flatMap Op.effects) with
  | .ok f, some (a,_) => count f 6 == 1 && mark a.frame.env 6 == 0 &&
    offset caller {} (enterNames ++ [suspendName]) 6 == 1 &&
    offset caller {} (enterNames ++ [suspendName,restoreName]) 6 == 0
  | _,_ => false

-- 先接管 5 再交还给 5 合法，覆盖只读实参或者重复接收 5 均应失败。
private def handoff (mode : Passing) (again : Bool) : Op :=
  .invoke default [(.shared,2),(.shared,7),(.owned,6),(mode,5)] none
    (some (if again then [(5,.ownedI32),(5,.ownedI32)] else [(5,.ownedI32)]))
    (if again then [17,18] else [17])
private def acceptHandoff (m : Passing) (again : Bool) :=
  (Projection.Replay.run {} ((enterNames ++ [handoff m again]).flatMap Op.effects)).isSome
#guard acceptHandoff .taken false && !acceptHandoff .shared false && !acceptHandoff .taken true

-- 同样的列数不代表返回布局一致，类型比较要深入函数的参数和结果。
private def deep (x : Ty) : Ty := .arrow [.applied "Pair" [.bool,.cell x]] (.cell (.named "R"))
#guard ResultPorts.compatible (some [(1,deep .str)]) (some [(17,deep .str)])
#guard !ResultPorts.compatible (some [(1,deep .str)]) (some [(17,deep .bool)])
#guard !ResultPorts.compatible (some [(1,.ownedI32)]) (some [(17,.i32)])

-- 人工 IR。只有投影登记了 6，空入口并未收到 6。
-- 同一段指令在含第六个资源形参的子帧中成立。
private def useSix := Op.invoke default [(.shared,6)] none none []
private def borrowed : Code :=
  .seq (.block [.port (.create 0 0 0),restoreName,useSix,suspendName,.port (.free 0)])
    (.exit .returned)
private def six := PortScan.inputs [.value,.value,.value,.value,.value,.shared] true
private def emptyStart (_ : Nat) : Int := 0

#guard borrowed.project.check
#guard PortScan.check six borrowed && !PortScan.check emptyStart borrowed

-- 零次迭代或任意次回边都必须保留入口差额。提前返回的分支无需汇入后继。
private def guardedLoop (jump : Exit) (back : Bool) : Code :=
  let leave : Code := .seq (.block (if back then [suspendName,restoreName] else [suspendName]))
    (.exit jump)
  .seq (.loop [] (.branch leave (.block []))) (.block [useSix])

#guard [Exit.again,.stop].all fun e =>
  PortScan.check emptyStart (guardedLoop e true) && !PortScan.check emptyStart (guardedLoop e false)
#guard PortScan.check emptyStart (guardedLoop .returned false)
#guard !PortScan.check emptyStart (.loop [suspendName] (.block [useSix]))
#guard !PortScan.check emptyStart
  (.seq (.branch (.block []) (.block [suspendName])) (.block [useSix]))

-- 直接调用通过的过程，不一定适用于闭包的空帧入口。
private def child : Procedure := { (default : Procedure) with
  name := "child", code := borrowed, modes := [.value,.value,.value,.value,.value,.shared]}
private def producer (op : Op) : Procedure :=
  {(default : Procedure) with name := "main", code := .seq (.block [op,.drop,.push 0,.ret]) (.exit .returned)}

#guard PortScan.audit #[child]
#guard !PortScan.audit #[child,producer (.function "child" 0)]
#guard !PortScan.audit #[child,producer (.worker default "child")]
#guard !PortScan.audit #[{child with name := "main"}]

-- 检查实际接受入口，而非单独调用核对器。两条旧检查均通过。
private def portRejected (ps : Array Procedure) : Bool :=
  ps.all (fun p => p.code.project.check && p.code.allOps Op.hintsFit) &&
    match checkProcedures ps with
    | .ok _ => false
    | .error msg => msg.contains "入口资源与调用端口不匹配"

#guard (checkProcedures #[child]).toOption.isSome
#guard portRejected #[child,producer (.function "child" 0)]
#guard portRejected #[child,producer (.worker default "child")]
#guard portRejected #[{child with name := "main"}]

-- 入口名字能通过空帧检查，仍不足以证明有构造该闭包的指令。
private def literals : Array Procedure := #[producer (.function "child" 0),
  {(default : Procedure) with name := "child", code := .seq (.block [.push 1,.ret]) (.exit .returned)}]

#guard (checkProcedures literals).toOption.isSome
#guard (literals.find? (·.name == "main")).isSome && PortScan.usesEmpty literals "main"

private theorem literal : Origin.Source literals "child" :=
  ⟨producer (.function "child" 0),by simp [literals],rfl⟩

private theorem noMain : ¬ Origin.Source literals "main" := by
  rintro ⟨p,mem,missing⟩
  simp [literals] at mem
  rcases mem with rfl | rfl <;> contradiction

-- 同一棵拥有树的最深处只换一个捕获目标，第一份通过，第二份不通过。
private def nested (name : String) : Stored :=
  .owned 1 [.owned 2 [.value (.record #[.closure "child" [.closure name []]])]]

private theorem nested_iff (name : String) : Origin.Safe literals (nested name) ↔ Origin.Source literals name := by
  constructor
  · intro safe
    cases safe with
    | owned sub =>
      cases sub _ (List.mem_cons_self) with
      | owned leaf =>
        cases leaf _ (List.mem_cons_self) with
        | value record =>
          cases record with
          | record fields =>
            cases fields _ (Array.mem_singleton.mpr rfl) with
            | closure _ captures =>
              cases captures _ (List.mem_cons_self) with
              | closure src _ => exact src
  · intro src
    unfold nested
    apply Origin.Safe.owned
    simp only [List.mem_singleton,forall_eq]
    apply Origin.Safe.owned
    simp only [List.mem_singleton,forall_eq]
    apply Origin.Safe.value
    apply Origin.Known.record
    simp only [Array.mem_singleton,forall_eq]
    exact .closure literal (by simpa using Origin.Known.closure src (xs := []) (by simp))

example : Origin.Safe literals (nested "child") := (nested_iff _).mpr literal
example : ¬ Origin.Safe literals (nested "main") := fun h => noMain ((nested_iff _).mp h)

-- 对返回的部分应用再施加参数，只有真正调用时才计算除法。
private def deferred (d : Nat) := s!"fn divide = d: i32 -> n: i32 -> i32 \{ n / d }
fn make = d: i32 -> (i32 -> i32) \{ divide(d) }
fn main = () -> i32 \{ let f = make({d}); f(84) }"
#guard (runSource (deferred 2)).toOption.map (·.value) == some 42
#guard match runSource (deferred 0) with
  | .error e => e.contains "DIV_ZERO"
  | _ => false

end Accord.Tests.FrameSound