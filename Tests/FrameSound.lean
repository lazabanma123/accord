import Accord.Proof.SourceSound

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

end Accord.Tests.FrameSound