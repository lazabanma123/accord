import Accord.Proof.ElementMatch

/-! 对照真实 executeOp。手工帧专门隔开空槽、空列、普通值和拥有子树的元素。 -/
namespace Accord.Tests.ElementSound
open Run

private def block : Frame :=
  {exec := ⟨some 0,10,none,none,none⟩
   width := 8
   env := fun x => if [0,2,3,5].contains x then some x else none
   heap.data := fun i => if [0,2,3,5].contains i then some (10*i) else none
   trees := ({} : Std.HashMap Nat (Array Stored)).insert 5
     #[.owned 51 [.owned 52 []],.vacant,.value (.scalar 53)]
   stack := [.scalar 1026] -- 16 字节，4 字节对齐
   vars := (({} : Std.HashMap Nat Value).insert 6 (.scalar 0)).insert 7 (.scalar 54)
   vacant := [4]}

private def execute (f : Frame) (op : ElementOp) :=
  Acceptance.step #[] 1 f (.elements op {size := 4, alignment := 4})

private def owns := execute block (.append 2 5 .ownedI32)

private def grow (f : Frame) :=
  execute {f with stack := [.scalar 2050,.scalar 1026]} (.relocate 2 3)

-- 入块后不释放。扩容后旧块可清空，新块承担 50、51、52 三份清理。
#guard match owns >>= grow with
  | .ok f => f.trees[2]?.isNone && f.env 5 == none && f.heap.data 5 == none &&
      f.trees[5]?.isNone && f.exec.remaining == some 0 &&
      match releaseChildren f 3 "new" with
      | .ok r => r.exec.remaining == some 3 && r.exec.fuel == 7 && r.trees.isEmpty
      | _ => false
  | _ => false

-- 原槽 5 被撤销，回到槽 1。再清理块不能重复返还，清理新根只释放两个后代。
#guard match (owns >>= grow) >>= fun f => execute f (.take 3 9 .ownedI32 17) with
  | .ok f =>
    f.width == 10 && f.env 9 == some 1 && f.heap.data 1 == some 50 &&
    f.trees[3]?.isNone && f.exec.remaining == some 0 &&
    match f.trees[1]?, releaseChildren f 9 "item" with
    | some #[Stored.owned 51 [Stored.owned 52 []],Stored.vacant,Stored.value (Value.scalar 53)], .ok r =>
      r.exec.remaining == some 2 && r.trees.isEmpty
    | _, _ => false
  | _ => false

private def denied (op : ElementOp) (reason : String) :=
  match owns >>= fun f => execute f op with
  | .error msg => msg.contains reason
  | .ok _ => false

#guard denied (.get 2 9 6) "COPY:"
#guard denied (.set 2 6 7) "COPY:"
#guard denied (.take 2 3 .ownedI32 1) "覆盖"
#guard denied (.take 2 9 .i32 0) "类型不匹配"
#guard denied (.append 2 2 .ownedI32) "所有权环"

-- 空列和标量都不创建拥有对象。换位后先弹出空列，原标量仍可读写。
private def plain : Check Frame := do
  let a ← execute block (.append 2 4 .ownedI32)
  let b ← execute a (.append 2 7 .i32)
  let c ← execute b (.swapLast 2 6)
  let d ← execute c (.take 2 10 .ownedI32 17)
  let e ← execute d (.set 2 6 6)
  execute e (.get 2 11 6)

#guard match plain with
  | .ok f => f.env 10 == none && f.vacant == [10] && f.exec.remaining == some 0 &&
    match f.vars[11]?,f.trees[2]? with
    | some (Value.scalar 0),some #[Stored.value (Value.scalar 0)] => true
    | _,_ => false
  | _ => false

-- 人工破坏 Attached。在空槽 1 私藏上一任的子树，弹出无子对象时便会错误继承。
private def stale :=
  let trees := (block.trees.insert 1 #[.owned 99 []]).insert 2 #[.owned 18 []]
  execute {block with trees} (.take 2 9 .ownedI32 17)

#guard match stale with
  | .ok f => f.env 9 == some 1 && f.heap.data 1 == some 18 &&
    match f.trees[1]? with
    | some #[Stored.owned 99 []] => true
    | _ => false
  | _ => false

-- 单看树操作，真实对象可以移交。但对空的 E 前缀不能凭空 free 5。
private def give := Op.elements (.append 2 5 .ownedI32) {size := 4,alignment := 4}
private def take := Op.elements (.take 2 9 .ownedI32 17) {size := 4,alignment := 4}

#guard owns.toOption.isSome && (Projection.Replay.run {} give.effects).isNone
#guard match Projection.Replay.run {} ([.create 5 17 0] ++ give.effects ++ take.effects) with
  | some (q,_) => q.frame.env 5 == none && q.frame.env 9 == some 17
  | none => false
#guard (Projection.Replay.run {} ([.create 5 17 0] ++ give.effects ++ give.effects)).isNone
#guard (Projection.Replay.run {} (take.effects ++ take.effects)).isNone

end Accord.Tests.ElementSound