import Accord.Optimization.C11LoopBound
import Accord.Optimization.C11Frames
import Accord.Optimization.C11Growth

/-! 在紧凑帧上识别反复扫描的固定增量。一次入口判定给出所有轮次的预算。
只优化内层载荷加法，循环计数、索引、错误出口与资源操作保持不变。 -/
namespace Accord.C11.LoopGrowth

structure Plan where
  pass : Nat
  budget : Growth.Budget
  key : LoopView.Key
  scan : LoopBound.Scan
  payload : Nat

-- 已经通过 LoopView 和 LoopBound 的访问器。按发射器的方式折叠长度比较，
-- 只看快版实际执行的单一路径。跳转后不拼接其他指令。
private def fastPath : Code → Bool → Option (List Op)
  | .block xs, _ => some (xs.filter fun op => !(op matches .port ..))
  | .seq (.block test) (.branch _ no), last => do
    guard (LoopBound.lengthTest test)
    fastPath no last
  | .seq a b, last => do
    let xs ← fastPath a false
    return xs ++ (← fastPath b last)
  | .exit .returned, true => some []
  | _, _ => none

private def sameLayout (k : LoopView.Key) (l : CellLayout) :=
  l.size == k.stride && l.alignment == k.alignment && (l.elements matches .scalar false)

-- 一次原样读取，返回的第二槽来自这次读取。允许帧压缩形成的同槽自赋。
def readLayout (p : Procedure) : Option CellLayout := do
  let ops ← fastPath (Frames.compact p).code true
  let [.push 0, .set _, .mem (.read 1) _, .elements (.get 1 item 3) l, .drop,
       .push 0, .set tag, .get src, .set dst, .pack 0, .set empty,
       .gather [_, (out, _), _], .push 0, .ret] := ops | none
  guard (tag != item && src == item && dst == out && empty != out)
  return l

def writeLayout (p : Procedure) : Option CellLayout := do
  let ops ← fastPath (Frames.compact p).code true
  let [.push 0, .set tmp, .mem (.read 1) _, .elements (.set 1 3 4) l,
       .mem (.write 1 0) _, .push 1, .ret] := ops | none
  guard (tmp != 4)
  return l

-- 只有直接返回且没有其他调用或运算的清理臂可以跳过。拒绝两臂都继续的分支，
-- 避免把不同路径上的读取、加法和写回误拼成一次更新。
private def returns : Code → Bool
  | .exit .returned => true
  | .seq (.block xs) b =>
    xs.all (fun op => match op with
      | .push .. | .get .. | .set .. | .pack .. | .gather .. | .ret
      | .mem (.free _) _ | .port .. => true
      | _ => false) && returns b
  | _ => false

def continuing : Code → Option (List (List Op))
  | .block xs => some (if xs.isEmpty then [] else [xs])
  | .seq a b => do
    let xs ← continuing a
    return xs ++ (← continuing b)
  | .branch a b =>
    if returns a then continuing b else if returns b then continuing a else none
  | _ => none

def increment (pass : Nat) : Code → Bool
  | .seq a (.block []) => increment pass a
  | .block [.get i, .push 1, .binary _ .add _, .set j] => i == pass && j == pass
  | _ => false

def certify (ps : Array Procedure) (test : List Op) (body : Code) : Option Plan := do
  let [.get pass, .push n, .binary _ .lt outer] := test | none
  guard (0 < n && n ≤ outer.hi)
  let .seq (.block [.push 0, .set start]) (.seq (.loop cond inner) tail) := body | none
  guard (increment pass tail)
  let k ← LoopView.certify ps cond inner
  let s ← LoopBound.refine? ps cond inner
  guard (start == s.index && ![s.index, s.limit, s.length].contains pass)
  let [ [.get _, .get _, .invoke get [(.shared, _), (.value, _), (.value, _)] none
          (some [(tag,_), (payload,_), (empty,_)]) _],
        [.push 0, .set tmp], [.get flag, .push 0, .binary _ .eq _],
        [.get value, .push delta, .binary _ .add r, .set next],
        [.get _, .get arg, .invoke set [(.owned, _), (.update, _), (.value, _), (.value, _)]
          none none _, .push 0, .binary _ .eq _],
        [.get _, .push 1, .binary _ .add _, .set _] ] ← continuing inner | none
  -- refine? 已固定长度、上下界、读写下标与回边。还须保护外层计数和返回载荷。
  guard (![tag, payload, empty, tmp, next].contains pass &&
    ![tag, empty, tmp].contains payload && payload == value && flag == tag && arg == next)
  guard ([1, 2, 4, 8].contains k.stride && r.lo == 0 && r.hi == 2 ^ (8 * k.stride) - 1 && 0 < delta)
  guard (sameLayout k (← readLayout (← ps.find? (·.name == get.text))))
  guard (sameLayout k (← writeLayout (← ps.find? (·.name == set.text))))
  let budget ← Growth.budget? r.hi.toNat n.toNat delta.toNat
  return ⟨pass, budget, k, s, payload⟩

-- 复用现有无符号加法。预算成立时，截断不会改变值。
def specialize (plan : Plan) (xs : List Op) : List Op :=
  match xs with
  | [.get x, .push d, .binary t .add r, .set y] =>
    if x == plan.payload && d == plan.budget.amount && r.lo == 0 && r.hi == plan.budget.high then
      [.get x, .push d, .binary t .wrappingAdd r, .set y]
    else xs
  | _ => xs

end Accord.C11.LoopGrowth
