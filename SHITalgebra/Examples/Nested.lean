import SHITalgebra.Derived.Algebra.Nested
import SHITalgebra.Examples.Join

namespace SHITalgebra.E.Dep.Flow.Nested
open Renew (Cursor OK Cmd)
open Owner (Name)
open ReleaseOrder (Summary Tracks allows Covers demands guarantees providers)

namespace Tests
open JoinTests

private def start := build emptyState (.seq setup (child 1))
private def trial (b : Code) := start.bind fun s => analyze s b
private def readX : Code := .block [.event (.read 3)]
private def cleanup : Code := .block [.free 3,.free 2,.free 1]

-- 第 10 节的内层严格检查拒绝这个程序。新实验逐层封装，同一出口还能接上清理。
#guard (start.bind fun s => tryLoop s (.loop body)).isNone
#guard (trial (nest body 1)).isSome
#guard (trial (nest body 12)).map (·.links) == some [(30,10),(30,20)]
#guard (trial (.seq (nest body 12) cleanup)).isSome
#guard (trial (.seq (nest body 1) (.block [.free 1]))).isNone
#guard (trial (.seq (nest body 1) (.block [.free 2]))).isNone
#guard (trial (.loop (.seq readX (.branch (.loop body) readX)))).isSome

-- 第一轮可以提前清理 B，外层末尾却把 x 改成了 B 的子槽。
private def rebuildB : Code := .block [.free 2,.event (.root 2 20 0 .allocator)]
private def switch : Code := .seq (.block [.free 3]) (child 2)
private def changed : Code := .seq (.loop rebuildB) switch
#guard (trial changed).isSome
#guard (trial (.seq changed rebuildB)).isNone
#guard (trial (.loop changed)).isNone

-- 只丢失 B 的分配资格，所有者帧和依赖边仍相同。
private def useB : Code := .block [.event (.alloc 4 40 0 .value 2),.free 4]
private def dropB : Code := .block [.free 2,.event (.root 2 20 0 .value)]
private def revoked : Code := .seq (.loop useB) dropB
#guard (trial revoked).isSome
#guard (trial (.loop revoked)).isNone
#guard (trial (.loop (.seq (.loop body) (.block [.event (.move 3 4)])))).isNone

-- 首次只见 A，回放时外层还允许 B。内层不得恢复旧表。
#guard (start.bind fun s => tryLoop s (.seq (.loop readX) switch)).isSome
#guard (trial (.loop (.seq (.loop readX) switch))).isSome
private def editX : Code := .block [.event (.move 3 4),.event (.write 4 1),.event (.move 4 3)]
private def rebound := Code.loop (.seq (nest (.branch readX editX) 12) switch)
#guard (trial rebound).map (·.links) == some [(30,10),(30,20)]
#guard (trial (.seq rebound (.block [.free 1]))).isNone
#guard (trial (.seq rebound (.block [.free 2]))).isNone
#guard (trial (.seq rebound cleanup)).isSome
#guard (trial (.seq (.loop (.seq (.loop readX) dropB)) useB)).isNone
#guard (trial (.loop (.block [.event (.read 99)]))).isNone
#guard (trial (.seq body (.loop (.seq (.loop readX) switch)))).isSome

-- 若回放只读循环时错误地恢复首次入口，下一条指令就看不到新增依赖或丢失的资格。
#guard (trial (.loop (.seq (.loop readX) (.branch rebuildB switch)))).isNone
#guard (trial (.loop (.seq (.loop readX) (.seq useB dropB)))).isNone

-- 内层用 B 分配一个临时值再释放它。外层新增 x → B 不会中断 B。
private def withTemp := Code.loop (.seq (.loop useB) switch)
#guard (trial withTemp).map (·.links) == some [(30,10),(30,20)]
#guard (trial (.seq withTemp cleanup)).isSome
#guard (trial (.seq withTemp (.block [.free 2]))).isNone
#guard (trial (.loop (.seq (nest useB 12) switch))).isSome
-- 即使只有一个分支会重建 B，也必须保留这个限制，包多层不能丢失。
#guard (trial (.loop (.seq (nest (.branch useB rebuildB) 12) switch))).isNone

-- 若回放成功却只返回旧表，下一条释放 B 的路径会错误通过。
#guard (trial (.loop (.seq (.loop useB) (.branch rebuildB switch)))).isNone

-- x 的旧实例在 B 之前释放，补入 x → B 后仍能通过。
private def ordered := Code.seq (.block [.free 3]) (.seq rebuildB (child 1))
private def orderedLoop := Code.loop (.seq (.loop ordered) switch)
#guard (trial orderedLoop).isSome
#guard (trial (.seq body orderedLoop)).isSome

-- 只交换 F x 和 F B。首轮 x 依赖 A，错误在外层回边加入 x → B 时暴露。
private def reversed := Code.seq (.block [.free 2,.free 3,.event (.root 2 20 0 .allocator)]) (child 1)
private def outer (inner : Code) := Code.loop (.seq (.loop inner) switch)
#guard (trial reversed).isSome
#guard (trial (outer reversed)).isNone
#guard (trial (outer (.branch ordered reversed))).isNone
#guard (trial orderedLoop).map (·.links) == some [(30,10),(30,20)]
#guard (trial (.seq orderedLoop cleanup)).isSome
#guard (trial (.seq orderedLoop (.block [.free 2]))).isNone

-- 移交换名后仍按槽位判断。分支只有两臂都清理才能保证后段安全。
private def resetX := Code.seq (.block [.free 3]) (child 1)
private def renamed := Code.seq (.block [.event (.move 3 4),.free 4]) (child 1)
#guard (trial (outer (.seq (.branch resetX renamed) rebuildB))).isSome
#guard (trial (outer (.seq (.branch resetX readX) rebuildB))).isNone
#guard (trial (outer (.seq (.loop resetX) rebuildB))).isNone
#guard (trial (.loop (.seq (nest ordered 12) switch))).isSome
#guard (trial (.loop (.seq (nest reversed 12) switch))).isNone

-- 先释放旧 x 不能授权新 x 在依赖 B 时提前释放 B。
#guard (trial (outer (.seq switch rebuildB))).isNone

-- 按实际外层回边测试。顺序覆盖全部依赖，还得核对分配资格。
private def compareReplay (inner change : Code) := start.bind fun s => do
  let next ← build s change
  let a := join s next
  let (order,hit) ← replayProbe s (.loop inner) a
  return (a.links.all fun e => allows order e.1 e.2, hit)

#guard compareReplay ordered switch == some (true,true)
#guard compareReplay reversed switch == some (false,false)
#guard compareReplay useB dropB == some (true,false)
#guard compareReplay readX dropB == some (true,true)

-- 人为构造的自环已在旧表中。旧边可以复用，但没有 F 30 严格先于自身。
#guard (start.bind fun s => do
  let a := {s with links := (30,30) :: s.links}
  let (order,hit) ← replayProbe a (.loop resetX) a
  return (allows order 30 30,hit)) == some (false,true)

end Tests

end SHITalgebra.E.Dep.Flow.Nested
