# 调用、递归与容器操作

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 函数调用与相互递归

[L1Calls.lean](../../../SHITalgebra/Derived/L1/L1Calls.lean) 把一组已解析的过程接到调用者的控制流上。调用者先执行直线初始化，再按顺序调用，最后进入可含嵌套循环和提前返回的后段。每次移交一个独占整槽。被调过程可以改变载荷，正常返回必须交还原槽的同一世代。局部名字和槽属于各自的调用帧。

1. `compile` 通过 `RecursiveArg.checkGroup` 一次检查整个函数组。调用点按当前名字查槽，并从创建历史取分配依赖。已移走的旧名和仍有其他活槽依赖的分配器都不能作为单独的实参。
2. `static_checked` 用占位值生成可通过 E 检查的资源投影。`checked` 允许替换为任意载荷，但要求写回的名字和次数与调用顺序一致。占位值只供检查，不能用作计算结果。
3. `prefix_safe` 覆盖每个调用的任意有限步选择。栈未清空时，调用者不持有传入的槽，只有当前深度持有参数。全部返回后，实际堆与逐次写回的堆相等，未传入的槽保持原值。`after_safe` 和 `execution` 将实际写回接到后段的前缀安全、返回值交接和清理证明。

在仓库根目录运行 `lake build`，然后用 PowerShell 回放 [L1CallsTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1CallsTests
open SHITalgebra.L1ResumeTests (caller)
#eval (staticOK sample, staticOK selfCall)
#eval pause selfCall [List.replicate 100 true]
#eval pause sample [direct,nested]
#eval replay sample complete [false]
#eval replay sample cycleBits [true]
#eval ((L1.Calls.compile [7] caller {sample with calls := [⟨0,2⟩]}).isSome,
       (L1.Calls.compile [7] caller {sample with calls := [⟨0,1⟩]}).isSome,
       (L1.Calls.compile [] caller sample).isSome)
#print axioms L1.Calls.checked
#print axioms L1.Calls.static_checked
#print axioms L1.Calls.prefix_safe
#print axioms L1.Calls.after_safe
#print axioms L1.Calls.execution
'@ | lake env lean --stdin
```

两个静态投影均通过。自递归走 100 步后深度为 101。第二次调用暂停在深度 2 时，调用者看不到名字 8 和槽 20，当前帧持有槽 20，值为 84。

| 第二次调用路径 | 两次写回 | 处理器读数 | 清理名字顺序 |
| --- | --- | --- | --- |
| 1 → 2 | 17、42 | 42 | 3、12、11 |
| 1 → 2 → 1 | 17、84 | 84 | 3、12、11 |

最后三个拒绝用例依次传入旧名、单独传入仍被依赖的父分配器、撤掉返回处理器所需的授权。结果为 `(false, false, false)`。

**范围。** 目前调用者的调用点集中在后段之前。组内支持分支、自递归和相互递归，每次嵌套调用转交同一形参。分支选择由外部提供。尚未覆盖循环体内的任意调用点、多参数交接、消费或换新实例的调用契约，也不要求递归终止。

## 控制流中的调用

[L1CallFlow.lean](../../../SHITalgebra/Derived/L1/L1CallFlow.lean) 将单个整槽的调用扩展到调用者的分支、循环、词法块和各自的后段。循环体只检查一次。两轮经过同一个调用点时，可以有不同的递归深度和写回值。

**静态检查。** `sites` 在每个调用点核对当前名字和分配依赖，`Control.compile` 检查带占位写回的控制流投影。两项都要通过。例如，普通写入分配器可能合法，但将分配器单独移交时，仍由调用者持有的子资源会阻止这次调用。`checked` 证明生成的静态计划通过 E 的资源与授权检查。

**执行与证明。** `Route` 描述一条有限源路径，`Line` 为每次动态调用分别给出递归步进选择。`located` 证明能从检查通过的程序恢复这条路径上的调用环境和清理指令。`prefix_safe` 覆盖调用暂停和正常归还。暂停时实参仍由递归栈持有，后段尚未执行。`execution` 将实际写回接到返回处理器。`paired` 证明同一条路径的静态计划和具体执行计划均能完成交接与清理。去掉生成的释放并隐藏写入值后，两边返回前的源指令序列一致。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1CallFlowTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1CallFlowTests
open SHITalgebra.L1ResumeTests (caller)
#eval replay (success deep)
#eval replay failure
#eval pause
#eval (replay (success L1CallsTests.nested)).isNone
#eval ((L1.Control.compile [7] caller (checkArg 1).body.projected).isSome,
       (L1.CallFlow.compile [7] caller (checkArg 1)).isSome,
       (L1.CallFlow.compile [7] caller (checkArg 2)).isSome)
#eval ((L1.CallFlow.compile [7] caller (afterScope 4)).isSome,
       (L1.CallFlow.compile [7] caller (afterScope 2)).isSome)
#print axioms L1.CallFlow.checked
#print axioms L1.CallFlow.prefix_safe
#print axioms L1.CallFlow.execution
#print axioms L1.CallFlow.correspondence
#print axioms L1.CallFlow.paired
'@ | lake env lean --stdin
```

| 第二轮的路径 | 两轮对名字 8 的写回 | 处理器读数 | 清理名字顺序 |
| --- | --- | --- | --- |
| 递归归还后 break | 42、84 | 84 | 4、4、3、12、11 |
| 从内层直接返回 Err | 42、17 | 17 | 4、4、3、13、11 |
| 暂停在递归深度 2 | 42、尚未归还 | 未执行 | 只清理了第一轮的 4 |

分配器对照结果为 `(true, false, true)`，依次为只检查占位写回、完整检查传入父分配器、完整检查传入子资源。出块后调用已清理的局部名字失败，改用外层名字成功。

**范围。** 这一步扩展的是调用者。被调过程仍使用 `Calls.Proc`，只交还同一整槽。测试提供带 `Route` 证明的有限路径，未按具体数值计算分支条件。静态检查保守地遍历所有语法分支及后段，包含不可达的调用点。

## 多参数直接调用与结果交接

[L1Direct.lean](../../../SHITalgebra/Derived/L1/L1Direct.lean) 的 `Site` 描述已经完成名字解析的直接调用。共享形参按实参名读取，拥有的参数按聚合值的叶子移交。被调者可以写入、移动、创建资源。出口按结果树和接收模式生成 Move，再按创建逆序清理没有交还的局部资源。调用者只看见保留的资源和新绑定的结果名。

- `separate` 与 `disjoint` 核对所有实参，即使函数体没有读取它们。共享之间可以重复，所有权参数对应的槽必须互异，且不得与共享参数重叠。调用者保留子资源时，不能单独交出父分配器。
- `guarded` 与 `shared_intact` 约束实际指令，包括自动生成的移动和清理。任意指令前缀都保留共享参数的名字、槽位、世代和内容。分配操作在擦除提供者名字前单独检查，本原型要求分配器为被调者所有或在本次调用内创建。
- `delivered` 在函数体结束时划分交还和释放的资源。交还字段保留实例和分配依赖，仍在局部且未交还的实例释放一次。`names` 证明原所有者名全部失效。`advance` 将调用后的名字和依赖表交给下一条语句。

`Loop.Body.direct` 和 `CallFlow.Body.direct` 共用这一实现。多参数直接调用可以出现在分支、循环和词法块内，也可将结果交给已有的单参数递归组。两种调用都走原有的控制流出口检查。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1DirectTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1DirectTests
#eval ((link twice).isSome, (link {twice with owned := .owned 3,body := []}).isSome,
       (link {twice with body := [.write 3 0]}).isSome)
#eval inspect exchange
#eval replay
#eval ((check [.read 4]).isSome,(check [.read 5]).isSome,
       (check [.read 6]).isSome,(check [.read 8,.read 9]).isSome)
#eval ((link {body := [.alloc 6 60 12 .value 1]}).isSome,
       (link {owned := L1ResumeTests.pair 2,body := [.alloc 6 60 12 .value 1]}).isSome)
#print axioms L1.Direct.separate
#print axioms L1.Direct.disjoint
#print axioms L1.Direct.shared_intact
#print axioms L1.Direct.names
#print axioms L1.Direct.delivered
#print axioms L1.CallFlow.checked
#print axioms L1.CallFlow.paired
'@ | lake env lean --stdin
```

第一组结果为 `(true, false, false)`，依次检查重复共享、同一实参同时共享和移交、经共享参数写入。这里只投影读取，不计算数值加法。

| 两轮循环中的操作 | 回放结果 |
| --- | --- |
| 两次共享传入名字 3 | 槽 30 的值始终为 1 |
| 改写 4 并交还给 8 | 同一槽 40 每轮写入 42，随后递归分别写回 42、84 |
| 消费 5 | 每轮在被调者出口释放槽 50，调用者可立即用名字 7 复用它。两轮共释放四次 |
| 创建 6 并交还给 9 | 每轮由调用者清理 9。槽 60 的最终世代为 2 |

后段读旧名 4、5、6 均失败，读取 8、9 成功。分配器对照为 `(false, true)`，分别使用未传入的父分配器和连同子资源一起移交的父分配器。

**范围。** 本步的多参数函数体为已解析的直线事件，调用前已消除名字遮蔽，结果使用新名字。共享读和移交由调用点显式给出。多参数递归、函数体内的任意控制流、从源码推导形参与实参的对应关系尚未覆盖。

## 多参数函数内部的控制流

[L1Callee.lean](../../../SHITalgebra/Derived/L1/L1Callee.lean) 为被调者和调用者的后段复用 `Loop.Body`。一个多参数调用可以在自己的分支、循环和词法块中提前返回。每个 `return` 按标签匹配调用者提供的接收模式，先移交结果，再清理本次调用仍持有的局部实例，随后在该出口的资源表上检查对应后段。两条路径即使返回同一标签、绑定同一个名字，结果的分配依赖也可能不同。

- `emitted` 和 `checked` 证明生成的计划满足 E 的资源及授权检查。`no_jump` 排除越过函数边界的循环跳转。`returns` 给出至少一条抽象返回路径，不推断实际终止性。
- `prefix_safe` 和 `shared_intact` 覆盖有限返回路径的每个指令前缀，包括自动清理。入口保留的名字不能重新绑定，出口仍须指向原槽。由此可排除中途自动释放后又恢复同名的情况。
- `execution` 将被调者路径、载荷交接、调用者后段和最外层处理器接成一条受检查的执行轨迹。它同时给出内层返回的 `ResultExit.Delivered` 与外层退出的 `Unwind.Complete`。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1CalleeTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1CalleeTests
#eval replay sample zero
#eval replay sample viaBreak
#eval replay sample viaErr
#eval replay common [true]
#eval replay common [false]
#eval (canMoveParent success, canMoveParent (.leave (.ret .ok (.owned 2))),
       canMoveParent common.call.body)
#eval (badArm (.step [.write 3 99] early), badArm (.branch 1 early early),
       badArm (.direct {shared := [3],body := [.read 3]} early))
#print axioms L1.Callee.checked
#print axioms L1.Callee.returns
#print axioms L1.Callee.no_jump
#print axioms L1.Callee.prefix_safe
#print axioms L1.Callee.shared_intact
#print axioms L1.Callee.execution
'@ | lake env lean --stdin
```

调用者保留分配器 1，移交依赖它的资源 2，重复共享条件名 3。每轮创建临时资源 4。成功时返回新资源 5，失败时归还 2。调用者将两种结果都绑定到 8。

| 被调者路径 | 返回移动 | 处理器读数 | 实际清理顺序 |
| --- | --- | --- | --- |
| 零轮后成功 | 5 → 8 | 42 | 2、3、12、11 |
| continue 后 break，再成功 | 5 → 8 | 42 | 4、4、2、3、12、11 |
| continue 后从内层返回 Err | 2 → 8 | 10 | 4、4、3、13、11 |

另一个用例让两个分支都返回 Ok。共用读取 8 的后段时，两臂分别读到 42 和 10。将后段改成单独移交分配器 1 时，独立的新结果允许，依赖 1 的原结果拒绝，包含两臂的整个程序也拒绝。三项结果为 `(true, false, false)`。

**范围。** 顶层样例从直线准备段进入一次结构化调用。被调者与后段可嵌套已有的直线多参数调用。当前按出口分别检查后段，未证明共享编译结果或计划大小上界。分支由外部选择。下一节在被调者入口接入递归组。

## 多参数递归调用

[L1RecGroup.lean](../../../SHITalgebra/Derived/L1/L1RecGroup.lean) 把一个相互递归的过程组放在 `Callee` 被调者的结构化函数体之前。组内调用传递同一组共享参数和所有者。一个名字可以重复共享，独占参数必须互异，且不得与共享参数重合。组内可读共享参数，可读写所有者。每帧另有独立的局部名字和槽位。

- `checkGroup` 遍历每个定义，分别检查局部指令和参数权限。调用点只检查返回后的继续位置，不按调用深度展开。`active_access` 证明栈顶能取得参数，写入目标在所有挂起帧中不可见。`frame_exit` 证明每帧返回时局部堆清空。
- `prefix_safe` 覆盖任意有限步，按调用顺序在入口堆上执行参数读写。名字绑定、槽位世代和未移交槽的内容保持不变。选择位用尽时栈可以非空，`paused` 保证此时无法执行后段。
- `static_checked` 核对静态后段的 E 计划。`projected` 证明实际参数读写序列可以复用这个后段。`checked` 和 `execution` 将栈清空后的实际投影接到 E 授权检查、被调者的结果交接和调用者的完整清理。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1RecGroupTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1RecGroupTests
#eval snapshot (nested.take 8)
#eval snapshot nested
#eval replay (nested.take 13) L1CalleeTests.viaErr
#eval replay short L1CalleeTests.viaErr
#eval replay nested L1CalleeTests.viaErr
#eval replay bounce L1CalleeTests.zero
#eval (accepts (.read 3 (.write 6 7 .ret)), accepts (.branch 3 .ret (.write 3 7 .ret)),
       accepts (.read 1 .ret), acceptsArgs (.pair group.base.call.owned (.owned 2)),
       acceptsArgs (.pair group.base.call.owned (.owned 3)))
#eval (forever.observe (List.replicate 64 false)).map (fun r => r.1.length)
#print axioms L1.RecGroup.active_access
#print axioms L1.RecGroup.frame_exit
#print axioms L1.RecGroup.prefix_safe
#print axioms L1.RecGroup.static_checked
#print axioms L1.RecGroup.checked
#print axioms L1.RecGroup.execution
'@ | lake env lean --stdin
```

样例移交资源 2、6，重复共享 3，调用者保留分配器 1。第 8 步的栈深为 2，两个局部槽 90 分别保存 456 和 123。内层将 2、6 写成 22、66。第 13 步尚未弹出外层帧，回放返回 `none`。第 14 步栈清空，2 已改成 44，6 仍为 66。

| 执行路径 | 处理器读数 | 外部堆上的清理顺序 |
| --- | --- | --- |
| 直接返回，再走 Err | 11 | 4、4、6、3、13、11 |
| 调用另一过程后返回，再走 Err | 44 | 4、4、6、3、13、11 |
| 两过程互调回原过程，再走 Ok | 42 | 6、2、3、12、11 |

权限检查依次得到 `(true, false, false, false, false)`，覆盖普通读写、未选分支写共享参数、读取调用者保留的分配器、重复移交、共享与移交重叠。持续自调 64 步后有 65 帧，未合成返回。

**范围。** 形参已经对齐。递归边暂时整包转交和归还同一批实例，消费、替换与按标签返回发生在递归组退出后的结构化函数体中。未覆盖每层自行选择实参或返回不同资源的递归。分支选择由外部提供，不证明终止性、实际栈容量或源码前端。

## 递归中改变实参和返回实例

[L1RecChange.lean](../../../SHITalgebra/Derived/L1/L1RecChange.lean) 在独立的 Lean 模型中尝试另一类递归契约。每个已特化的过程有两个分支。直达分支执行一次 `base`，递归分支执行 `down`、调用目标过程、执行 `up`。这三段复用 `Direct.Site`，均可选择共享参数、移交所有者、创建新实例或消费旧实例。调用只保留目标编号。

**如何只检查有限个定义。** 每个过程的 `setup` 给出入口样本。检查器从直达分支计算出口摘要。它检查 `down` 的出口能否进入目标过程，再从目标的出口摘要检查 `up`，要求它和本过程的直达分支得到相同的资源状态。组内所有定义都必须通过。只有最外层实际执行一次 `setup`。内层沿用真实堆，样本里的载荷不会覆盖运行中的值。

- `identical` 从两份有限名字清单和分配历史相等推出资源状态相等。历史包含存活槽的创建顺序、分配器和依赖边。`within` 限制各段及递归目标的权限，禁止将上层保留且未共享的资源转交给下一层读取。
- `projected` 按递归边数归纳。任意有限返回路径都到达同一出口资源表，保留名字的访问限制沿调用链传递。`prefix_safe` 覆盖该路径的任意指令前缀。`paused` 单独验证只向下走的前缀，不执行返回段。
- `returned` 对任意符合入口的实际堆证明旧所有者名已退出，保留实例的槽、世代和值不变。对每个槽的每一代，入口存活数加创建数等于释放数加出口存活数。
- `checked` 和 `execution` 把任意有限返回路径接到同一份调用者后段，复用 E 的授权检查和 `Unwind.Complete` 的最终清理证明。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1RecChangeTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1RecChangeTests
#eval pause 2
#eval pause 3
#eval replay 0
#eval replay 1
#eval replay 3
#eval replay 5
#eval deps false
#eval deps true
#eval (accepts left, accepts {left with up := {left.up with shared := [3,4]}},
       accepts {left with up := fresh 9 8 81 44},
       (L1.RecChange.compile [7] L1ResumeTests.caller stale).isSome,
       (L1.RecChange.compile [] L1ResumeTests.caller sample).isSome)
#print axioms L1.RecChange.identical
#print axioms L1.RecChange.projected
#print axioms L1.RecChange.prefix_safe
#print axioms L1.RecChange.paused
#print axioms L1.RecChange.returned
#print axioms L1.RecChange.checked
#print axioms L1.RecChange.execution
'@ | lake env lean --stdin
```

外层持有 6 和 2，将 6 移给本层的 4，仅把 2 交给内层。互相调用的两个过程在下降时交替消费 2、7 并创建 7、2，在返回时交替接收 9、8 并产生新的 8、9。外层恢复后读取 4，再把 8 交给 10。

| 观察位置 | 结果 |
| --- | --- |
| 下降两次 | 槽 20 的第一代已释放，7 指向槽 70，值为 27 |
| 下降三次 | 2 再次指向槽 20，值为 72，世代已推进。4 仍持有槽 60，10 尚未绑定 |
| 直达或下降一次后返回 | 处理器分别读到 11、21 |
| 下降三次或五次后返回 | 处理器都读到 44。槽 20 与 80 分别经历两代或三代，最终每代都清理完毕 |

两个依赖用例的出口均为 `11 → 10` 和 `8 → 80`。槽 80 独立时通过，仅在递归分支增加分配依赖 `80 → 10` 时被拒绝。最后五项检查为 `(true, false, false, false, false)`，依次覆盖原程序、越权共享 4、返回槽不符、后段读取旧名、缺少能力 7。

**范围。** 每个定义有一个直达分支和一个只含一次组内调用的递归分支。选择由外部给出的下降次数表示。当前要求精确匹配已特化的名字、槽位和分配历史，仅允许载荷和世代不同。尚未证明任意槽位重命名、随深度增长的活资源集合、一次分支中的多个递归调用或终止性。按深度生成指令用于回放，静态检查不按深度展开。未接入源码编译器。

## 递归增长的动态容器

[L1RecGrow.lean](../../../SHITalgebra/Derived/L1/L1RecGrow.lean) 验证一个具体的递归构造。每次下降把新分配的叶节点移入同一个容器，直达分支将容器根交给返回名。外层只检查一次 [RecChange](../../../SHITalgebra/Derived/L1/L1RecChange.lean) 的单过程自递归契约。编译入口不接收递归深度或节点载荷。

**何时可以合并资源状态。** 返回时内部节点仍在，具体表和外层摘要此时不同。调用者先接收容器，再在模型指定的清空点释放节点。到这里才恢复外层的绑定、存活表和分配历史，随后复用原来检查过的调用者后段。回放把累计创建的节点数写进容器根，清空节点后保留这个读数。资源状态相同允许载荷发生变化。

- `initial`、`add` 和 `grow` 从入口的有限条件证明任意有限次追加都能取得新逻辑槽，并生成与 `Dynamic.growAll` 一致的创建和移动事件。每次移动都腾出同一个临时名。
- `delivered` 用 `Dynamic.Covers` 证明所有内部节点依赖同一个容器根。移动根只改名字。`lifetime` 在实际堆上比较返回和清空两个时刻。每个节点在返回时仍存活，有节点时不能提前释放根。清空恰好将每个节点的世代推进一次，根的值与世代保持不变。
- `accepted` 证明任意有限深度的外层轨迹都是一次根交接。`collapsed` 在清空后恢复资源状态。`checked` 和 `execution` 将具体操作接回 E 的授权检查及调用者的完整退出证明。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1RecGrowTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1RecGrowTests
#eval returned []
#eval returned values
#eval cleared values
#eval replay []
#eval replay values
#eval replay (List.range 16)
#eval (accepts sample, accepts wrongKind, accepts collision, accepts busy, accepts old,
       accepts escaped, (L1.RecGrow.compile [] L1ResumeTests.caller sample).isSome)
#print axioms L1.RecGrow.grow
#print axioms L1.RecGrow.delivered
#print axioms L1.RecGrow.collapsed
#print axioms L1.RecGrow.accepted
#print axioms L1.RecGrow.lifetime
#print axioms L1.RecGrow.checked
#print axioms L1.RecGrow.execution
'@ | lake env lean --stdin
```

样例中名字 1 持有外层分配器，名字 2 持有由它分配的容器根。每轮复用临时名 4，最终由名字 8 接收根。

| 观察点 | 实际结果 |
| --- | --- |
| 返回三个节点 | 旧名 2 和临时名 4 均为空，8 绑定槽 20，依次读取节点得到 17、23、41 |
| 清空三个节点 | 三个内部名字和槽均为空，世代均为 1。槽 20 仍存活，世代为 0 |
| 最终退出 | 空容器释放 12、11。三个节点时释放 100、101、102、12、11。16 个节点时先释放 100 至 115，再释放 12、11 |

七项入口检查中仅原程序通过。其余分别把普通值当根分配器、占用预留槽、复用仍在使用的临时名、读取旧根名、在清空后读取内部名、缺少处理器能力 7。

**范围。** 当前是专用的单根容器模型。容器根兼任叶节点分配器，外层名字和槽位都小于 `base`，新节点依次占用从 `base` 开始的逻辑名字和槽。抽象槽号无上界，未模拟物理内存不足。返回后的观察点可读取节点，通用调用者后段从清空后开始。尚未覆盖任意嵌套容器、跨多次调用继续持有整批节点、动态引用边和真实源码编译。具体轨迹及逐项清理仍随节点数增长。

## 调用者作用域中的容器操作

[L1RecUse.lean](../../../SHITalgebra/Derived/L1/L1RecUse.lean) 把调用者的一段操作接在递归交接与清理之间。一次 `compile` 检查有限的 `Body`，无需知道初始元素和长度。`pop` 的两个出口都要检查，只有非空分支获得新名字。具体回放时才按当前深度选择分支。`push` 创建新节点，`putBack` 把持有的节点移回容器并撤销旧名字，`read` 只能读取仍持有的节点。

位置可以复用，活节点的槽不能重用。`Cursor` 分开保存深度、下一个新槽和弹出后仍持有的名字。`lowered` 证明每条选中路径保持 `Inv`。`Inv.held` 证明即使容器已空，弹出的节点仍会阻止释放根。

在 `done` 处将最终深度写入根，作为回放的观察值。随后按当前所有权清理持有的节点和容器内节点。`local_names` 证明两组名字不重不漏地列出持有名和当前全部位置，`lifetime` 证明每个列出的活槽被清空、世代增加一次，根的值和世代保持不变。`collapsed` 恢复外层绑定、存活表和保留的分配历史。`checked` 通过 `RecGrow.refinement` 复用递归摘要，`execution` 接回调用者后段和最终退出。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1RecUseTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1RecUseTests
open SHITalgebra.L1RecGrowTests (values sample)
#eval beforeExit values session
#eval beforeExit values reinsert
#eval replay values session
#eval replay values reinsert
#eval replay [41] hold
#eval replay [] session
#eval (accepts session, accepts badEmpty, accepts badRead, accepts duplicate,
       (L1.RecUse.compile [] L1ResumeTests.caller sample session).isSome)
#print axioms L1.RecUse.Inv.held
#print axioms L1.RecUse.collapsed
#print axioms L1.RecUse.lifetime
#print axioms L1.RecUse.checked
#print axioms L1.RecUse.execution
'@ | lake env lean --stdin
```

从 `[17,23,41]` 弹出 41 到名字 5，再压入 99。名字 5 保留槽 102，容器位置 102 改指槽 103。移回 41 再弹到名字 6 后，仍读到 41。两条路径分别释放名字 `[5,100,101,102,12,11]` 和 `[6,100,101,102,12,11]`，槽 102、103 和根 20 的最终世代均为 1。检查结果为 `(true,false,false,false,false)`，依次覆盖合法操作、空分支误读、移回后误读、重复占名及缺少授权。

边界为单根、叶节点和有限的调用者操作树，弹出值留在本作用域。逻辑新槽单调分配，尚未模拟真实容量、扩容失败、通用循环或将持有的节点带出作用域。具体路径按输入实例化，通用续体从清理节点后开始。

## 弹出末元并跨作用域返回

[L1TakeLast.lean](../../../SHITalgebra/Derived/L1/L1TakeLast.lean) 验证一个消费容器的 `take_last`。空输入返回无资源的 `Err`。成功时，`Ok` 的资源投影打包末元和显式指定的依赖 `deps`。容器剩余元素在返回前清空，作为容器根的私有分配器继续随末元存活。接收方处理完返回包后才按依赖顺序清理。

- `compile` 在没有输入列表时就检查两臂、返回包形状、分配依赖和处理器授权。`Input.ofList` 在回放时将非空列表分解为前缀与末元。`split_last` 证明任意前缀追加一个值都能按此分解。
- `take` 证明末元经过 `Dynamic.grow` 和 `Dynamic.pop` 后仍占用同一槽。根已移到 `ret`，原来的内部名 `box` 可复用于末元。`concrete` 证明清理任意有限前缀后的实际绑定、存活表与分配历史等于静态摘要。
- `returned` 证明交接后从接收名读出的值等于末元初值，所有局部祖先都在返回包内，交接不改变它们的值和世代。`checked` 与 `execution` 接回 E 的授权检查和完整退出证明，覆盖两种出口。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1TakeLastTests](../../../Tests/L1.lean)。

```powershell
@'
import Tests
open SHITalgebra L1TakeLastTests
#eval replay []
#eval replay [41]
#eval replay [17,23,41]
#eval (accepts sample caller, missing .plain .plain,
       missing (.owned 8) (.owned 12), missing (.owned 1) (.owned 11),
       (L1.TakeLast.compile [7] caller sample).isSome,
       (L1.TakeLast.compile [9] caller sample).isSome)
#print axioms L1.TakeLast.take
#print axioms L1.TakeLast.concrete
#print axioms L1.TakeLast.returned
#print axioms L1.TakeLast.checked
#print axioms L1.TakeLast.execution
'@ | lake env lean --stdin
```

回放依次显示标签、交接前末元槽的值、最终读取值、释放的名字、末元及两层分配器的最终世代。

| 输入 | 出口 | 释放名字的顺序 | 最终世代 |
| --- | --- | --- | --- |
| `[]` | Err | `[8,1]` | `0,1,1` |
| `[41]` | Ok，读到 41 | `[13,12,11]` | `1,1,1` |
| `[17,23,41]` | Ok，读到 41 | `[100,101,13,12,11]` | `1,1,1` |

检查结果为 `(true,false,false,false,false,false)`。三个依赖反例同步修改返回与接收模式，分别漏掉两层、上层和直接分配器。最后两个反例各缺一臂的授权。测试还覆盖独立根、槽冲突和使用旧名字。

本实验从有序输入构造容器，末元单独使用低于内部名字边界的空闲逻辑槽，前缀复用递归增长模型。尚未将任意已有容器或任意 `RecUse` 操作后的动态栈顶归一到这个布局。这里没有移动物理内存，也没有实现真实 Vec 的扩容、分配失败或源码编译。

## 单次任务交接与授权

本节给出单个任务的基础证明。多任务等待、句柄移动和错误出口见[任务句柄与自动汇合](Programs.md#任务句柄与自动汇合)。

[L1Spawn.lean](../../../SHITalgebra/Derived/L1/L1Spawn.lean) 研究一个自有整槽。启动失败时留给父任务。启动成功时由子任务清理，或等子任务结束后交回父任务。检查器给父、子环境的请求和授权分别编码，连同隐式清理一起检查。`granted` 证明两处权限互不冒用，`tag_resources` 和 `tag_run` 证明标记保留资源投影和原有轨迹上的整槽操作。

`both_iff` 证明两个出口都通过 E 等价于按各自的执行位置检查相应操作。`path_closed` 给出所选路径的授权和清理保证。模型把交接写成同一槽位的先后使用，假设启动失败后没有子任务继续访问，父任务等待成功启动的子任务结束。未建模并行交错、句柄的唯一汇合义务、线程迁移和真实同步机制。环境标记由投影生成，平台须兑现执行位置的承诺。

在仓库根目录运行 `lake build`，再从 Lean CLI 复现 [L1Tests](../../../Tests/L1.lean) 中的检查。

```powershell
@'
import Tests
open SHITalgebra L1 L1.Spawn L1Tests
#eval (L1.accepts [7,8,9] sample, (E.Capability.check [7,8,9] (L1.lower sample)).isSome, replay)
#eval (checkBoth returned [9] [8], checkBoth dropped [9] [8], checkBoth dropped [9] [8,9])
#eval ((E.Capability.check (grants [] [8,9]) (L1.lower (dropped.path true))).isSome, checkBoth dropped [] [8,9])
#print axioms L1.accepts_iff
#print axioms L1.closed
#print axioms Spawn.path_closed
'@ | lake env lean --stdin
```

| 输入 | CLI 结果 | 可核对的行为 |
| --- | --- | --- |
| 嵌套作用域、一次循环和临时移交 | `(true, true, some (0, 1, 1, none, none))` | 两种判定都通过。外层读回 0，两个槽各释放一次，均已清空 |
| 父方拥有 9，子方拥有 8。依次尝试归还、子方清理、给子方补上 9 后清理 | `(true, false, true)` | 只改变清理位置就会改变授权要求 |
| 只有子方获准清理，分别检查启动成功和两个出口 | `(true, false)` | 失败路径在父方清理，不能漏掉该出口 |
