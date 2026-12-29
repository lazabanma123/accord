# 顺序程序的降级与回放

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 新 L1 的统一顺序入口

[L1Unified.lean](../../../SHITalgebra/Derived/L1/L1Unified.lean) 的 `L1.Unified.lower host handlers body` 接收已解析的语句树。调用者、被调函数和 Ok、Err 后段都使用 `Unified.Body`。树中可以混写创建和移交事件、已解析的直接调用、词法语句、分支、作用域、循环、提前跳转和有限嵌套的多参数调用。

| 组合位置 | 保留的状态与义务 |
| --- | --- |
| 语句和词法块 | 从当前绑定、存活表和分配历史继续。正常出块恢复外层绑定，保留对值的改写。 |
| 循环 | 复用 `Loop.onLoop`，回边恢复循环入口。调用者的 `break` 和 `continue` 不能从被调函数发出。 |
| 函数调用 | 先核对参数能否逐层传递。用 `Callee.handoff` 交接结果和清理局部，按标签选择后段，恢复调用者权限。 |
| 递归调用 | 同参递归按帧检查，换参递归按特化入口比对资源表和分配历史。两者都在实际返回后交接后段。 |
| 动态容器 | 局部操作结束时清理内部节点，交回根。取出末元时分别检查成功和空输入的出口，成功时保留末元到根的依赖。 |
| 区间借用 | 从当前所有者表解析根，窗口内按字节检查，结束后按原表继续。共享参数只能生成读事件。 |
| 结构化并发 | 两臂读写已有整槽，按子任务的读写划分权限。汇合后交回全部权限，后段复用原资源表。 |
| 并行返回 | 准备两臂的资源，交错读写，汇合时按左右顺序交还结果包。后段使用交接后的资源表。 |
| 单槽通道 | 移交已有载荷，生产者、接收者和队列分别结清自己的资源。父任务保留其余资源，汇合后继续。 |
| 最外层返回 | 复用 `Control.finish` 交付结果包。处理器用完后清理，完整出口回到空表。 |

`emitted` 允许入口有活资源，对每个可能的目的地证明资源表和授权满足要求。`checked` 给出这一子集上的统一结论。

```lean
L1.Unified.lower host handlers body = some piece →
  E.Capability.check host piece.code = some piece.plan
```

`accepts_core` 证明闭合后的整槽投影交给 E 会得到同一计划。投影会抹去能力请求，授权由上面的 `checked` 保证。`safe_prefix` 和 `closed` 分别覆盖生成计划可观察的有限前缀和完整退出。`forwarded` 证明保留在外层的名字不能被下一层取得所有权，继续共享须有上层共享权限。`compatible` 证明嵌入原 `Loop.Body` 后与 `Control.compile` 的返回值完全一致，包含拒绝结果。`lexical_iff` 证明单独包装一条词法语句与原判定等价。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1UnifiedTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedTests
#eval core
#eval replay [false,true]
#eval replay [true,true,false,true]
#eval replay [true,false,false]
#eval (accepts sample, accepts scopeCall, accepts upgrade, accepts hidden, accepts crossed, accepts escaped)
#eval ([[9,11],[8,11],[8,9]] : List (List Nat)).map fun keys =>
  (L1.Unified.lower keys handlers sample).isSome
#print axioms L1.Unified.compatible
#print axioms L1.Unified.lexical_iff
#print axioms L1.Unified.forwarded
#print axioms L1.Unified.checked
#print axioms L1.Unified.accepts_core
#print axioms L1.Unified.safe_prefix
#print axioms L1.Unified.closed
'@ | lake env lean --stdin
```

样例把名字 2 连续交给两层函数，名字 1 重复共享，名字 3 留在调用者。成功从 2 交给 5、4 再移回 2。错误出口消费 2。选择列表中每个前导 `true` 表示一轮成功回边，`false` 停止重复，最后一位选择正常返回或再进入一轮并提前返回。结果依次显示最后一次读取、实际释放的名字和槽 20、60、70 的最终世代。

| 路径 | 最后读取 | 释放名字 | 世代 |
| --- | --- | --- | --- |
| 零轮 | 13 | `[3,1,12]` | `1,0,0` |
| 成功两轮 | 41 | `[7,6,7,6,3,1,12]` | `1,2,2` |
| 成功一轮后下一轮失败 | 1（条件读取） | `[7,6,7,2,6,3,1]` | `1,2,2` |

**验证边界。** 这条定理从已解析的有限语句树出发。普通调用体在调用点给出，递归组内通过编号调用，条件选择仍为抽象路径。动态容器、区间借用、两臂并发和单槽通道分别覆盖下述操作。FFI、源码解析、一般权限推导、C 生成与优化仍在本实验之外。

### 统一顺序入口的执行覆盖

[L1UnifiedRoute.lean](../../../SHITalgebra/Derived/L1/L1UnifiedRoute.lean) 用 `Route body xs ks dest` 描述一次有限的抽象源路径。`xs` 记录可见资源动作，包括调用返回时的所有权交接。`ks` 按执行顺序记录能力请求，保留每次重复和清理时的请求。两列分别比较。源路径直接从语句、条件选择和返回标签构造，无需查询生成的计划。

- `selected` 在任意合法入口和后续处理中找到所选出口。去掉生成的释放后，返回前的资源动作与源路径一致。循环回边拼接本轮请求，嵌套调用只接上返回标签选中的后段。
- `returns` 和 `has_execution` 在 `Body.Returnable` 成立时给出至少一条抽象返回路径和一条完整目标轨迹。无递归时该条件直接成立。循环可以选择零轮，遇到递归调用时需要一条有限返回见证。这个充分条件只用于存在性证明，检查器和下述覆盖定理都不要求它。
- `execution` 将任意这样的返回路径和匹配处理器的一条有限执行接到同一份计划。返回包交接满足 `ResultExit.Delivered`。请求顺序为函数体请求后接处理器请求。
- `coverage` 对同一条目标轨迹给出所有有限截断的所有权与世代保证，包括在清理中途截断。完整退出清空堆，按槽和世代核对创建与释放。当前结论是从源路径到目标轨迹的覆盖，未证明反向对应、两列之间逐事件的相对顺序或实际数值决定的分支。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1UnifiedRouteTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedRouteTests
#eval replayPath [false,true]
#eval replayPath [true,true,false,true]
#eval replayPath [true,false,false]
#eval (replayPath [true,false], replayPath [false,true,true])
#print axioms L1.Unified.returns
#print axioms L1.Unified.has_execution
#print axioms L1.Unified.execution
#print axioms L1.Unified.coverage
#print axioms L1UnifiedRouteTests.succeeded
#print axioms L1UnifiedRouteTests.failed
'@ | lake env lean --stdin
```

结果依次显示能力请求、移交的名字对、释放的名字和槽 20、60、70 的最终世代。静态授权集合始终为 `[8,9,11]`，实际请求随路径改变。

| 路径 | 实际请求 | 移交结果 |
| --- | --- | --- |
| 零轮 | `[]` | 2 移给最终处理器的 12 |
| 成功两轮 | `[8,9,8,9]` | 每轮按 2 → 5 → 4 → 2 交接，末尾 2 移给 12 |
| 一轮成功，下一轮失败 | `[8,9,8,9,11]` | 只有成功轮交回 2，失败轮在内层清理 2 |

选择不足或有剩余时回放器返回 `none`。测试中的 `succeeded` 与 `failed` 还独立构造了任意有限轮成功后正常退出或下一轮失败的源路径，并用 `coverage` 检验两种处理器。

### 统一顺序入口的递归调用

[L1UnifiedRec.lean](../../../SHITalgebra/Derived/L1/L1UnifiedRec.lean) 将 `RecGroup` 接入 `Unified.Body.recursive site rest`。调用点可位于循环、分支或另一层函数内。组内的 `Calls.Proc` 用编号自调用或互调，沿用同一组共享参数和所有者，返回时交还原实例。每一帧单独管理临时资源。换参递归使用下一节的独立节点。

静态检查遍历有限个定义，核对实参、外层访问权限、分配器依赖和各帧的局部操作。每个调用点把可能的参数读写编成一个 E 循环，循环体从这些操作中选择，允许零轮。这个摘要用于检查，可能包含源程序走不到的顺序。生成计划无需提供递归深度或运行时选择。

- `UnifiedRec.prefix_safe` 证明给定任意有限步数和选择，递归帧保持有效，参数读写能在摘要中按序回放，调用者的资源表保持不变。实际数据可以变化。
- `Unified.recursive_prefix` 把前缀接到当前调用点的计划上。栈非空时得到暂停轨迹。栈为空时才将本次读写与后段轨迹拼接。`Route.recursive` 也要求实际的空栈见证，不能凭摘要允许零轮就推断源调用返回。
- [测试](../../../Tests/L1Unified.lean)的 `twice` 在同一外层循环里先直接返回，再经过三帧互调。两次调用共用一份计划。`blocked` 证明只会继续自调用的组即使通过资源检查，也没有通往后段的有限源路径。

在仓库根目录执行 `lake build` 后，用 PowerShell 核对具体轨迹和定理依赖。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedRecTests
#eval observe short
#eval observe (nested.take 8)
#eval observe nested
#eval replayTwo
#eval [site,badWrite,badFrame,upgrade,hidden,spin].map (fun p => L1UnifiedTests.accepts (test p))
#print axioms L1.UnifiedRec.prefix_safe
#print axioms L1.Unified.recursive_prefix
#print axioms L1.Unified.checked
#print axioms L1.Unified.coverage
#print axioms L1UnifiedRecTests.twice
#print axioms L1UnifiedRecTests.blocked
'@ | lake env lean --stdin
```

前三项分别观察栈深、槽 20 的值和每帧的局部槽 90。中途暂停时栈深为 3，只有中间帧持有值 1。完整两轮依次写入 17、17、23、31，请求两次能力 8，最后清理名字 3、1、12。接受列表应为 `[true,false,false,false,false,true]`。中间四例依次违反共享只读、局部初始化、所有权传递和外层可见性。

### 统一顺序入口的换参递归

[L1UnifiedChange.lean](../../../SHITalgebra/Derived/L1/L1UnifiedChange.lean) 将[递归中改变实参和返回实例](L1Calls.md#递归中改变实参和返回实例)接入 `Unified.Body.changeArgs site rest`。每个特化入口有一个直达分支和一个递归分支，后者依次执行下降段、一次指定目标的调用和返回段。允许外层保留部分所有者，内层消费旧实例并交回新实例。

调用点从当前资源表开始，要求所有活名字、槽和分配历史与入口样本相符。样本的创建操作不会插入程序。外层访问权限还要覆盖各段的参数、分配器和投影指令。后段沿用调用者的名字清单，并加入直达分支约定的结果名。

以测试中的 `0 → 1 → 2 → 1` 为例，过程 0 可以直接返回，也可以进入环。进入环后，先重复若干次完整的下降段，在 1 或 2 直达返回，再按相反顺序执行返回段。只需一份有限计划。

- `planned` 证明通过组检查的 n 个定义足以在 n 步搜索界内生成计划。否则就出现 n + 1 个互不相同的过程编号。这个上限只约束静态搜索。
- `plan_ok` 证明两侧各绕一圈都能恢复各自的资源表。源执行两侧绕行次数相同，E 的两个循环还允许不同次数。因此只主张源路径被覆盖。
- `selected` 对任意有限深度给出同一份计划中的轨迹，去掉自动释放后与源动作一致，保留在外层的名字受保护。`paused` 证明只下降时的堆安全，并给出一条以它为前缀的完整轨迹。
- `Unified.coverage` 继续覆盖外层的结果交接、能力请求和最终清理。尚未覆盖一个递归分支内多次组内调用、任意语句树递归或自动推导入口特化。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1UnifiedChangeTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedChangeTests
#eval [0,1,2,5].map replay
#eval (List.range 33).all agrees
#eval repeated
#eval ([sampleBody,stale,wrongInput,badOutput,hidden].map accepts, deps false, deps true)
#print axioms L1.UnifiedChange.planned
#print axioms L1.UnifiedChange.plan_ok
#print axioms L1.UnifiedChange.selected
#print axioms L1.UnifiedChange.paused
#print axioms L1.Unified.checked
#print axioms L1.Unified.coverage
#print axioms L1UnifiedChangeTests.path
'@ | lake env lean --stdin
```

普通函数内的换参调用在深度 0、1、2、5 交回的值分别为 11、21、44、44。深度 0 到 32 的全部指令与独立模型逐条相同，包含自动释放。外层循环样例得到 `some (99, 1, 7)`，保留了调用前的改写，槽 30 只创建一代。最后一组应为 `([true, false, false, false, false], true, false)`，依次核对正常调用、旧名字访问、入口槽不符、返回名不符、共享越权和一对只改变分配器依赖的样例。

### 统一顺序入口的动态容器

[L1UnifiedContainer.lean](../../../SHITalgebra/Derived/L1/L1UnifiedContainer.lean) 复用递归增长和容器操作的证明。两个节点都要求调用者持有根，从当前绑定、存活表和分配历史开始。入口检查为内部名字和槽预留从 `base` 开始的范围。

- `Body.container` 按有限输入建立节点，把根从 `box` 交给 `ret`，执行一段 `RecUse.Body`。允许追加、弹出、读取和放回。每个弹出都检查成功和空容器两臂。结束时清理仍在容器内及弹出后仍由本段持有的节点，外层保留根和最终深度。单纯增长可用 `.done`。
- `Body.takeLast` 复用 [L1TakeLast.lean](../../../SHITalgebra/Derived/L1/L1TakeLast.lean) 的出口证明。非空时清理前缀，末元占用预留槽并由旧名 `box` 持有，仍依赖 `ret` 指向的根。空输入只交回根。两臂分别接普通语句树，允许继续移交结果。即使输入为空也用单个占位值检查成功臂。源路径只能选择与输入匹配的出口。

[L1UnifiedInputs.lean](../../../SHITalgebra/Derived/L1/L1UnifiedInputs.lean) 中的 `acceptsStatic` 将整棵树的容器输入换成空样本后检查。`input_independent` 对包含函数、分支、作用域和循环的语句树证明

```lean
(lower host hs body).isSome = acceptsStatic host hs body
```

证明逐一比较每个控制流目的地是否有可用出口。`static_checked` 保证静态检查成功后，原输入的具体计划也通过 E 检查。`Unified.coverage` 保留源事件，自动清理仍由目标计划补入。不同输入可以生成不同长度的轨迹。这里验证的是静态判定与输入无关，具体回放仍会展开节点。两个节点各自从输入构造容器，尚未把任意活节点集合跨多个操作段传递，也未覆盖通用图结构。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1UnifiedContainerTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedContainerTests
#eval runUse [17,23,41] L1RecUseTests.reinsert
#eval rounds [17,23,41]
#eval replay []
#eval replay [17,23,41]
#eval (exportPair 8, exportPair 2)
#eval ((runUse [] L1RecUseTests.badRead).isNone, (runUse [41] L1RecUseTests.badEmpty).isNone)
#print axioms L1.Unified.input_independent
#print axioms L1.Unified.static_checked
#print axioms L1.Unified.coverage
#print axioms L1.UnifiedContainer.session
#print axioms L1.UnifiedContainer.taken
#print axioms L1UnifiedContainerTests.allInputs
#print axioms L1UnifiedContainerTests.allRounds
'@ | lake env lean --stdin
```

| 样例 | 核对结果 |
| --- | --- |
| 弹出、追加、放回后再弹出 | 深度为 3，先清理名称 6，再清理内部节点和结果包。 |
| 循环两轮 | 返回深度 2，根槽 20 清理一次，节点槽 100 和 102 各清理两代。 |
| 函数内取空容器的末元 | 只请求能力 9，释放根和外层分配器，末元槽世代为 0。 |
| 函数内取最后一个值 41 | 依次请求 5、7，处理器读到 41。先清理前缀，再依次清理末元、根和外层分配器。 |
| 同形返回包 | 返回根及外层分配器通过。只带末元和外层分配器会缺少根，检查拒绝。 |

放回后读旧名、空分支读不存在的节点，两例即使错误分支没有被输入选中也会被拒绝。

### 统一顺序入口的区间借用

[`Body.view`](../../../SHITalgebra/Derived/L1/L1Unified.lean) 为一段切片操作开启词法窗口。例如把名字 2 移交给 7 后，窗口从当前表找到 7 拥有的槽 20。窗口可以把这块存储分成两段，从左段借出两个重叠的共享视图，同时写右段。退出时局部视图消失，后段仍可把 7 移给 4。

[`UnifiedViews.lower`](../../../SHITalgebra/Derived/L1/L1UnifiedViews.lean) 从创建历史取出全部活槽，核对输入布局的有效性与区间分离，再复用 [SplitPins](../../../SHITalgebra/Core/Storage/SplitPins.lean) 和 [Views](../../../SHITalgebra/Core/E/DepViews.lean) 的证明。

- `checked` 证明根来自当前名字表，窗口结束后整槽表、块布局与活槽清单保持不变。
- `pinned` 覆盖每个存储更新前缀。所有事件仍在根块内，由原存储实例支撑，且不触及其他活槽。中途替换存储再还原也会被拒绝。
- `shared_unchanged` 证明仅获共享权限的调用在任意字节事件前缀后都保持原数据。未传入的外层根连读取也会被拒绝。
- `view_exit` 证明窗口每个可达出口都保留核准的槽号、块和字节事件。[`Piece.bytes`](../../../SHITalgebra/Derived/L1/L1Unwind.lean) 保留顺序、分支和循环组合。整槽投影在窗口处为空块，`Unified.coverage` 仍只描述整槽指令与能力请求。

布局和存储更新由每个窗口显式提供。[闭合程序入口](Programs.md#实例布局与清理授权)另行核对跨窗口布局。整槽值与字节内容的编码关系，以及同时回放两种投影的全程序定理仍待验证。

在仓库根目录运行 `lake build` 后，用 PowerShell 核对 [L1UnifiedViewsTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedViewsTests
#eval report
#eval paths
#eval (accepts transfer, accepts (call [7] readOnly), accepts (call [7] ViewsTests.first),
       accepts (call [] readOnly), accepts transient)
#print axioms L1.UnifiedViews.checked
#print axioms L1.UnifiedViews.pinned
#print axioms L1.UnifiedViews.shared_unchanged
#print axioms L1.Unified.view_exit
#print axioms L1.Unified.checked
#print axioms L1.Unified.coverage
#print axioms L1.Unified.input_independent
'@ | lake env lean --stdin
```

两个窗口都使用槽 20，地址序列依次为 `[102,101,101]` 和 `[101,102]`。字节 101、102 最终为 11、22，最后一次字节读取为 22。整槽读取仍为 42，槽 20 和 30 各释放一次。循环测试分别保留两条回边分支和退出后的只读窗口。权限与存储测试依次为 `true, true, false, false, false`。
