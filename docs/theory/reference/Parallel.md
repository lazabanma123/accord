# 并行片段与控制流出口

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 统一顺序入口的结构化并发

[`Body.parallel`](../../../SHITalgebra/Derived/L1/L1Unified.lean) 从当前资源表分出父、子两臂。两臂只能对已有整槽做有限次读写。`Split.Event.addr` 在这里表示所有者名。子侧写过的名字从分叉起由子侧独占，其余用到的名字降为共享。父侧保留未交出的权限。汇合时子侧交回全部独占权限，共享权限恢复到进入前的级别。

[`UnifiedParallel`](../../../SHITalgebra/Derived/L1/L1UnifiedParallel.lean) 把 [ForkTree](../../../SHITalgebra/Core/Concurrency/ForkTree.lean) 的权限划分接到 [Parallel](../../../SHITalgebra/Core/E/DepParallel.lean) 的交错证明。

- `unrestricted_iff` 证明在没有额外调用限制时，推导出的权限划分与 E 的两臂检查接受完全相同的输入。函数内部还要核对当前调用权限。`disjoint` 把名字上的判断落实到槽，同槽跨臂只能共享读。
- `Arms.schedule` 核对两侧投影，要求每侧事件的顺序、次数和内容都吻合。`input_independent` 证明整棵语句树换成先父后子的合法调度不改变接受结果。静态检查无需枚举交错。
- `safe_prefix` 保证任意合法交错的每个前缀都保持分配依赖。`joined` 证明汇合时按入口名字观察到的存储与先父后子执行一致。最后一次读取记录在公共 `acc` 中，会随交错变化。
- `returned` 证明权限配平。`parallel_exit` 证明替换成任意合法交错后仍能沿用同一后段，所有生成的读写都获得授权。`Route.parallel` 在整槽路径中保留实际交错次序。

在仓库根目录运行 `lake build` 后，用 PowerShell 回放 [L1UnifiedParallelTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedParallelTests
#eval checks
#eval report mixed
#eval report arms.serial.trace
#eval rounds mixed
#eval (arms.schedule mixed.tail).isSome
#print axioms L1.UnifiedParallel.unrestricted_iff
#print axioms L1.UnifiedParallel.disjoint
#print axioms L1.UnifiedParallel.returned
#print axioms L1.UnifiedParallel.safe_prefix
#print axioms L1.UnifiedParallel.joined
#print axioms L1.Unified.parallel_exit
#print axioms L1.Unified.input_independent
#print axioms L1.Unified.coverage
#print axioms L1UnifiedParallelTests.allOrders
'@ | lake env lean --stdin
```

样例中 2 已移交给 7，两臂共享读取 1，各自写入 7 和 3。权限检查依次接受独立写入和共享读取，拒绝两种方向的读写冲突、双写、旧名和未知名。两种调度汇合时槽 20、30 均存有 81、62，最后一次读取分别为 81 和 62。后段写 1，把 3 移给 4，读取 62 后按 `[4,7,1]` 清理。循环两轮仍只清理一次。截断子任务或父任务的事件会被拒绝。

当前以保留臂内次序的交错模拟并发，生成的整槽计划记录一条具体交错。并行段可以放进外层循环、分支和函数体。`parallel` 保留原所有者表。需要创建或交回所有者时用下文的 [并行返回](#统一顺序入口的并行返回)。真实线程同步、可见性与活性在证明范围外。

## 统一顺序入口的通道交接

[`Body.channel`](../../../SHITalgebra/Derived/L1/L1Unified.lean) 在当前资源表中开启单槽、多生产者、单接收者的任务组。父任务持有通道存储和外层分配器。成功发送把载荷从生产者移入队列，接收再移给接收者。拒发时原名仍归生产者，可重试或在退出时清理。接收者取消时清理自己已取走的消息。队列中的消息由父任务等所有端点退出后清理。

[`UnifiedChannel.prepare`](../../../SHITalgebra/Derived/L1/L1UnifiedChannel.lean) 在选择调度前检查私有队列名、路由移交的载荷名和可能的接收名。这些名字不能越过当前调用的所有权边界，也不能包含仍有活子槽的分配器。检查器用当前存活表构造一个协议用的参考堆，实际计划在原堆上执行。

- `summary` 复用[通道交接与偏序清理](Concurrency.md#通道交接与偏序清理)的假想清理计算出口。出口保留范围外的绑定和仍然有效的分配依赖。假想清理不写入计划。
- `safe_prefix` 验证已经发生的有限同步前缀，无需承诺最终一定汇合。`common` 对任意符合入口表的合法堆，证明通过协议、完成汇合并结清任务组的轨迹都交回同一资源表。
- `channel_exit` 证明任何通过权限检查且已结清的调度可以复用同一后段。实际执行的 Move 和释放按轨迹生成。`Route.channel` 记录成功的交接，自动清理由目标计划补上。

在仓库根目录执行 `lake build` 后，用 PowerShell 核对 [L1UnifiedChannelTests](../../../Tests/L1Unified.lean)。回放依次给出移交、清理名字、最后读数，以及两个载荷槽和外层分配器的世代。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedChannelTests
#eval report (send ChannelFlowTests.delivered.actions)
#eval report (send ChannelFlowTests.disconnected.actions)
#eval report (many ChannelFlowTests.retry.actions)
#eval report (many ChannelFlowTests.cancelFull.actions)
#eval report rounds [true,true,false]
#eval (accepts parentAsMessage, accepts (nested {shared := [10]}),
       accepts (send [.cancel,.refused 2 10,.leave 2]))
#print axioms L1.UnifiedChannel.summary
#print axioms L1.UnifiedChannel.common
#print axioms L1.UnifiedChannel.safe_prefix
#print axioms L1.Unified.channel_exit
#print axioms L1.Unified.checked
#print axioms L1.Unified.input_independent
#print axioms L1.Unified.coverage
'@ | lake env lean --stdin
```

| 路径 | 预期清理顺序 |
| --- | --- |
| 正常交付 | 接收名 30，外层值 8，分配器 90 |
| 接收者先取消，生产者拒发后退出 | 原名 10，8，90 |
| 满槽后重试成功 | 接收名 31、30，8，90 |
| 取走一条、队列留一条时取消 | 接收名 30，队列 20，8，90 |
| 上一条路径循环两轮 | 30、20、30、20，8，90 |

最后三例拒绝发送有活子槽的分配器、转交仅共享的参数、拒发后遗漏载荷。通道动作会改变执行和清理路径，`eraseInputs` 保留这部分输入。这里检查的是已同步的有限协议轨迹，尚未从任意任务体推导轨迹，也未验证底层同步或活性。

## 统一顺序入口的并行返回

`let (x, y) = par (foo a) (bar b)` 对应已解析的 `Body.parReturn`。每臂声明共享输入、自有输入、创建前缀、整槽读写序列与返回布局。父作用域只有在两臂完成后才能使用交回的名字。

1. [`UnifiedJoin.prepare`](../../../SHITalgebra/Derived/L1/L1UnifiedJoin.lean) 分别检查每臂的输入与局部名字，再合并检查所有权和结果布局。单独检查能拦住左右臂互相交还对方的资源，合并检查能拦住重复移交。两臂按左右顺序执行 `root` 和 `alloc` 前缀，每臂只能使用本臂自有的分配器。
2. 只有整槽读写参与交错。两臂可以读取同一个共享输入。[`par_return_exit`](../../../SHITalgebra/Derived/L1/L1Unified.lean) 证明所有合法交错共用交接指令、出口资源表和后段。静态检查使用先左后右的调度，源路径保留实际交错。
3. 汇合时按左、右顺序拼接返回字段，沿用 `Direct` 的移交与依赖清理。对符合入口表的实际堆，`delivered` 证明每个交回名字对应的值与顺序执行相同，保留槽位及依赖祖先的内容与世代。未交回的局部资源在汇合处结清。

在仓库根目录执行 `lake build` 后，用 PowerShell 核对 [L1UnifiedJoinTests](../../../Tests/L1Unified.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedJoinTests
#eval report spec.serial.trace
#eval report mixed
#eval freshReport
#eval checks
#print axioms L1.UnifiedJoin.delivered
#print axioms L1.Unified.par_return_exit
#print axioms L1UnifiedJoinTests.allOrders
'@ | lake env lean --stdin
```

前两次回放都把 2 和 3 移交给 7 和 8，槽位为 20 和 30，内容为 81 和 62。交接时的最后读数随调度变化，父作用域随后读到 62。新建资源的例子先清理临时量 9，父作用域再按 16、15、14 清理，子资源 15 先于分配器 14。

`checks` 只有前两项通过。后七项依次拒绝跨臂交还、遗漏私有分配器、目标重名、重复交出同一输入、读另一臂的私有名、写共享名、用另一臂的分配器创建资源。

该入口处理固定返回布局。下一节在其上组合有限分支与提前返回。

## 并行臂的分支与提前返回

[`L1.ParFlow`](../../../SHITalgebra/Derived/L1/L1ParFlow.lean) 在统一入口上方验证 `par` 的一种展开方式。一个程序包含父任务的准备事件、左右两个臂和父任务的后续语句。臂内允许整槽读写、顺序组合、分支和显式返回。条件的真假按抽象选择处理，条件读取仍留在本臂的原位置。

- `paths_iff` 证明展开得到的路径与源执行关系 `Runs` 一致。提前返回跳过本臂剩下的语句，另一臂继续执行。落到臂尾而未返回的路径不能通过检查，普通空值可显式返回。
- `accepts_iff` 和 `all_orders` 证明只需按先左后右的调度检查每对路径。每条路径可交还不同的本臂资源，但要匹配同一个输出布局，父任务的后段也必须逐对通过。
- `checked` 证明组合后的整份计划通过 E 的资源与能力检查。`coverage` 证明任一对源返回路径及匹配的父任务后段与处理器都能在该调度的计划中回放，任意前缀保持所有权，完整退出时按世代结清。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParFlowTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1ParFlowTests
#eval report [true,true]
#eval report [true,false] interleaved
#eval report [false,true]
#eval report [false,false]
#eval prefixOK
#eval checks
#print axioms L1.ParFlow.paths_iff
#print axioms L1.ParFlow.accepts_iff
#print axioms L1.ParFlow.all_orders
#print axioms L1.ParFlow.checked
#print axioms L1.ParFlow.coverage
'@ | lake env lean --stdin
```

两个布尔值分别选择左、右臂的分支，`true` 选择提前返回。四次回放的左右结果依次是 `(81, 3)`、`(81, 62)`、`(44, 3)`、`(44, 62)`。第二次回放还用 `prefixOK` 检查先写入再读条件，右臂在左臂返回后完成写入，最后才移交两个结果。`checks` 仅前两项通过。其余依次拒绝漏返回、返回布局错误、交还另一臂的资源、读取另一臂的条件、可达后缀越权写入。

**范围与成本。** 这是独立的有限控制流投影。左右臂有 m 和 n 条路径时生成 m × n 个叶子，各自包含父任务后段和清理指令。当前没有合并等价路径。创建仍限于准备前缀。带循环的任务见下一节。
